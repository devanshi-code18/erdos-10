// Joint multi-copy covering for the k = 2 almost-prime obstruction with n = 0 mod 2^{R+1}.
// Copy j (j = 0..R-1) corresponds to target T_j = (N - (2^j - 1)) / 2^j with N = n - 1, demand R - j:
// prime p with residue N_p credits copy j at class e with 2^{e+j} = N_p - (2^j - 1) (mod p), if solvable.
// Abstract primes (orders with no explicit prime) credit one chosen copy only.
// Usage: ./jcov M R primesfile seeds threads   (primesfile: lines "t p", p = -t for abstract)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#include <math.h>
static long ITERS = 2000000;
#define MAXP 2048
static int M, R, NP, SEEDS, NT; static int T[MAXP]; static long PP[MAXP];
static int *DL[MAXP];   // discrete log tables for explicit primes: DL[i][x] = e with 2^e = x mod p, or -1
static volatile int nextseed = 0, found = 0; static int bestdef = 1 << 30;
static long bestN[MAXP]; static int bestcopy[MAXP][8];
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static uint64_t rng(uint64_t *s) { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; return *s; }
static long powmod(long b, long e, long m) { long r = 1 % m; b %= m; while (e) { if (e & 1) r = (__int128)r * b % m; b = (__int128)b * b % m; e >>= 1; } return r; }
static void *work(void *arg) {
  uint8_t *cov = malloc((size_t)R * M); long *gain = malloc(sizeof(long) * R * (long)M);
  int cls[MAXP][8]; long Nres[MAXP]; int ord[MAXP];
  for (;;) {
    int seed = __sync_fetch_and_add(&nextseed, 1); if (seed >= SEEDS || found) break;
    uint64_t s = 0x9E3779B97F4A7C15ULL * (seed + 7);
    memset(cov, 0, (size_t)R * M);
    double key[MAXP]; for (int i = 0; i < NP; i++) { ord[i] = i; key[i] = T[i] * (1.0 + 0.35 * (rng(&s) % 1000) / 1000.0); }
    for (int i = 1; i < NP; i++) { int j = i; while (j > 0 && key[ord[j-1]] > key[ord[j]]) { int t = ord[j]; ord[j] = ord[j-1]; ord[j-1] = t; j--; } }
    for (int ii = 0; ii < NP; ii++) {
      int i = ord[ii], t = T[i];
      for (int j = 0; j < R; j++) memset(gain + (long)j * t, 0, sizeof(long) * t);
      for (int j = 0; j < R; j++) { int dem = R - j; uint8_t *c = cov + (long)j * M; long *g = gain + (long)j * t;
        for (int a = 0; a < M; a++) if (c[a] < dem) g[a % t] += (dem - c[a]) * (dem - c[a]); }
      long bestv = -1, bestNp = 0; int bc[8];
      if (PP[i] > 0) {
        long p = PP[i];
        // candidate residues: those making some copy solvable: N_p = 2^{e+j} + 2^j - 1
        for (int j0 = 0; j0 < R; j0++) for (int e0 = 0; e0 < t; e0++) {
          long Np = (powmod(2, e0 + j0, p) + (1L << j0) - 1) % p;
          long v = 0; int cc[8];
          for (int j = 0; j < R; j++) {
            long x = ((Np - ((1L << j) - 1)) % p + p) % p; cc[j] = -1;
            if (x == 0) continue;
            int d = DL[i][x]; if (d < 0) continue;
            int e = ((d - j) % t + t) % t; cc[j] = e; v += gain[(long)j * t + e];
          }
          if (v > bestv || (v == bestv && (rng(&s) & 1))) { bestv = v; bestNp = Np; memcpy(bc, cc, sizeof cc); }
        }
      } else {
        for (int j0 = 0; j0 < R; j0++) for (int e0 = 0; e0 < t; e0++) {
          long v = gain[(long)j0 * t + e0];
          if (v > bestv || (v == bestv && (rng(&s) & 1))) { bestv = v; bestNp = -(j0 * 100000000L + e0) - 1; for (int j = 0; j < R; j++) bc[j] = -1; bc[j0] = e0; }
        }
      }
      Nres[i] = bestNp; memcpy(cls[i], bc, sizeof bc);
      for (int j = 0; j < R; j++) if (bc[j] >= 0) for (int a = bc[j]; a < M; a += t) cov[(long)j * M + a]++;
    }
    for (int pass = 0; pass < 8; pass++) {
      for (int ii = NP - 1; ii >= 0; ii--) {
        { int i0 = ord[ii]; int t0 = T[i0];
          for (int j = 0; j < R; j++) if (cls[i0][j] >= 0) for (int a = cls[i0][j]; a < M; a += t0) cov[(long)j * M + a]--; }
        int i = ord[ii], t = T[i];
      for (int j = 0; j < R; j++) memset(gain + (long)j * t, 0, sizeof(long) * t);
      for (int j = 0; j < R; j++) { int dem = R - j; uint8_t *c = cov + (long)j * M; long *g = gain + (long)j * t;
        for (int a = 0; a < M; a++) if (c[a] < dem) g[a % t] += (dem - c[a]) * (dem - c[a]); }
      long bestv = -1, bestNp = 0; int bc[8];
      if (PP[i] > 0) {
        long p = PP[i];
        // candidate residues: those making some copy solvable: N_p = 2^{e+j} + 2^j - 1
        for (int j0 = 0; j0 < R; j0++) for (int e0 = 0; e0 < t; e0++) {
          long Np = (powmod(2, e0 + j0, p) + (1L << j0) - 1) % p;
          long v = 0; int cc[8];
          for (int j = 0; j < R; j++) {
            long x = ((Np - ((1L << j) - 1)) % p + p) % p; cc[j] = -1;
            if (x == 0) continue;
            int d = DL[i][x]; if (d < 0) continue;
            int e = ((d - j) % t + t) % t; cc[j] = e; v += gain[(long)j * t + e];
          }
          if (v > bestv || (v == bestv && (rng(&s) & 1))) { bestv = v; bestNp = Np; memcpy(bc, cc, sizeof cc); }
        }
      } else {
        for (int j0 = 0; j0 < R; j0++) for (int e0 = 0; e0 < t; e0++) {
          long v = gain[(long)j0 * t + e0];
          if (v > bestv || (v == bestv && (rng(&s) & 1))) { bestv = v; bestNp = -(j0 * 100000000L + e0) - 1; for (int j = 0; j < R; j++) bc[j] = -1; bc[j0] = e0; }
        }
      }
      Nres[i] = bestNp; memcpy(cls[i], bc, sizeof bc);
      for (int j = 0; j < R; j++) if (bc[j] >= 0) for (int a = bc[j]; a < M; a += t) cov[(long)j * M + a]++;
      }
      int d0 = 0; for (int j = 0; j < R; j++) for (int a = 0; a < M; a++) if (cov[(long)j * M + a] < R - j) d0 += R - j - cov[(long)j * M + a];
      if (d0 == 0) break;
    }
    // simulated annealing on residue choices
    {
      int curdef = 0; for (int j = 0; j < R; j++) for (int a = 0; a < M; a++) if (cov[(long)j * M + a] < R - j) curdef += R - j - cov[(long)j * M + a];
      double temp = 2.0; long iters = ITERS;
      for (long it = 0; it < iters && curdef > 0; it++) {
        if ((it & 1023) == 0) temp = 2.0 * (1.0 - (double)it / iters) + 0.02;
        int i = rng(&s) % NP, t = T[i]; int nc[8]; for (int j = 0; j < R; j++) nc[j] = -1;
        long newN = 0;
        int j0 = rng(&s) % R, e0 = rng(&s) % t;
        if (PP[i] > 0) { long p = PP[i]; newN = (powmod(2, e0 + j0, p) + (1L << j0) - 1) % p;
          for (int j = 0; j < R; j++) { long x = ((newN - ((1L << j) - 1)) % p + p) % p; if (x == 0) continue; int d = DL[i][x]; if (d < 0) continue; nc[j] = ((d - j) % t + t) % t; } }
        else { nc[j0] = e0; newN = -(j0 * 100000000L + e0) - 1; }
        int delta = 0;
        for (int j = 0; j < R; j++) { int dem = R - j; uint8_t *c = cov + (long)j * M;
          if (cls[i][j] >= 0) for (int a = cls[i][j]; a < M; a += t) { if (c[a] <= dem) delta++; c[a]--; }
          if (nc[j] >= 0) for (int a = nc[j]; a < M; a += t) { if (c[a] < dem) delta--; c[a]++; } }
        if (delta <= 0 || (rng(&s) % 1000000) / 1e6 < exp(-delta / temp)) { curdef += delta; memcpy(cls[i], nc, sizeof nc); Nres[i] = newN; }
        else { for (int j = 0; j < R; j++) { uint8_t *c = cov + (long)j * M;
            if (nc[j] >= 0) for (int a = nc[j]; a < M; a += t) c[a]--;
            if (cls[i][j] >= 0) for (int a = cls[i][j]; a < M; a += t) c[a]++; } }
      }
    }
    int def = 0; for (int j = 0; j < R; j++) for (int a = 0; a < M; a++) if (cov[(long)j * M + a] < R - j) def += R - j - cov[(long)j * M + a];
    pthread_mutex_lock(&mu);
    if (def < bestdef) { bestdef = def; memcpy(bestN, Nres, sizeof(long) * NP); memcpy(bestcopy, cls, sizeof(int) * 8 * NP); fprintf(stderr, "seed %d deficit %d\n", seed, def); }
    if (def == 0) found = 1;
    pthread_mutex_unlock(&mu);
  }
  return 0;
}
int main(int argc, char **argv) {
  if (argc > 6) ITERS = atol(argv[6]);
  M = atoi(argv[1]); R = atoi(argv[2]); FILE *f = fopen(argv[3], "r"); SEEDS = atoi(argv[4]); NT = atoi(argv[5]);
  NP = 0; int t; long p;
  while (fscanf(f, "%d %ld", &t, &p) == 2) { T[NP] = t; PP[NP] = p;
    if (p > 0) { DL[NP] = malloc(sizeof(int) * p); for (long x = 0; x < p; x++) DL[NP][x] = -1; long x = 1; for (int e = 0; e < t; e++) { DL[NP][x] = e; x = x * 2 % p; } }
    NP++; }
  pthread_t th[256]; for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, work, 0); for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  printf("M %d R %d best deficit %d\n", M, R, bestdef);
  if (bestdef == 0) for (int i = 0; i < NP; i++) { printf("%d %ld %ld", T[i], PP[i], bestN[i]); for (int j = 0; j < R; j++) printf(" %d", bestcopy[i][j]); printf("\n"); }
  return 0;
}

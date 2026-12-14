// P_r + powers of 2: exhaustive minima of Omega(n - s) over s with s_2(s) <= k, k = 1, 2.
// Usage: ./prk LOG2X   (X = 2^LOG2X). Omega table as uint8 for m < X.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>
static double wt(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
#define omp_get_wtime wt


#define MAXV 40
static uint8_t *Om; static uint64_t X; static int LX, NT;
static uint64_t h1o[64], h1e[64], h2[64], last1o[64], last1e[64], last2[64], dy1o[64][8];
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static volatile uint64_t nextblk = 0;
static void *work(void *arg) {
  uint64_t lh1o[64] = {0}, lh1e[64] = {0}, lh2[64] = {0};
  uint64_t ll1o[64] = {0}, ll1e[64] = {0}, ll2[64] = {0};
  uint64_t ldy[64][8]; memset(ldy, 0, sizeof ldy);
  const uint64_t B = 1 << 16;
  for (;;) {
    uint64_t blk = __sync_fetch_and_add(&nextblk, 1);
    uint64_t lo = blk * B, hi = lo + B; if (lo >= X) break; if (hi > X) hi = X; if (lo < 4) lo = 4;
    for (uint64_t n = lo; n < hi; n++) {
      int g1 = MAXV;
      for (uint64_t a = 1; a <= n - 2; a <<= 1) { int v = Om[n - a]; if (v < g1) { g1 = v; if (g1 <= 1) break; } }
      int g2 = Om[n] < g1 ? Om[n] : g1;
      if (g2 > 1) {
        for (uint64_t a = 1; a <= n - 2 && g2 > 1; a <<= 1)
          for (uint64_t b = a << 1; a + b <= n - 2; b <<= 1) { int v = Om[n - a - b]; if (v < g2) { g2 = v; if (g2 <= 1) break; } }
      }
      if (n & 1) { lh1o[g1]++; if (n > ll1o[g1]) ll1o[g1] = n; int lg = 63 - __builtin_clzll(n); for (int v = 2; v < 8; v++) if (g1 >= v) ldy[lg][v]++; }
      else { lh1e[g1]++; if (n > ll1e[g1]) ll1e[g1] = n; }
      lh2[g2]++; if (n > ll2[g2]) ll2[g2] = n;
    }
  }
  pthread_mutex_lock(&mu);
  for (int v = 0; v < 64; v++) {
    h1o[v] += lh1o[v]; h1e[v] += lh1e[v]; h2[v] += lh2[v];
    if (ll1o[v] > last1o[v]) last1o[v] = ll1o[v];
    if (ll1e[v] > last1e[v]) last1e[v] = ll1e[v];
    if (ll2[v] > last2[v]) last2[v] = ll2[v];
    for (int w = 0; w < 8; w++) dy1o[v][w] += ldy[v][w];
  }
  pthread_mutex_unlock(&mu);
  return 0;
}
int main(int argc, char **argv) {
  LX = argc > 1 ? atoi(argv[1]) : 24;
  X = 1ULL << LX;
  Om = calloc(X, 1);
  if (!Om) { fprintf(stderr, "oom\n"); return 1; }
  double t0 = omp_get_wtime();
  for (uint64_t q = 2; q < X; q *= 2) for (uint64_t m = q; m < X; m += q) Om[m]++;
  for (uint64_t p = 3; p < X; p += 2) {
    if (Om[p]) continue;   // p prime iff no smaller prime has marked it
    for (uint64_t q = p; q < X; ) {
      for (uint64_t m = q; m < X; m += q) Om[m]++;
      if (q > (X - 1) / p) break;
      q *= p;
    }
  }

  fprintf(stderr, "sieve done %.1fs\n", omp_get_wtime() - t0);
  // g1: min over a>=0, 2^a <= n-2 of Om[n-2^a]; g2: min over s_2(s)<=2 (incl s=0), s <= n-2.
  NT = argc > 2 ? atoi(argv[2]) : 64;
  pthread_t th[256]; long ids[256];
  for (long t = 0; t < NT; t++) { ids[t] = t; pthread_create(&th[t], 0, work, &ids[t]); }
  for (long t = 0; t < NT; t++) pthread_join(th[t], 0);
  printf("X=2^%d  time %.1fs\n", LX, omp_get_wtime() - t0);
  printf("k=1 odd n: g1 histogram (value: count, largest n)\n");
  for (int v = 0; v < 64; v++) if (h1o[v]) printf("  %d: %llu  last=%llu\n", v, (unsigned long long)h1o[v], (unsigned long long)last1o[v]);
  printf("k=1 even n (a>=0 allowed):\n");
  for (int v = 0; v < 64; v++) if (h1e[v]) printf("  %d: %llu  last=%llu\n", v, (unsigned long long)h1e[v], (unsigned long long)last1e[v]);
  printf("k<=2 all n: g2 histogram\n");
  for (int v = 0; v < 64; v++) if (h2[v]) printf("  %d: %llu  last=%llu\n", v, (unsigned long long)h2[v], (unsigned long long)last2[v]);
  printf("odd n with g1 >= v per dyadic block [2^j, 2^{j+1}): j: v=2..7 counts\n");
  for (int j = 2; j < LX; j++) { printf("  %2d:", j); for (int v = 2; v < 8; v++) printf(" %llu", (unsigned long long)dy1o[j][v]); printf("\n"); }
  return 0;
}

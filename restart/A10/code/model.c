// model.c: Cramér model with local factors for f(n), odd n.
// Model: odd t is prime with probability 2*C_y/ln t if t has no prime factor in [3,y], else 0
// (exact primality used for t < 2^22). Candidates: even m, s_2(m) <= k, m <= n-3; p=2 exact.
// For every odd n in [2^L, 2^{L+1}) computes Pfail(n,k) = prod_m (1 - p(n-m)).
// Output: expected number of odd n in the block failing budget k, split by n mod 15 == 0,
// histogram of lambda, and the top-weight n.
// Build: python3 -m ziglang cc -O3 -march=native -pthread model.c -o model -lm
// Run:   ./model L k y threads
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <pthread.h>

static uint64_t *rough, *prime; // bit i <-> odd 2i+1
static uint64_t TMAX; static int L, K, NT; static double CY; static uint32_t Y;
#define SMALL (1ULL<<22)

static inline int getb(uint64_t *b, uint64_t t){ uint64_t i = t >> 1; return (b[i>>6] >> (i&63)) & 1; }

static double ptab[70]; // 2*CY/ln t by bit length (refined below)
static inline double pr(uint64_t t){
  if (t < 3) return 0;              // t even excluded by construction; t=1 not prime
  if (t < SMALL) return getb(prime, t) ? 1.0 : 0.0;
  if (!getb(rough, t)) return 0.0;
  double p = 2.0*CY/log((double)t); return p > 1 ? 1 : p;
}

typedef struct { int id; double sum, sum15; double hist[64]; double topw[8]; uint64_t topn[8]; } targ;

static void addtop(targ *a, double w, uint64_t n){
  int j = 7; if (w <= a->topw[7]) return;
  while (j > 0 && a->topw[j-1] < w){ a->topw[j] = a->topw[j-1]; a->topn[j] = a->topn[j-1]; j--; }
  a->topw[j] = w; a->topn[j] = n;
}

static double logfail(uint64_t n){
  int maxbit = 63 - __builtin_clzll(n);
  if (__builtin_popcountll(n-2) <= K) return -INFINITY; // p = 2
  double s = 0;
  // m = 0
  { double p = pr(n); if (p >= 1) return -INFINITY; s += log1p(-p); }
  for (int a = 1; a <= maxbit; a++){
    uint64_t m1 = 1ULL<<a; if (m1 + 3 > n) break;
    if (K >= 1){ double p = pr(n-m1); if (p >= 1) return -INFINITY; s += log1p(-p); }
    if (K >= 2) for (int b = a+1; b <= maxbit; b++){
      uint64_t m2 = m1 | (1ULL<<b); if (m2 + 3 > n) break;
      double p = pr(n-m2); if (p >= 1) return -INFINITY; s += log1p(-p);
      if (K >= 3) for (int c = b+1; c <= maxbit; c++){
        uint64_t m3 = m2 | (1ULL<<c); if (m3 + 3 > n) break;
        double q = pr(n-m3); if (q >= 1) return -INFINITY; s += log1p(-q);
      }
    }
  }
  return s;
}

static void *thr(void *v){
  targ *a = v; uint64_t lo = 1ULL<<L, hi = lo<<1; uint64_t BS = 1<<14;
  for (uint64_t blk = a->id; lo + blk*BS < hi; blk += NT){
    uint64_t s = lo + blk*BS, e = s + BS; if (e > hi) e = hi;
    for (uint64_t n = s|1; n < e; n += 2){
      double lf = logfail(n); double w = exp(lf);
      a->sum += w; if (n % 15 == 0) a->sum15 += w;
      if (lf > -INFINITY){ int h = (int)(-lf); if (h > 63) h = 63; a->hist[h] += 1; }
      addtop(a, w, n);
    }
  }
  return 0;
}

static void sieve(uint64_t *b, uint64_t N, uint32_t lim, int roughmode){
  uint64_t nw = (N/2+63)/64;
  for (uint64_t w = 0; w < nw; w++) b[w] = ~0ULL;
  b[0] &= ~1ULL; // 1
  for (uint32_t q = 3; q <= lim; q += 2){
    int isq = 1; for (uint32_t r = 3; r*r <= q; r += 2) if (q % r == 0){ isq = 0; break; }
    if (!isq) continue;
    uint64_t st = roughmode ? 3ULL*q : (uint64_t)q*q; // rough: q itself stays (prime), multiples >= 3q removed
    for (uint64_t t = st; t < N; t += 2*q){ uint64_t i = t>>1; b[i>>6] &= ~(1ULL<<(i&63)); }
  }
}

int main(int argc, char **argv){
  L = atoi(argv[1]); K = atoi(argv[2]); Y = atoi(argv[3]); NT = atoi(argv[4]);
  TMAX = 1ULL << (L+1);
  CY = 1; for (uint32_t q = 3; q <= Y; q += 2){ int isq = 1; for (uint32_t r = 3; r*r <= q; r += 2) if (q%r==0){isq=0;break;} if (isq) CY /= (1.0 - 1.0/q); }
  rough = malloc((TMAX/2+63)/64*8); prime = malloc((SMALL/2+63)/64*8);
  sieve(rough, TMAX, Y, 1); sieve(prime, SMALL, 1u<<11, 0);
  pthread_t th[512]; targ *ta = calloc(NT, sizeof(targ));
  for (int i = 0; i < NT; i++){ ta[i].id = i; pthread_create(&th[i], 0, thr, &ta[i]); }
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  double S = 0, S15 = 0, H[64] = {0}; targ top = {0};
  for (int i = 0; i < NT; i++){ S += ta[i].sum; S15 += ta[i].sum15; for (int h = 0; h < 64; h++) H[h] += ta[i].hist[h]; for (int j = 0; j < 8; j++) addtop(&top, ta[i].topw[j], ta[i].topn[j]); }
  printf("L=%d k=%d y=%u C_y=%.4f expected_fail=%.6g  of_which_n%%15==0: %.6g\n", L, K, Y, CY, S, S15);
  printf("hist floor(-log Pfail):"); for (int h = 0; h < 64; h++) if (H[h] > 0) printf(" %d:%.0f", h, H[h]); printf("\n");
  printf("top:"); for (int j = 0; j < 8; j++) printf(" %llu(%.3g)", (unsigned long long)top.topn[j], top.topw[j]); printf("\n");
  return 0;
}

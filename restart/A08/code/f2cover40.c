// Covering radius of degree-n irreducibles in F_2[t] under Hamming distance on the
// n lower coefficients. d(f) = min{ wt(f - P) : P monic irreducible, deg P = n }.
// Usage: f2cover n [threads]
// Prints: number of irreducibles, histogram of d(f), max d, up to 20 farthest f (hex, with leading bit).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <immintrin.h>
#include <pthread.h>

static int N, T;
static uint64_t *IRR;   // bitset of irreducible x (F = 2^N | x)
static uint64_t NW;     // number of 64-bit words = 2^N/64

typedef unsigned __int128 u128;
static inline u128 clmul(uint64_t a, uint64_t b) {
  __m128i r = _mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)a), _mm_cvtsi64_si128((long long)b), 0);
  uint64_t lo = (uint64_t)_mm_cvtsi128_si64(r), hi = (uint64_t)_mm_extract_epi64(r, 1);
  return ((u128)hi << 64) | lo;
}
typedef struct { uint64_t F, mu, mask; int n; } Mod;
static uint64_t polydiv_t2n(uint64_t F, int n) { // floor(t^{2n} / F), deg F = n, result deg n
  // long division on 128-bit numerator t^{2n}
  unsigned __int128 a = ((unsigned __int128)1) << (2 * n), q = 0;
  for (int i = 2 * n; i >= n; i--) {
    if ((a >> i) & 1) { a ^= ((unsigned __int128)F) << (i - n); q |= ((unsigned __int128)1) << (i - n); }
  }
  return (uint64_t)q;
}
static inline uint64_t red(const Mod *m, u128 a) { // a of degree < 2n-1
  uint64_t hi = (uint64_t)(a >> m->n);
  uint64_t q = (uint64_t)(clmul(hi, m->mu) >> m->n);
  return (uint64_t)((a ^ clmul(q, m->F)) & m->mask);
}
static inline uint64_t mulm(const Mod *m, uint64_t a, uint64_t b) { return red(m, clmul(a, b)); }
static uint64_t pgcd(uint64_t a, uint64_t b) {
  while (b) {
    int db = 63 - __builtin_clzll(b);
    while (a && (63 - __builtin_clzll(a)) >= db) a ^= b << ((63 - __builtin_clzll(a)) - db);
    uint64_t t = a; a = b; b = t;
  }
  return a;
}
static int primes_of_n[16], npn;
static int is_irred(uint64_t x) {
  int n = N;
  uint64_t F = (1ULL << n) | x;
  if (!(x & 1)) return n == 1 && x == 0 ? 1 : 0;
  if (!(__builtin_popcountll(F) & 1)) return 0;
  Mod m = {F, polydiv_t2n(F, n), (1ULL << n) - 1, n};
  // compute t^{2^i} for i = 1..n
  uint64_t y = 2 & m.mask; if (n == 1) y = red(&m, (u128)2);
  uint64_t pw[64];
  pw[0] = y;
  for (int i = 1; i <= n; i++) { y = mulm(&m, y, y); pw[i] = y; }
  uint64_t tt = (n == 1) ? red(&m, (u128)2) : 2;
  if (pw[n] != tt) return 0;
  for (int k = 0; k < npn; k++) {
    int e = n / primes_of_n[k];
    uint64_t g = pgcd(F, pw[e] ^ tt);
    if (g != 1) return 0;
  }
  return 1;
}
static void *irr_worker(void *arg) {
  long id = (long)arg;
  uint64_t lo = NW * id / T, hi = NW * (id + 1) / T;
  for (uint64_t w = lo; w < hi; w++) {
    uint64_t bits = 0;
    for (int b = 1; b < 64; b += 2) { // only odd x
      uint64_t x = (w << 6) | b;
      if (is_irred(x)) bits |= 1ULL << b;
    }
    IRR[w] = bits;
  }
  return 0;
}
static uint64_t *V, *FR, *NX;
static const uint64_t MSK[6] = {0x5555555555555555ULL, 0x3333333333333333ULL, 0x0f0f0f0f0f0f0f0fULL,
                                0x00ff00ff00ff00ffULL, 0x0000ffff0000ffffULL, 0x00000000ffffffffULL};
static uint64_t cnt_part[256];
static void *bfs_worker(void *arg) {
  long id = (long)arg;
  uint64_t lo = NW * id / T, hi = NW * (id + 1) / T, c = 0;
  int jmax = N < 6 ? N : 6;
  for (uint64_t w = lo; w < hi; w++) {
    uint64_t x = FR[w], acc = 0;
    for (int j = 0; j < jmax; j++) { int s = 1 << j; acc |= ((x & MSK[j]) << s) | ((x >> s) & MSK[j]); }
    for (int j = 6; j < N; j++) acc |= FR[w ^ (1ULL << (j - 6))];
    acc &= ~V[w];
    NX[w] = acc;
    c += __builtin_popcountll(acc);
  }
  cnt_part[id] = c;
  return 0;
}
static void run(void *(*fn)(void *)) {
  pthread_t th[256];
  for (long i = 0; i < T; i++) pthread_create(&th[i], 0, fn, (void *)i);
  for (long i = 0; i < T; i++) pthread_join(th[i], 0);
}
int main(int argc, char **argv) {
  N = atoi(argv[1]); T = argc > 2 ? atoi(argv[2]) : 64;
  if (N < 6 || N > 40) { fprintf(stderr, "6<=n<=40\n"); return 1; }
  int nn = N; npn = 0;
  for (int p = 2; p <= nn; p++) if (nn % p == 0) { primes_of_n[npn++] = p; while (nn % p == 0) nn /= p; }
  NW = (1ULL << N) / 64;
  IRR = calloc(NW, 8); V = calloc(NW, 8); FR = calloc(NW, 8); NX = calloc(NW, 8);
  run(irr_worker);
  uint64_t nirr = 0; for (uint64_t w = 0; w < NW; w++) nirr += __builtin_popcountll(IRR[w]);
  printf("n=%d irreducibles=%llu\n", N, (unsigned long long)nirr);
  memcpy(V, IRR, NW * 8); memcpy(FR, IRR, NW * 8);
  printf("d=0 count=%llu\n", (unsigned long long)nirr);
  uint64_t TG[3] = {0, 1, (1ULL << N) - 1}; const char *TN[3] = {"t^n", "t^n+1", "all-ones"}; int TD[3] = {-1,-1,-1};
  for (int i = 0; i < 3; i++) if ((V[TG[i] >> 6] >> (TG[i] & 63)) & 1) TD[i] = 0;
  int d = 0;
  for (;;) {
    run(bfs_worker);
    uint64_t c = 0; for (int i = 0; i < T; i++) c += cnt_part[i];
    if (!c) break;
    d++;
    printf("d=%d count=%llu\n", d, (unsigned long long)c);
    for (uint64_t w = 0; w < NW; w++) V[w] |= NX[w];
    for (int i = 0; i < 3; i++) if (TD[i] < 0 && ((NX[TG[i] >> 6] >> (TG[i] & 63)) & 1)) TD[i] = d;
    uint64_t *t = FR; FR = NX; NX = t;
  }
  printf("maxd=%d\n", d);
  { uint64_t cls[4] = {0,0,0,0};
    for (uint64_t w = 0; w < NW; w++) { uint64_t x = FR[w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; uint64_t f = (1ULL << N) | (w << 6) | b; int f0 = f & 1, f1 = __builtin_popcountll(f) & 1; cls[f0 * 2 + f1]++; } }
    printf("farthest layer by class (f(0),f(1)): (0,0)=%llu (0,1)=%llu (1,0)=%llu (1,1)=%llu\n", (unsigned long long)cls[0], (unsigned long long)cls[1], (unsigned long long)cls[2], (unsigned long long)cls[3]); }
  for (int i = 0; i < 3; i++) printf("d(%s)=%d\n", TN[i], TD[i]);
  // farthest f = FR set
  int shown = 0;
  for (uint64_t w = 0; w < NW && shown < 20; w++) {
    uint64_t x = FR[w];
    while (x && shown < 20) { int b = __builtin_ctzll(x); x &= x - 1; printf("far f=0x%llx\n", (unsigned long long)((1ULL << N) | (w << 6) | b)); shown++; }
  }
  // distance of t^n: compute by checking layers is lost; recompute directly via ball search
  return 0;
}

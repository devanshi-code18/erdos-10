// Exhaustive search for E_2 inside a Fermat class: odd n = M*u with M = 2^(2^j) - 1 (j = 4: 65535, j = 5: 2^32-1).
// For such n, a pair candidate m (even, s_2(m) <= 2) with gcd(m, M) > 1 gives q | n - m for a prime q | M, hence a
// composite n - m unless n - m = q; those candidates are skipped, and the exceptional case n - m = q (q | M prime)
// is tested separately. Remaining candidates: small-prime prefilter, then Miller-Rabin (Sinclair 7 bases, n < 2^63).
// Output: n b°(n) witness_m for every odd n = M*u in [LO, HI) with b°(n) >= 3.
// Build: python3 -m ziglang cc -O3 -march=native -pthread fclass.c -o fclass
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
typedef uint64_t u64; typedef unsigned __int128 u128;

static inline u64 mont_inv(u64 n) { u64 x = n; for (int i = 0; i < 6; i++) x *= 2 - n * x; return x; }
static inline u64 mont_mul(u64 a, u64 b, u64 n, u64 nneg) {
  u128 t = (u128)a * b; u64 m = (u64)t * nneg; u128 u = t + (u128)m * n; u64 r = (u64)(u >> 64); return r >= n ? r - n : r; }
static int mr_base(u64 n, u64 a, u64 d, int s, u64 nneg, u64 r1, u64 r2) {
  a %= n; if (a == 0) return 1;
  u64 x = mont_mul(a, r2, n, nneg), res = r1, e = d;
  while (e) { if (e & 1) res = mont_mul(res, x, n, nneg); x = mont_mul(x, x, n, nneg); e >>= 1; }
  u64 one = r1, mone = n - r1;
  if (res == one || res == mone) return 1;
  for (int i = 1; i < s; i++) { res = mont_mul(res, res, n, nneg); if (res == mone) return 1; if (res == one) return 0; }
  return 0; }
static int is_prime(u64 n) {
  static const u64 sp[] = {3,5,7,11,13,17,19,23,29,31,37,41,43,47};
  if (n < 2) return 0; if (n % 2 == 0) return n == 2;
  for (int i = 0; i < 14; i++) { if (n == sp[i]) return 1; if (n % sp[i] == 0) return 0; }
  if (n < 2209) return 1;
  u64 d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
  u64 nneg = -mont_inv(n), r1 = (u64)(((u128)1 << 64) % n), r2 = (u64)((u128)r1 * r1 % n);
  static const u64 B[7] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
  for (int i = 0; i < 7; i++) if (!mr_base(n, B[i], d, s, nneg, r1, r2)) return 0;
  return 1; }

static u64 M; static int nMq; static u64 Mq[16];       // prime factors of M
#define NPF 24
static const u64 PF[NPF] = {7,11,13,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107};
static int npf;  static u64 pf[NPF];                    // prefilter primes not dividing M
// candidate list for exponents < 64 (filtered per n by m <= n-3)
static int nc; static u64 cand[4096]; static uint8_t cmod[4096][NPF];
static u64 U0, U1, chunk = 1 << 20; static u64 nextu;
typedef struct { u64 n; int w; u64 wit; } rec_t;
static rec_t *out; static size_t nout, cap; static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static u64 tests_total;

static int exact_bodd(u64 n, int from, u64 *wit) {
  int nb = 64 - __builtin_clzll(n);
  for (int w = from; w <= 10; w++) {
    if (w > nb - 1) continue;
    int idx[16]; for (int i = 0; i < w; i++) idx[i] = i + 1;
    for (;;) {
      u64 m = 0; for (int i = 0; i < w; i++) m |= 1ull << idx[i];
      if (m + 3 <= n && is_prime(n - m)) { *wit = m; return w; }
      int i = w - 1; while (i >= 0 && idx[i] == nb - 1 - (w - 1 - i)) i--;
      if (i < 0) break; idx[i]++; for (int k = i + 1; k < w; k++) idx[k] = idx[k - 1] + 1;
    }
  }
  return 99; }

static void *worker(void *arg) {
  (void)arg; u64 tests = 0;
  for (;;) {
    u64 ub = __atomic_fetch_add(&nextu, chunk, __ATOMIC_RELAXED);
    if (ub >= U1) break;
    u64 ue = ub + chunk < U1 ? ub + chunk : U1;
    for (u64 u = ub | 1; u < ue; u += 2) {
      u64 n = M * u;
      uint8_t nm[NPF]; for (int i = 0; i < npf; i++) nm[i] = (uint8_t)(n % pf[i]);
      int covered = 0;
      // exceptional case n - m = q for a prime q | M (then n - m is prime)
      for (int i = 0; i < nMq && !covered; i++) { u64 x = n - Mq[i]; if (__builtin_popcountll(x) <= 2) covered = 1; }
      for (int c = 0; c < nc && !covered; c++) {
        u64 m = cand[c]; if (m + 3 > n) break;   // cand sorted increasingly
        if (n - m > 107) {   // prefilter only where q | n - m implies n - m composite
          int dead = 0; for (int i = 0; i < npf; i++) if (nm[i] == cmod[c][i]) { dead = 1; break; }
          if (dead) continue;
        }
        tests++;
        if (is_prime(n - m)) covered = 1;
      }
      if (!covered) {
        u64 wit = 0; int w = exact_bodd(n, 0, &wit);
        if (w <= 2) { fprintf(stderr, "BUG: n=%llu has weight-%d rep m=%llu\n", (unsigned long long)n, w, (unsigned long long)wit); exit(2); }
        pthread_mutex_lock(&mu);
        if (nout == cap) { cap = cap ? 2 * cap : 4096; out = realloc(out, cap * sizeof(rec_t)); }
        out[nout++] = (rec_t){n, w, wit};
        pthread_mutex_unlock(&mu);
      }
    }
  }
  __atomic_fetch_add(&tests_total, tests, __ATOMIC_RELAXED);
  return NULL; }
static int cmpr(const void *a, const void *b) { u64 x = ((rec_t*)a)->n, y = ((rec_t*)b)->n; return x < y ? -1 : x > y; }
static int cmpu(const void *a, const void *b) { u64 x = *(u64*)a, y = *(u64*)b; return x < y ? -1 : x > y; }

int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: fclass j LO HI threads\n"); return 1; }
  int j = atoi(argv[1]); u64 LO = strtoull(argv[2], 0, 0), HI = strtoull(argv[3], 0, 0); int T = atoi(argv[4]);
  if (HI > (1ull << 63)) { fprintf(stderr, "HI must be <= 2^63\n"); return 1; }
  M = (j == 5) ? 0xFFFFFFFFull : (1ull << (1 << j)) - 1;
  // factor M by trial division
  { u64 x = M; for (u64 q = 3; q * q <= x; q += 2) if (x % q == 0) { Mq[nMq++] = q; while (x % q == 0) x /= q; } if (x > 1) Mq[nMq++] = x; }
  for (int i = 0; i < NPF; i++) if (M % PF[i]) pf[npf++] = PF[i];
  // candidates: even m with s_2(m) <= 2, bits 1..62, gcd(m, M) = 1
  u64 tmp[4096]; int t = 0;
  tmp[t++] = 0;
  for (int a = 1; a < 63; a++) tmp[t++] = 1ull << a;
  for (int a = 2; a < 63; a++) for (int b = 1; b < a; b++) tmp[t++] = (1ull << a) + (1ull << b);
  qsort(tmp, t, sizeof(u64), cmpu);
  for (int i = 0; i < t; i++) {
    u64 m = tmp[i]; int ok = 1;
    for (int k = 0; k < nMq; k++) if (m % Mq[k] == 0) ok = 0;   // q | m  =>  q | n - m (n = 0 mod M); m = 0 included
    if (!ok) continue;
    cand[nc] = m; for (int k = 0; k < npf; k++) cmod[nc][k] = (uint8_t)(m % pf[k]); nc++;
  }
  U0 = (LO + M - 1) / M; U1 = (HI + M - 1) / M; nextu = U0;   // n = M*u in [LO, HI)
  pthread_t th[512]; for (int i = 0; i < T; i++) pthread_create(&th[i], 0, worker, 0);
  for (int i = 0; i < T; i++) pthread_join(th[i], 0);
  qsort(out, nout, sizeof(rec_t), cmpr);
  for (size_t i = 0; i < nout; i++) printf("%llu %d %llu\n", (unsigned long long)out[i].n, out[i].w, (unsigned long long)out[i].wit);
  fprintf(stderr, "# fclass j=%d M=%llu factors=%d LO=%llu HI=%llu candidates_kept=%d of %d MR_tests=%llu exceptions=%zu\n",
          j, (unsigned long long)M, nMq, (unsigned long long)LO, (unsigned long long)HI, nc, t, (unsigned long long)tests_total, nout);
  return 0; }

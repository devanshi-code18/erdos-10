// Implementation A: forward from primes.
// For odd n in [LO,HI): decide whether some odd prime p = n - m with m even, s_2(m) <= J (J = 1 or 2).
// Odd primes in the window [B - 2^K, B + W) are sieved into an odd-only bitmap; every m < 2^K with
// s_2(m) <= J marks p + m (shifted OR). Uncovered n are tested against m >= 2^K by deterministic
// Miller-Rabin (Sinclair 7-base set, valid for all n < 2^64).
// For each uncovered n (b°(n) > J) we compute b°(n) exactly (weights J+1, J+2, ...) and print
//   n bodd witness_m
// Final line: "# count" summary per dyadic interval on stderr.
// Build: python3 -m ziglang cc -O3 -march=native -pthread fwd.c -o fwd
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <math.h>

typedef uint64_t u64;
typedef unsigned __int128 u128;

static int K = 18;            // window extension 2^K
static int J = 2;             // weight budget for the coverage test
static u64 W = 1ull << 23;    // segment length (numbers), multiple of 128
static u64 LO, HI;
static uint32_t *bp; static size_t nbp;  // odd base primes
static u64 *shifts; static int nshift;   // m < 2^K, even, s_2(m) <= J

// ---------- Miller-Rabin ----------
static inline u64 mulmod(u64 a, u64 b, u64 n) { return (u64)((u128)a * b % n); }
static inline u64 mont_inv(u64 n) { u64 x = n; for (int i = 0; i < 6; i++) x *= 2 - n * x; return x; } // n^{-1} mod 2^64
static inline u64 mont_mul(u64 a, u64 b, u64 n, u64 nneg) {
  u128 t = (u128)a * b; u64 m = (u64)t * nneg; u128 u = t + (u128)m * n;
  u64 r = (u64)(u >> 64);  // n < 2^63 so no overflow
  return r >= n ? r - n : r;
}
static int mr_base(u64 n, u64 a, u64 d, int s, u64 nneg, u64 r1, u64 r2) {
  // Montgomery form: x~ = x * 2^64 mod n ; r1 = 2^64 mod n, r2 = 2^128 mod n
  a %= n; if (a == 0) return 1;
  u64 x = mont_mul(a, r2, n, nneg);  // a in Montgomery form
  u64 res = r1;                       // 1 in Montgomery form
  u64 e = d;
  while (e) { if (e & 1) res = mont_mul(res, x, n, nneg); x = mont_mul(x, x, n, nneg); e >>= 1; }
  u64 one = r1, mone = n - r1;
  if (res == one || res == mone) return 1;
  for (int i = 1; i < s; i++) { res = mont_mul(res, res, n, nneg); if (res == mone) return 1; if (res == one) return 0; }
  return 0;
}
static const uint32_t smallp[] = {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};
static int is_prime_u64(u64 n) {
  if (n < 2) return 0;
  if (n % 2 == 0) return n == 2;
  for (unsigned i = 0; i < sizeof(smallp)/sizeof(smallp[0]); i++) { if (n == smallp[i]) return 1; if (n % smallp[i] == 0) return 0; }
  if (n < 101 * 101) return 1;
  u64 d = n - 1; int s = 0; while ((d & 1) == 0) { d >>= 1; s++; }
  u64 nneg = -mont_inv(n);
  u64 r1 = (u64)(((u128)1 << 64) % n);
  u64 r2 = mulmod(r1, r1, n);
  static const u64 bases[7] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
  for (int i = 0; i < 7; i++) if (!mr_base(n, bases[i], d, s, nneg, r1, r2)) return 0;
  return 1;
}

// ---------- sieve: odd-only bitmap of primes for values L + 2j, j < nbits (L odd, may be <= 0) ----------
static void sieve_odd(int64_t L, u64 nbits, u64 *bits) {
  u64 nw = (nbits + 63) / 64;
  memset(bits, 0xff, nw * 8);
  if (nbits % 64) bits[nw - 1] = (1ull << (nbits % 64)) - 1;
  int64_t H = L + 2 * (int64_t)nbits;  // exclusive
  // values < 3 are not odd primes
  for (int64_t v = L; v < 3 && v < H; v += 2) { u64 j = (u64)((v - L) / 2); bits[j >> 6] &= ~(1ull << (j & 63)); }
  for (size_t i = 0; i < nbp; i++) {
    int64_t q = bp[i];
    if (q * q >= H) break;
    int64_t start = q * q;
    if (start < L) { int64_t r = L % q; if (r < 0) r += q; start = L + (r ? q - r : 0); if ((start & 1) == 0) start += q; }
    for (u64 j = (u64)((start - L) / 2); j < nbits; j += (u64)q) bits[j >> 6] &= ~(1ull << (j & 63));
  }
}

static inline int s2(u64 x) { return __builtin_popcountll(x); }

// exact b°(n) for odd n given that no m with weight <= J works; returns weight and witness m
static int exact_bodd(u64 n, int from, u64 *wit) {
  int nb = 64 - __builtin_clzll(n);
  for (int w = from; w <= 12; w++) {
    // enumerate even m < n with s_2(m) == w, bits from {1..nb-1}
    int idx[16];
    for (int i = 0; i < w; i++) idx[i] = i + 1;  // bit positions, increasing
    if (w > nb - 1) continue;
    while (1) {
      u64 m = 0; for (int i = 0; i < w; i++) m |= 1ull << idx[i];
      if (m + 3 <= n && is_prime_u64(n - m)) { *wit = m; return w; }
      // next combination
      int i = w - 1;
      while (i >= 0 && idx[i] == nb - 1 - (w - 1 - i)) i--;
      if (i < 0) break;
      idx[i]++; for (int k = i + 1; k < w; k++) idx[k] = idx[k - 1] + 1;
    }
  }
  return 99;
}

// does some m >= 2^K with s_2(m) <= J (m even) give a prime n - m ?
static int far_cover(u64 n) {
  for (int a = K; a < 64; a++) {
    u64 A = 1ull << a; if (A + 3 > n) break;
    if (is_prime_u64(n - A)) return 1;
    if (J >= 2) for (int b = 1; b < a; b++) { u64 m = A + (1ull << b); if (m + 3 > n) break; if (is_prime_u64(n - m)) return 1; }
  }
  return 0;
}

typedef struct { u64 n; int w; u64 wit; } rec_t;
static rec_t *out; static size_t nout, capout; static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static u64 nseg, nextseg; static u64 survivors_total;
static u64 primes_total;

static void *worker(void *arg) {
  (void)arg;
  u64 S = 1ull << K;
  u64 pbits = (W + S) / 2; u64 *P = aligned_alloc(64, ((pbits + 63) / 64 + 8) * 8);
  u64 rwords = W / 128; u64 *R = aligned_alloc(64, (rwords + 8) * 8);
  u64 surv = 0, primes = 0;
  for (;;) {
    u64 s = __atomic_fetch_add(&nextseg, 1, __ATOMIC_RELAXED);
    if (s >= nseg) break;
    u64 B = LO + s * W;  // segment covers odd n in [B, B+W); LO is multiple of 128
    int64_t L = (int64_t)B - (int64_t)S + 1;  // smallest odd value in window
    sieve_odd(L, pbits, P);
    u64 n = ((B + W <= HI ? W : HI - B) / 2);
    const u64 *t = P + S/128;
    for (u64 j = 0; j < n/64; ++j) primes += s2(t[j]);
    if (n % 64) primes += s2(t[n/64] & ((1ull << (n % 64)) - 1));
    memset(R, 0, rwords * 8);
    // n = B + 1 + 2i ; n - m = L + 2j with j = i + (S - m)/2
    for (int t = 0; t < nshift; t++) {
      u64 o = (S - shifts[t]) / 2; u64 wo = o >> 6; unsigned bo = o & 63;
      const u64 *src = P + wo;
      if (bo == 0) { for (u64 w = 0; w < rwords; w++) R[w] |= src[w]; }
      else { for (u64 w = 0; w < rwords; w++) R[w] |= (src[w] >> bo) | (src[w + 1] << (64 - bo)); }
    }
    for (u64 w = 0; w < rwords; w++) {
      u64 z = ~R[w];
      while (z) {
        int b = __builtin_ctzll(z); z &= z - 1;
        u64 n = B + 1 + 2 * (w * 64 + b);
        if (n >= HI) continue;
        if (n < 3) continue;  // n = 1 has no odd prime: handled separately (excluded)
        surv++;
        if (far_cover(n)) continue;
        u64 wit = 0; int bw = exact_bodd(n, J + 1, &wit);
        pthread_mutex_lock(&mu);
        if (nout == capout) { capout = capout ? 2 * capout : 1024; out = realloc(out, capout * sizeof(rec_t)); }
        out[nout++] = (rec_t){n, bw, wit};
        pthread_mutex_unlock(&mu);
      }
    }
  }
  __atomic_fetch_add(&survivors_total, surv, __ATOMIC_RELAXED);
  __atomic_fetch_add(&primes_total, primes, __ATOMIC_RELAXED);
  free(P); free(R);
  return NULL;
}

static int cmp(const void *a, const void *b) { u64 x = ((rec_t*)a)->n, y = ((rec_t*)b)->n; return x < y ? -1 : x > y; }

int main(int argc, char **argv) {
  if (argc < 6) { fprintf(stderr, "usage: fwd LO HI J K threads [logW]\n"); return 1; }
  LO = strtoull(argv[1], 0, 0); HI = strtoull(argv[2], 0, 0); J = atoi(argv[3]); K = atoi(argv[4]);
  int T = atoi(argv[5]); if (argc > 6) W = 1ull << atoi(argv[6]);
  if (LO % 128) { fprintf(stderr, "LO must be a multiple of 128\n"); return 1; }
  if (HI >= (1ull << 62)) return 1;
  // base primes up to sqrt(HI) + 1
  u64 lim = (u64)sqrtl((long double)HI) + 2;
  char *c = calloc(lim + 1, 1);
  for (u64 i = 2; i * i <= lim; i++) if (!c[i]) for (u64 j = i * i; j <= lim; j += i) c[j] = 1;
  bp = malloc(sizeof(uint32_t) * (lim / 2 + 10));
  for (u64 i = 3; i <= lim; i += 2) if (!c[i]) bp[nbp++] = (uint32_t)i;
  free(c);
  // shifts
  shifts = malloc(sizeof(u64) * 4096);
  shifts[nshift++] = 0;
  for (int a = 1; a < K; a++) shifts[nshift++] = 1ull << a;
  if (J >= 2) for (int a = 2; a < K; a++) for (int b = 1; b < a; b++) shifts[nshift++] = (1ull << a) + (1ull << b);
  nseg = (HI - LO + W - 1) / W;
  pthread_t th[512];
  for (int i = 0; i < T; i++) pthread_create(&th[i], 0, worker, 0);
  for (int i = 0; i < T; i++) pthread_join(th[i], 0);
  qsort(out, nout, sizeof(rec_t), cmp);
  for (size_t i = 0; i < nout; i++) printf("%llu %d %llu\n", (unsigned long long)out[i].n, out[i].w, (unsigned long long)out[i].wit);
  fprintf(stderr, "# LO=%llu HI=%llu J=%d K=%d shifts=%d survivors_after_window=%llu exceptions=%zu odd_primes=%llu\n",
          (unsigned long long)LO, (unsigned long long)HI, J, K, nshift, (unsigned long long)survivors_total, nout, (unsigned long long)primes_total);
  return 0;
}

// Independent check of fclass.c: odd n = M*u, M = 2^(2^j) - 1, in [LO, HI). For each n scan ALL even m with
// s_2(m) <= 2 in increasing order (no use of the class structure), trial division by odd primes < 64, then
// BPSW (strong base-2 Fermat + strong Lucas with Selfridge parameters; no counterexample below 2^64),
// arithmetic by plain 128-bit remainder. Prints every n with no prime n - m (b°(n) >= 3).
// Build: python3 -m ziglang cc -O3 -march=native -pthread fclass_b.c -o fclass_b
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <pthread.h>
typedef uint64_t u64; typedef int64_t i64; typedef unsigned __int128 u128;

static u64 mulm(u64 a, u64 b, u64 n) { return (u64)((u128)a * b % n); }
static u64 powm(u64 a, u64 e, u64 n) { u64 r = 1 % n; a %= n; while (e) { if (e & 1) r = mulm(r, a, n); a = mulm(a, a, n); e >>= 1; } return r; }
static int sprp2(u64 n) {   // strong probable prime to base 2, n odd > 2
  u64 d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
  u64 x = powm(2, d, n); if (x == 1 || x == n - 1) return 1;
  for (int i = 1; i < s; i++) { x = mulm(x, x, n); if (x == n - 1) return 1; }
  return 0; }
static int jacobi(i64 a, u64 n) {  // n odd positive
  u64 aa; int t = 1;
  if (a < 0) { aa = (u64)(-a) % n; if ((n & 3) == 3) t = -t; } else aa = (u64)a % n;
  while (aa) { while (!(aa & 1)) { aa >>= 1; u64 r = n & 7; if (r == 3 || r == 5) t = -t; }
    u64 tmp = aa; aa = n; n = tmp; if ((aa & 3) == 3 && (n & 3) == 3) t = -t; aa %= n; }
  return n == 1 ? t : 0; }
static int is_square(u64 n) { u64 r = (u64)__builtin_sqrt((double)n); while (r * r > n) r--; while ((r + 1) * (r + 1) <= n) r++; return r * r == n; }
static u64 addm(u64 a, u64 b, u64 n) { u128 s = (u128)a + b; return (u64)(s % n); }
static u64 subm(u64 a, u64 b, u64 n) { return a >= b ? a - b : a + (n - b); }
static u64 half(u64 a, u64 n) { return (a & 1) ? (u64)(((u128)a + n) >> 1) : a >> 1; }
static int slprp(u64 n) {  // strong Lucas probable prime, Selfridge method A
  if (is_square(n)) return 0;
  i64 D = 5; for (;;) { int j = jacobi(D, n); if (j == -1) break; if (j == 0 && (u64)(D < 0 ? -D : D) != n) return 0; D = D > 0 ? -D - 2 : -D + 2; }
  u64 P = 1; i64 Qs = (1 - D) / 4; u64 Q = Qs < 0 ? n - ((u64)(-Qs) % n) : (u64)Qs % n; u64 Dm = D < 0 ? n - ((u64)(-D) % n) : (u64)D % n;
  u64 d = n + 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
  // compute U_d, V_d, Q^d by binary method from the top bit
  u64 U = 1, V = P, Qk = Q; int top = 63 - __builtin_clzll(d);
  for (int b = top - 1; b >= 0; b--) {
    U = mulm(U, V, n); V = subm(mulm(V, V, n), addm(Qk, Qk, n), n); Qk = mulm(Qk, Qk, n);   // double
    if ((d >> b) & 1) {   // +1
      u64 U2 = half(addm(mulm(P, U, n), V, n), n); u64 V2 = half(addm(mulm(Dm, U, n), mulm(P, V, n), n), n);
      U = U2; V = V2; Qk = mulm(Qk, Q, n); }
  }
  if (U == 0 || V == 0) return 1;
  for (int r = 1; r < s; r++) { V = subm(mulm(V, V, n), addm(Qk, Qk, n), n); Qk = mulm(Qk, Qk, n); if (V == 0) return 1; }
  return 0; }
static int is_prime_bpsw(u64 n) {
  static const u64 sp[] = {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61};
  if (n < 2) return 0; if (!(n & 1)) return n == 2;
  for (int i = 0; i < 17; i++) { if (n == sp[i]) return 1; if (n % sp[i] == 0) return 0; }
  if (n < 67 * 67) return 1;
  return sprp2(n) && slprp(n); }

static u64 M, U1, nextu, chunk = 1 << 18; static int nc; static u64 cand[4096];
static u64 *res; static size_t nres, capr; static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static void *worker(void *a) { (void)a;
  for (;;) { u64 ub = __atomic_fetch_add(&nextu, chunk, __ATOMIC_RELAXED); if (ub >= U1) break;
    u64 ue = ub + chunk < U1 ? ub + chunk : U1;
    for (u64 u = ub | 1; u < ue; u += 2) { u64 n = M * u; int found = 0;
      for (int c = 0; c < nc; c++) { u64 m = cand[c]; if (m + 3 > n) break; if (is_prime_bpsw(n - m)) { found = 1; break; } }
      if (!found) { pthread_mutex_lock(&mu); if (nres == capr) { capr = capr ? 2 * capr : 4096; res = realloc(res, capr * 8); } res[nres++] = n; pthread_mutex_unlock(&mu); } } }
  return NULL; }
static int cmpu(const void *a, const void *b) { u64 x = *(u64*)a, y = *(u64*)b; return x < y ? -1 : x > y; }
int main(int argc, char **argv) {
  int j = atoi(argv[1]); u64 LO = strtoull(argv[2], 0, 0), HI = strtoull(argv[3], 0, 0); int T = atoi(argv[4]);
  M = (j == 5) ? 0xFFFFFFFFull : (1ull << (1 << j)) - 1;
  // all even m < 2^63 with s_2(m) <= 2, increasing
  for (int a = 0; a < 63; a++) for (int b = 0; b <= a; b++) {
    u64 m = (a == 0) ? 0 : (b == 0 ? (1ull << a) : (b < a ? (1ull << a) + (1ull << b) : 0));
    if (a == 0 && b == 0) cand[nc++] = 0; else if (a > 0 && b == 0) cand[nc++] = m; else if (a > 0 && b > 0 && b < a) cand[nc++] = m; }
  qsort(cand, nc, 8, cmpu);
  nextu = (LO + M - 1) / M; U1 = (HI + M - 1) / M;
  pthread_t th[512]; for (int i = 0; i < T; i++) pthread_create(&th[i], 0, worker, 0); for (int i = 0; i < T; i++) pthread_join(th[i], 0);
  qsort(res, nres, 8, cmpu); for (size_t i = 0; i < nres; i++) printf("%llu\n", (unsigned long long)res[i]);
  fprintf(stderr, "# fclass_b j=%d LO=%llu HI=%llu candidates=%d exceptions=%zu\n", j, (unsigned long long)LO, (unsigned long long)HI, nc, nres);
  return 0; }

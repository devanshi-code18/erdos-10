// Large-q scans over GF(q), q = p^r <= 256 (any characteristic).
// Usage: gfscan p r n mode
//  mode 0: count f (monic deg n) with no irreducible f + c (line a=0)       [Theorem B]
//  mode 1: count f with no irreducible f + c t^a + c' (a in 1..n-1)            [k=2 with a constant]
//  mode 2: count f with no irreducible f + c t + c'  (BBSR m=1 interval)
// Prints counts and up to 5 examples.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int P, R, Q, N;
static uint8_t ADD[256][256], MUL[256][256];
static uint64_t PW[16];
static int pow_int(int b, int e) { int r = 1; while (e--) r *= b; return r; }
static int mod_poly[16];
static int is_irred_fp(int *c, int d) { // c[0..d-1] lower coeffs, monic degree d, over F_P, brute force roots/factors up to d/2
  // test: no monic factor of degree 1..d/2 (trial division)
  for (int a = 1; a <= d / 2; a++) {
    int M = pow_int(P, a);
    for (int g = 0; g < M; g++) {
      int gc[16]; int x = g; for (int i = 0; i < a; i++) { gc[i] = x % P; x /= P; } gc[a] = 1;
      int rem[32]; for (int i = 0; i < d; i++) rem[i] = c[i]; rem[d] = 1;
      for (int i = d; i >= a; i--) { int t = rem[i]; if (t) for (int j = 0; j <= a; j++) rem[i - a + j] = ((rem[i - a + j] - t * gc[j]) % P + P) % P; }
      int z = 1; for (int i = 0; i < a; i++) if (rem[i]) z = 0;
      if (z) return 0;
    }
  }
  return 1;
}
static void field(void) {
  Q = pow_int(P, R);
  if (R == 1) { mod_poly[0] = 0; }
  else {
    for (int code = 0; code < Q; code++) { int c[16]; int x = code; for (int i = 0; i < R; i++) { c[i] = x % P; x /= P; } if (is_irred_fp(c, R)) { for (int i = 0; i < R; i++) mod_poly[i] = c[i]; break; } }
  }
  for (int a = 0; a < Q; a++) for (int b = 0; b < Q; b++) {
    int da[16], db[16], x = a, y = b; for (int i = 0; i < R; i++) { da[i] = x % P; x /= P; db[i] = y % P; y /= P; }
    int s = 0, m = 1; for (int i = 0; i < R; i++) { s += ((da[i] + db[i]) % P) * m; m *= P; }
    ADD[a][b] = s;
    int pr[32] = {0}; for (int i = 0; i < R; i++) for (int j = 0; j < R; j++) pr[i + j] = (pr[i + j] + da[i] * db[j]) % P;
    for (int i = 2 * R - 2; i >= R; i--) { int t = pr[i]; if (t) { pr[i] = 0; for (int j = 0; j < R; j++) pr[i - R + j] = ((pr[i - R + j] - t * mod_poly[j]) % P + P) % P; } }
    int v = 0; m = 1; for (int i = 0; i < R; i++) { v += pr[i] * m; m *= P; }
    MUL[a][b] = v;
  }
}
int main(int argc, char **argv) {
  P = atoi(argv[1]); R = atoi(argv[2]); N = atoi(argv[3]); int mode = atoi(argv[4]);
  field();
  PW[0] = 1; for (int i = 1; i < 16; i++) PW[i] = PW[i - 1] * Q;
  uint64_t QN = PW[N];
  uint8_t *red = calloc(QN, 1);
  uint8_t g[16], h[16], pr[16];
  for (int a = 1; a <= N / 2; a++) for (uint64_t gi = 0; gi < PW[a]; gi++) {
    uint64_t x = gi; for (int i = 0; i < a; i++) { g[i] = x % Q; x /= Q; } g[a] = 1;
    for (uint64_t hi = 0; hi < PW[N - a]; hi++) {
      uint64_t y = hi; for (int i = 0; i < N - a; i++) { h[i] = y % Q; y /= Q; } h[N - a] = 1;
      memset(pr, 0, N + 1);
      for (int i = 0; i <= a; i++) if (g[i]) for (int j = 0; j <= N - a; j++) pr[i + j] = ADD[pr[i + j]][MUL[g[i]][h[j]]];
      uint64_t idx = 0; for (int i = N - 1; i >= 0; i--) idx = idx * Q + pr[i];
      red[idx] = 1;
    }
  }
  uint64_t nirr = 0; for (uint64_t x = 0; x < QN; x++) nirr += !red[x];
  uint64_t bad = 0, bad0 = 0; int shown = 0;
  for (uint64_t x = 0; x < QN; x++) {
    int ok = 0; uint64_t c0dig = x % Q, base0 = x - c0dig;
    if (mode == 0) { for (int v = 0; v < Q && !ok; v++) if (!red[base0 + v]) ok = 1; }
    else {
      int amax = (mode == 2) ? 1 : N - 1; if (mode == 3) amax = N - 1;
      for (int a = 1; a <= amax && !ok; a++) {
        int da = (x / PW[a]) % Q; uint64_t base = base0 - da * PW[a];
        for (int u = 0; u < Q && !ok; u++) for (int v = 0; v < Q && !ok; v++) if (!red[base + u * PW[a] + v]) ok = 1;
      }
    }
    if (!ok && mode == 3) {
      // full budget-2 test: any two positions a<b in [0,n)
      for (int a = 0; a < N && !ok; a++) for (int b = a + 1; b < N && !ok; b++) {
        int da = (x / PW[a]) % Q, db = (x / PW[b]) % Q; uint64_t base = x - da * PW[a] - db * PW[b];
        for (int u = 0; u < Q && !ok; u++) for (int v = 0; v < Q && !ok; v++) if (!red[base + u * PW[a] + v * PW[b]]) ok = 1;
      }
    }
    if (!ok) { bad++; if (c0dig == 0) bad0++; if (shown < 12) { printf("  example f: t^%d", N); uint64_t y = x; for (int j = 0; j < N; j++) { int c = y % Q; y /= Q; if (c) printf(" + [%d] t^%d", c, j); } printf("\n"); shown++; } }
  }
  printf("q=%d^%d=%d n=%d mode=%d irreducibles=%llu exceptions=%llu (with f(0)=0: %llu)\n", P, R, Q, N, mode, (unsigned long long)nirr, (unsigned long long)bad, (unsigned long long)bad0);
  return 0;
}

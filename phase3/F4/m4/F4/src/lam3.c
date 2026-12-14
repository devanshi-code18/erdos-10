// lam3.c (F4): for each odd n (stdin), r_3(n) = #{even m, s_2(m) = 3, m <= n-3 : n - m prime} and the model mean
// lambda_3(n) = sum over the same m with n - m free of odd prime factors <= Q of 2 C_Q / ln(n - m),
// C_Q = prod_{3 <= q <= Q} q/(q-1)   (A10's model M(Q) with Q = odd primes <= 1000).
// Also r_2/lambda_2-style data at weight <= 2 are 0 by definition for E_2 members, so only weight 3 is reported.
// output: n r3 lambda3 ratio
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 mulm(u64 a, u64 b, u64 n) { return (u64)((u128)a * b % n); }
static u64 powm(u64 a, u64 e, u64 n) { u64 r = 1; a %= n; while (e) { if (e & 1) r = mulm(r, a, n); a = mulm(a, a, n); e >>= 1; } return r; }
static int sprp(u64 n, u64 a) { a %= n; if (!a) return 1; u64 d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
    u64 x = powm(a, d, n); if (x == 1 || x == n - 1) return 1; for (int i = 1; i < s; i++) { x = mulm(x, x, n); if (x == n - 1) return 1; if (x == 1) return 0; } return 0; }
static int isprime_rough(u64 n) { static const u64 B[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022}; for (int i = 0; i < 7; i++) if (!sprp(n, B[i])) return 0; return 1; }
int main(int argc, char** argv) {
    int Q = argc > 1 ? atoi(argv[1]) : 1000;
    static int qs[400]; int nq = 0; double C = 1;
    for (int q = 3; q <= Q; q += 2) { int pr = 1; for (int d = 3; d * d <= q; d += 2) if (q % d == 0) pr = 0; if (pr) { qs[nq++] = q; C *= (double)q / (q - 1); } }
    u64 *v = 0; size_t nv = 0, cap = 0; u64 n;
    while (scanf("%llu", &n) == 1) { if (nv == cap) { cap = cap ? 2 * cap : 1024; v = realloc(v, cap * 8); } v[nv++] = n; }
    double* lam = calloc(nv, 8); u64* r3 = calloc(nv, 8);
    #pragma omp parallel for schedule(dynamic, 8)
    for (size_t i = 0; i < nv; i++) {
        u64 n = v[i]; int L = 63 - __builtin_clzll(n);
        unsigned nr[400], p2[400][64];
        for (int t = 0; t < nq; t++) { nr[t] = n % qs[t]; u64 x = 1; for (int a = 0; a < 64; a++) { p2[t][a] = x; x = x * 2 % qs[t]; } }
        double l = 0; u64 c = 0;
        for (int a = 1; a <= L; a++) for (int b = a + 1; b <= L; b++) for (int d = b + 1; d <= L; d++) {
            u64 m = (1ULL << a) + (1ULL << b) + (1ULL << d);
            if (m > n - 3) continue;
            u64 x = n - m; int rough = 1;
            for (int t = 0; t < nq; t++) { unsigned r = (nr[t] + 3 * qs[t] - p2[t][a] - p2[t][b] - p2[t][d]) % qs[t]; if (r == 0) { rough = (x == (u64)qs[t]); break; } }
            if (!rough) continue;
            l += 2 * C / log((double)x);
            if (isprime_rough(x)) c++;
        }
        lam[i] = l; r3[i] = c;
    }
    for (size_t i = 0; i < nv; i++) printf("%llu %llu %.1f %.4f\n", v[i], r3[i], lam[i], r3[i] / lam[i]);
    return 0;
}

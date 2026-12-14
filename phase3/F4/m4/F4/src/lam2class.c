// lam2class.c (F4): random odd n in a class (D | n, n not divisible by the excluded primes), block [2^L, 2^(L+1)):
// observed r_2(n) = #{even m, s_2(m) <= 2, m <= n-3 : n - m prime} versus the M(Q) mean lambda_2(n) = sum over the same
// m with n - m free of odd primes <= Q of 2 C_Q / ln(n - m), and the model failure probability prod (1 - p).
// usage: lam2class L D "x1,x2" samples seed   -> summary: mean r2, mean lambda2, mean ratio, P(r2 <= t) observed vs model
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 mulm(u64 a, u64 b, u64 n) { return (u64)((u128)a * b % n); }
static u64 powm(u64 a, u64 e, u64 n) { u64 r = 1; a %= n; while (e) { if (e & 1) r = mulm(r, a, n); a = mulm(a, a, n); e >>= 1; } return r; }
static int sprp(u64 n, u64 a) { a %= n; if (!a) return 1; u64 d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
    u64 x = powm(a, d, n); if (x == 1 || x == n - 1) return 1; for (int i = 1; i < s; i++) { x = mulm(x, x, n); if (x == n - 1) return 1; if (x == 1) return 0; } return 0; }
static int isprime(u64 n) { if (n < 2) return 0; static const u64 sp[] = {2,3,5,7,11,13,17,19,23,29,31,37}; for (int i = 0; i < 12; i++) { if (n == sp[i]) return 1; if (n % sp[i] == 0) return 0; }
    static const u64 B[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022}; for (int i = 0; i < 7; i++) if (!sprp(n, B[i])) return 0; return 1; }
static u64 rng(u64* s) { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; return *s; }
int main(int argc, char** argv) {
    int L = atoi(argv[1]); u64 D = strtoull(argv[2], 0, 10); u64 X[32]; int NX = 0;
    if (strlen(argv[3])) { char* t = strtok(argv[3], ","); while (t) { X[NX++] = strtoull(t, 0, 10); t = strtok(0, ","); } }
    long S = atol(argv[4]); u64 seed = argc > 5 ? strtoull(argv[5], 0, 10) : 12345;
    static int qs[200]; int nq = 0; double C = 1;
    for (int q = 3; q <= 1000; q += 2) { int pr = 1; for (int d = 3; d * d <= q; d += 2) if (q % d == 0) pr = 0; if (pr) { qs[nq++] = q; C *= (double)q / (q - 1); } }
    double sr = 0, sl = 0, sratio = 0, spf = 0; long cnt_le[8] = {0}; double mod_le[8] = {0};
    u64 lo = 1ULL << L; u64 umin = (lo / D + 1) / 2, umax = ((2 * lo - 1) / D - 1) / 2; u64 s = seed;
    for (long it = 0; it < S; it++) {
        u64 n;
        for (;;) { n = D * (2 * (umin + rng(&s) % (umax - umin + 1)) + 1); if (n < lo || n >= 2 * lo) continue;
            int ok = 1; for (int k = 0; k < NX; k++) if (n % X[k] == 0) ok = 0; if (ok) break; }
        int nr[200]; for (int t = 0; t < nq; t++) nr[t] = n % qs[t];
        double lam = 0, lpf = 0; int r = 0;
        // Poisson-binomial distribution of the model count, for P(model count <= t), t < 8
        double dist[8] = {1, 0, 0, 0, 0, 0, 0, 0};
        for (int b = 0; b <= L; b++) for (int a = 0; a < (b ? b : 1); a++) {
            u64 m = b ? (1ULL << b) + (a ? (1ULL << a) : 0) : 0;
            if (m + 3 > n) continue;
            u64 x = n - m; int rough = 1;
            for (int t = 0; t < nq; t++) { u64 mm = b ? ((1ULL << b) % qs[t] + (a ? (1ULL << a) % qs[t] : 0)) % qs[t] : 0; if ((u64)nr[t] == mm) { rough = (x == (u64)qs[t]); break; } }
            if (rough) { double p = 2 * C / log((double)x); if (p > 1) p = 1; lam += p; lpf += log1p(-p);
                for (int k = 7; k >= 1; k--) dist[k] = dist[k] * (1 - p) + dist[k - 1] * p; dist[0] *= (1 - p); }
            if (isprime(x)) r++;
        }
        sr += r; sl += lam; sratio += r / lam; spf += exp(lpf);
        double cum = 0; for (int k = 0; k < 8; k++) { cum += dist[k]; mod_le[k] += cum; if (r <= k) cnt_le[k]++; }
    }
    printf("L=%d D=%llu samples=%ld mean_r2=%.3f mean_lambda2=%.3f mean_ratio=%.4f model_Pfail=%.3g\n", L, D, S, sr / S, sl / S, sratio / S, spf / S);
    printf("  P(r2 <= t), t = 0..7: observed / model\n");
    for (int k = 0; k < 8; k++) printf("  t=%d %.3g / %.3g\n", k, (double)cnt_le[k] / S, mod_le[k] / S);
    return 0;
}

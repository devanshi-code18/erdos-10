// post.c  (F4)  for each n in E_2 (stdin, one per line):
//  1. re-verify membership: every even m <= n-3 with s_2(m) <= 2 gives a composite n - m; a nontrivial factor is
//     found for each (trial division, then Pollard-Brent rho), so this part needs no primality test;
//  2. exact b°(n): least weight w >= 3 with a prime n - m, s_2(m) = w (m even); r_3 = number of weight-3 primes;
//     witness = the weight-3 m with the SMALLEST prime n - m;
//  3. s_2(n-1), s_2(n-2) -> b(n+1) = min(1 + b°(n), s_2(n-1)), b(n) = min(b°(n), s_2(n-2)).
// output line: n bodd r3 m3 p3 s2(n-1) s2(n-2) | hard factors "x:f" for candidates x = n-m without a prime factor < 64
// usage: post [--nocert] < list
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;
static u64 mulm(u64 a, u64 b, u64 n) { return (u64)((u128)a * b % n); }
static u64 powm(u64 a, u64 e, u64 n) { u64 r = 1; a %= n; while (e) { if (e & 1) r = mulm(r, a, n); a = mulm(a, a, n); e >>= 1; } return r; }
static int sprp(u64 n, u64 a) {
    a %= n; if (!a) return 1;
    u64 d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
    u64 x = powm(a, d, n);
    if (x == 1 || x == n - 1) return 1;
    for (int i = 1; i < s; i++) { x = mulm(x, x, n); if (x == n - 1) return 1; if (x == 1) return 0; }
    return 0;
}
static int isprime(u64 n) {
    if (n < 2) return 0;
    static const u64 sp[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; i++) { if (n == sp[i]) return 1; if (n % sp[i] == 0) return 0; }
    static const u64 B[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (int i = 0; i < 7; i++) if (!sprp(n, B[i])) return 0;
    return 1;
}
static u64 gcdu(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }
static u64 rho(u64 n) {                       // n odd composite, no tiny factors; returns nontrivial factor
    for (u64 c = 1;; c++) {
        u64 y = 2, x, q = 1, g = 1, ys = 2; u64 r = 1;
        do {
            x = y; for (u64 i = 0; i < r; i++) y = (mulm(y, y, n) + c) % n;
            u64 k = 0;
            do {
                ys = y;
                for (u64 i = 0; i < 128 && i < r - k; i++) { y = (mulm(y, y, n) + c) % n; q = mulm(q, x > y ? x - y : y - x, n); }
                g = gcdu(q, n); k += 128;
            } while (k < r && g == 1);
            r <<= 1;
        } while (g == 1);
        if (g == n) { do { ys = (mulm(ys, ys, n) + c) % n; g = gcdu(x > ys ? x - ys : ys - x, n); } while (g == 1); }
        if (g != n) return g;
    }
}
static u64 factor_of(u64 x) {                  // nontrivial factor of composite x >= 4
    if (!(x & 1)) return 2;
    for (u64 p = 3; p < 4096 && p * p <= x; p += 2) if (x % p == 0) return p;
    return rho(x);
}
int main(int argc, char** argv) {
    int nocert = argc > 1 && !strcmp(argv[1], "--nocert");
    u64 *v = 0; size_t nv = 0, cap = 0; u64 n;
    while (scanf("%llu", &n) == 1) { if (nv == cap) { cap = cap ? 2 * cap : 1024; v = realloc(v, cap * 8); } v[nv++] = n; }
    char** out = calloc(nv, sizeof(char*));
    int bad = 0;
    #pragma omp parallel for schedule(dynamic, 4) reduction(+:bad)
    for (size_t i = 0; i < nv; i++) {
        u64 n = v[i];
        size_t bl = 1 << 16, len = 0; char* buf = malloc(bl);
        int L = 63 - __builtin_clzll(n);
        int member = (n & 1) && n >= 3;
        // weight <= 2: m = 0, 2^b (b>=1), 2^a + 2^b (1 <= a < b)
        char hard[1 << 15]; size_t hl = 0; hard[0] = 0;
        for (int b = 0; b <= L && member; b++) {          // b = 0 encodes m = 0
            for (int a = 0; a < (b ? b : 1) && member; a++) {   // a = 0 encodes the single power 2^b
                u64 m = b ? (1ULL << b) + (a ? (1ULL << a) : 0) : 0;
                if (m > n - 3) continue;
                u64 x = n - m;
                if (isprime(x)) { member = 0; break; }
                if (!nocert) {
                    static const u64 P64[18] = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61};
                    int small = 0; for (int t = 0; t < 18; t++) if (x % P64[t] == 0 && x != P64[t]) { small = 1; break; }
                    if (!small) { u64 f = factor_of(x); if (hl < sizeof(hard) - 64) hl += snprintf(hard + hl, sizeof(hard) - hl, " %llu:%llu", x, f); }
                }
            }
        }
        if (!member) { bad++; snprintf(buf, bl, "%llu NOT_A_MEMBER", n); out[i] = buf; continue; }
        // weight 3 (and higher if needed)
        int bodd = -1; u64 r3 = 0, m3 = 0, p3 = 0;
        for (int w = 3; w <= 8 && bodd < 0; w++) {
            u64 cnt = 0, bestp = 0, bestm = 0;
            // enumerate even m with popcount w, m <= n - 3: bits chosen from positions 1..L
            int pos[8]; for (int k = 0; k < w; k++) pos[k] = k + 1;
            while (1) {
                u64 m = 0; for (int k = 0; k < w; k++) m += 1ULL << pos[k];
                if (pos[w - 1] <= L && m <= n - 3) {
                    u64 x = n - m;
                    if (isprime(x)) { cnt++; if (!bestp || x < bestp) { bestp = x; bestm = m; } }
                }
                int k = 0; while (k < w && pos[k] + 1 == (k + 1 < w ? pos[k + 1] : L + 1)) k++;
                if (k == w) break;
                pos[k]++; for (int j = 0; j < k; j++) pos[j] = j + 1;
            }
            if (cnt) { bodd = w; if (w == 3) r3 = cnt; m3 = bestm; p3 = bestp; }
        }
        int s1 = __builtin_popcountll(n - 1), s2 = __builtin_popcountll(n - 2);
        len = snprintf(buf, bl, "%llu %d %llu %llu %llu %d %d |%s", n, bodd, r3, m3, p3, s1, s2, hard);
        out[i] = buf;
    }
    for (size_t i = 0; i < nv; i++) puts(out[i]);
    fprintf(stderr, "# post: %zu inputs, %d not members\n", nv, bad);
    return bad ? 1 : 0;
}

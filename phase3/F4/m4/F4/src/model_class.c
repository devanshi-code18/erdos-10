// model_class.c (F4): Bernoulli model M(Q) evaluated on ACTUAL random n of a residue class (no virtual residues).
// Class: odd n in [2^L, 2^{L+1}) with D | n and q ∤ n for each q in the exclusion list X.
// Pfail(n) = prod over even m <= n-3, s_2(m) <= 2, with n - m free of primes in Q, of (1 - 2 C_Q / ln(n - m)).
// Q = odd primes <= Y, plus primes q <= QX with ord_q(2) <= DX, plus three Fermat-number factors (as A10 model4).
// Expected count = (#odd n in the class in the block) * mean Pfail;  the class count is computed exactly by CRT density.
// usage: model_class L D "x1,x2,..." S threads [Y DX QX]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <pthread.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 Qs[20000]; static int NQ; static double CQ; static int L; static u64 D; static u64 X[64]; static int NX; static u64 S; static int NT;
static u64 P2[20000][66];
static u64 rng(u64* s) { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; return *s; }
typedef struct { int id; double sum, sum2; u64 cnt; } T;
static void* thr(void* v) {
    T* a = v; u64 s = 0x9E3779B97F4A7C15ULL * (a->id + 7) + L; for (int i = 0; i < 30; i++) rng(&s);
    u64 lo = 1ULL << L, span = lo;                    // n in [lo, 2lo)
    u64 per = 2 * D;                                  // odd multiples of D: n = D * (2u+1)
    u64 umin = (lo / D + 1) / 2, umax = ((2 * lo - 1) / D - 1) / 2;
    (void)span;
    u64* nr = malloc(NQ * 8);
    for (u64 it = a->id; it < S; it += NT) {
        u64 n;
        for (;;) {
            u64 u = umin + rng(&s) % (umax - umin + 1);
            n = D * (2 * u + 1);
            if (n < lo || n >= 2 * lo) continue;
            int ok = 1; for (int k = 0; k < NX; k++) if (n % X[k] == 0) { ok = 0; break; }
            if (ok) break;
        }
        for (int i = 0; i < NQ; i++) nr[i] = n % Qs[i];
        double lf = 0; int dead = 0;
        for (int b = 0; b <= L && !dead; b++) {
            for (int c = 0; c < (b ? b : 1); c++) {          // b = 0: m = 0 ; c = 0: single 2^b ; else 2^c + 2^b
                u64 m = b ? (1ULL << b) + (c ? (1ULL << c) : 0) : 0;
                if (b && !c && b == 0) continue;
                if (m + 3 > n) continue;
                int rough = 1;
                for (int i = 0; i < NQ; i++) {
                    u64 q = Qs[i]; u64 mm = b ? (P2[i][b] + (c ? P2[i][c] : 0)) % q : 0;
                    if (nr[i] == mm) { rough = (n - m == q); break; }
                }
                if (!rough) continue;
                double p = 2 * CQ / log((double)(n - m)); if (p >= 1) { dead = 1; break; }
                lf += log1p(-p);
            }
        }
        double pf = dead ? 0 : exp(lf);
        a->sum += pf; a->sum2 += pf * pf; a->cnt++;
    }
    free(nr); return 0;
}
static u64 ordq(u64 q, u64 lim) { u64 x = 2 % q; for (u64 d = 1; d <= lim; d++) { if (x == 1) return d; x = (u64)((u128)x * 2 % q); } return 0; }
int main(int argc, char** argv) {
    L = atoi(argv[1]); D = strtoull(argv[2], 0, 10);
    NX = 0; if (strlen(argv[3])) { char* t = strtok(argv[3], ","); while (t) { X[NX++] = strtoull(t, 0, 10); t = strtok(0, ","); } }
    S = strtoull(argv[4], 0, 10); NT = atoi(argv[5]);
    int Y = argc > 6 ? atoi(argv[6]) : 1000, DX = argc > 7 ? atoi(argv[7]) : 200; u64 QX = argc > 8 ? strtoull(argv[8], 0, 10) : 1000000;
    u64 lim = QX > (u64)Y ? QX : (u64)Y; char* comp = calloc(lim + 1, 1);
    for (u64 i = 3; i * i <= lim; i += 2) if (!comp[i]) for (u64 j = i * i; j <= lim; j += 2 * i) comp[j] = 1;
    NQ = 0; CQ = 1;
    for (u64 q = 3; q <= lim; q += 2) { if (comp[q]) continue; int take = q <= (u64)Y; if (!take) take = ordq(q, DX) > 0; if (take) Qs[NQ++] = q; }
    u64 big[] = {67280421310721ULL, 59649589127497217ULL, 1238926361552897ULL};
    for (int i = 0; i < 3; i++) Qs[NQ++] = big[i];
    for (int i = 0; i < NQ; i++) { CQ /= (1 - 1.0 / (double)Qs[i]); u64 x = 1; for (int e = 0; e < 66; e++) { P2[i][e] = x; x = (u64)((u128)x * 2 % Qs[i]); } }
    pthread_t th[256]; T ta[256];
    for (int i = 0; i < NT; i++) { ta[i].id = i; ta[i].sum = ta[i].sum2 = 0; ta[i].cnt = 0; pthread_create(&th[i], 0, thr, &ta[i]); }
    double sm = 0, sm2 = 0; u64 cnt = 0;
    for (int i = 0; i < NT; i++) { pthread_join(th[i], 0); sm += ta[i].sum; sm2 += ta[i].sum2; cnt += ta[i].cnt; }
    double mean = sm / cnt, se = sqrt((sm2 / cnt - mean * mean) / cnt);
    // class count: odd n in block with D | n, X ∤ n : 2^L / (2D) * prod (1 - 1/x)  (x prime, x ∤ D)
    double ncls = ldexp(1.0, L) / (2.0 * D); for (int k = 0; k < NX; k++) ncls *= (1 - 1.0 / (double)X[k]);
    printf("L=%d D=%llu X=%d |Q|=%d C=%.4f samples=%llu mean_Pfail=%.4g (se %.2g) class_size=%.4g expected=%.4g (se %.2g)\n",
           L, D, NX, NQ, CQ, cnt, mean, se, ncls, mean * ncls, se * ncls);
    return 0;
}

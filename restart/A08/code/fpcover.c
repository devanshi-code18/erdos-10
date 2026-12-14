// Covering radius of degree-n monic irreducibles in F_p[t] (p prime) under Hamming distance
// on the n lower coefficients: d(f) = min #{i : f_i != P_i}, P monic irreducible deg n.
// Usage: fpcover p n [threads]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>

static int P, N, T;
static uint64_t QN;           // p^n
static uint64_t PW[64];       // p^i
static uint8_t *RED;          // 1 if reducible
static uint8_t *D;            // distance
// irreducibles of degree d <= n/2 as coefficient arrays (monic, lower d coeffs)
static int ndeg;
static uint8_t **IRRD; static uint64_t NIRRD[40];

static int is_irred_small(const uint8_t *c, int d) { // brute force via trial division by all monic polys of deg <= d/2
  // not used for large d
  return 0;
}
// enumerate monic irreducibles of degree d by sieve on p^d array
static void gen_irr(int d) {
  uint64_t M = PW[d];
  uint8_t *red = calloc(M, 1);
  for (int a = 1; a <= d / 2; a++) {
    for (uint64_t gi = 0; gi < NIRRD[a]; gi++) {
      const uint8_t *g = IRRD[a] + gi * a;
      uint64_t Mh = PW[d - a];
      uint8_t h[64], pr[64];
      for (uint64_t hi = 0; hi < Mh; hi++) {
        uint64_t x = hi; for (int i = 0; i < d - a; i++) { h[i] = x % P; x /= P; } h[d - a] = 1;
        uint8_t gg[64]; memcpy(gg, g, a); gg[a] = 1;
        memset(pr, 0, d + 1);
        for (int i = 0; i <= a; i++) if (gg[i]) for (int j = 0; j <= d - a; j++) pr[i + j] = (pr[i + j] + gg[i] * h[j]) % P;
        uint64_t idx = 0; for (int i = d - 1; i >= 0; i--) idx = idx * P + pr[i];
        red[idx] = 1;
      }
    }
  }
  uint64_t cnt = 0; for (uint64_t i = 0; i < M; i++) if (!red[i]) cnt++;
  NIRRD[d] = cnt; IRRD[d] = malloc(cnt * d + 1);
  uint64_t k = 0;
  for (uint64_t i = 0; i < M; i++) if (!red[i]) { uint64_t x = i; for (int j = 0; j < d; j++) { IRRD[d][k * d + j] = x % P; x /= P; } k++; }
  free(red);
}
typedef struct { int a; uint64_t lo, hi; } Job;
static int curA;
static void *mark_worker(void *arg) {
  long id = (long)arg; int a = curA, d = N;
  uint64_t tot = NIRRD[a] * PW[d - a];
  uint64_t lo = tot * id / T, hi = tot * (id + 1) / T;
  uint8_t h[64], pr[64], gg[64];
  for (uint64_t w = lo; w < hi; w++) {
    uint64_t gi = w / PW[d - a], hi_ = w % PW[d - a];
    const uint8_t *g = IRRD[a] + gi * a; memcpy(gg, g, a); gg[a] = 1;
    uint64_t x = hi_; for (int i = 0; i < d - a; i++) { h[i] = x % P; x /= P; } h[d - a] = 1;
    memset(pr, 0, d + 1);
    for (int i = 0; i <= a; i++) if (gg[i]) for (int j = 0; j <= d - a; j++) pr[i + j] = (pr[i + j] + gg[i] * h[j]) % P;
    uint64_t idx = 0; for (int i = d - 1; i >= 0; i--) idx = idx * P + pr[i];
    RED[idx] = 1;
  }
  return 0;
}
static int curd; static uint64_t cntp[256];
static void *bfs_worker(void *arg) {
  long id = (long)arg; uint64_t lo = QN * id / T, hi = QN * (id + 1) / T, c = 0;
  for (uint64_t x = lo; x < hi; x++) {
    if (D[x] != curd) continue;
    uint64_t y = x;
    for (int j = 0; j < N; j++) {
      int dig = (x / PW[j]) % P;
      uint64_t base = x - dig * PW[j];
      for (int v = 0; v < P; v++) if (v != dig) {
        uint64_t z = base + v * PW[j];
        if (D[z] == 255 && __sync_bool_compare_and_swap(&D[z], 255, (uint8_t)(curd + 1))) c++;
      }
    }
    (void)y;
  }
  cntp[id] = c; return 0;
}
static void run(void *(*fn)(void *)) {
  pthread_t th[256];
  for (long i = 0; i < T; i++) pthread_create(&th[i], 0, fn, (void *)i);
  for (long i = 0; i < T; i++) pthread_join(th[i], 0);
}
int main(int argc, char **argv) {
  P = atoi(argv[1]); N = atoi(argv[2]); T = argc > 3 ? atoi(argv[3]) : 64;
  PW[0] = 1; for (int i = 1; i < 64; i++) PW[i] = PW[i - 1] * P;
  QN = PW[N];
  IRRD = calloc(40, sizeof(uint8_t *));
  for (int d = 1; d <= N / 2; d++) gen_irr(d);
  RED = calloc(QN, 1); D = malloc(QN);
  for (int a = 1; a <= N / 2; a++) { curA = a; run(mark_worker); }
  uint64_t nirr = 0;
  for (uint64_t x = 0; x < QN; x++) { if (!RED[x]) { D[x] = 0; nirr++; } else D[x] = 255; }
  printf("p=%d n=%d irreducibles=%llu\n", P, N, (unsigned long long)nirr);
  printf("d=0 count=%llu\n", (unsigned long long)nirr);
  int d = 0;
  for (;;) {
    curd = d; run(bfs_worker);
    uint64_t c = 0; for (int i = 0; i < T; i++) c += cntp[i];
    if (!c) break;
    d++; printf("d=%d count=%llu\n", d, (unsigned long long)c); fflush(stdout);
  }
  printf("maxd=%d\n", d);
  int shown = 0;
  for (uint64_t x = 0; x < QN && shown < 20; x++) if (D[x] == d) {
    printf("far f: t^%d", N); uint64_t y = x;
    for (int j = 0; j < N; j++) { int c = y % P; y /= P; if (c) printf(" + %d t^%d", c, j); }
    printf("\n"); shown++;
  }
  // distance of t^n
  printf("d(t^n)=%d\n", D[0]);
  return 0;
}

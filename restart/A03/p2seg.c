// Segmented: bitmap B[m] = 1 iff Omega(m) <= 2, for m < X = 2^LX (bit array, X/8 bytes).
// Then: g2(n) <= 2 check for all 4 <= n < X (s_2(s) <= 2), and g1 for odd n (one power): record n with g1 >= 3 count,
// and n with no P_2 at budget 2 (expected none). Usage: ./p2seg LX threads
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <math.h>
static uint64_t X; static int NT; static uint8_t *B; static uint32_t *pr; static int npr;
static volatile uint64_t nextseg = 0; static const uint64_t SEG = 1ULL << 22;
static void *sieve_worker(void *arg) {
  uint64_t *rem = malloc(sizeof(uint64_t) * SEG); uint8_t *om = malloc(SEG);
  for (;;) {
    uint64_t sidx = __sync_fetch_and_add(&nextseg, 1); uint64_t lo = sidx * SEG; if (lo >= X) break;
    uint64_t hi = lo + SEG; if (hi > X) hi = X; uint64_t len = hi - lo;
    for (uint64_t i = 0; i < len; i++) { rem[i] = lo + i; om[i] = 0; }
    for (int k = 0; k < npr; k++) {
      uint64_t p = pr[k];
      uint64_t start = (lo + p - 1) / p * p;
      for (uint64_t m = start; m < hi; m += p) {
        uint64_t i = m - lo; if (rem[i] == 0) continue;
        while (rem[i] % p == 0) { rem[i] /= p; if (om[i] < 9) om[i]++; }
      }
    }
    for (uint64_t i = 0; i < len; i++) {
      uint64_t m = lo + i; int o = om[i] + (rem[i] > 1 ? 1 : 0);
      if (m >= 2 && o <= 2) __sync_fetch_and_or(&B[m >> 3], (uint8_t)(1u << (m & 7)));
    }
  }
  free(rem); free(om); return 0;
}
static inline int isP2(uint64_t m) { return (B[m >> 3] >> (m & 7)) & 1; }
static volatile uint64_t nextblk = 0; static uint64_t cnt_g2fail = 0, first_g2fail = 0, cnt_g1ge3 = 0, last_g1ge3 = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER; static FILE *FL;
static void *check_worker(void *arg) {
  uint64_t lf = 0, lff = 0, l3 = 0, ll3 = 0; const uint64_t BL = 1 << 20;
  for (;;) {
    uint64_t b = __sync_fetch_and_add(&nextblk, 1); uint64_t lo = b * BL; if (lo >= X) break;
    uint64_t hi = lo + BL; if (hi > X) hi = X; if (lo < 4) lo = 4;
    for (uint64_t n = lo; n < hi; n++) {
      int ok1 = 0;
      for (uint64_t a = 1; a <= n - 2; a <<= 1) if (isP2(n - a)) { ok1 = 1; break; }
      if ((n & 1) && !ok1) { l3++; if (n > ll3) ll3 = n; }
      if (ok1 || isP2(n)) continue;
      int ok2 = 0;
      for (uint64_t a = 1; a <= n - 2 && !ok2; a <<= 1)
        for (uint64_t c = a << 1; a + c <= n - 2; c <<= 1) if (isP2(n - a - c)) { ok2 = 1; break; }
      if (!ok2) {
        lf++; if (!lff || n < lff) lff = n;
        int ok3 = 0;
        for (uint64_t a = 1; a <= n - 2 && !ok3; a <<= 1)
          for (uint64_t c = a << 1; a + c <= n - 2 && !ok3; c <<= 1)
            for (uint64_t d = c << 1; a + c + d <= n - 2; d <<= 1) if (isP2(n - a - c - d)) { ok3 = 1; break; }
        pthread_mutex_lock(&mu); fprintf(FL, "%llu %d\n", (unsigned long long)n, ok3); pthread_mutex_unlock(&mu);
      }
    }
  }
  pthread_mutex_lock(&mu); cnt_g2fail += lf; if (lff && (!first_g2fail || lff < first_g2fail)) first_g2fail = lff;
  cnt_g1ge3 += l3; if (ll3 > last_g1ge3) last_g1ge3 = ll3; pthread_mutex_unlock(&mu); return 0;
}
int main(int argc, char **argv) {
  int LX = atoi(argv[1]); NT = atoi(argv[2]); X = 1ULL << LX;
  B = calloc(X / 8 + 1, 1); char fn[64]; sprintf(fn, "g2fail_%d.txt", LX); FL = fopen(fn, "w");
  uint64_t P = (uint64_t)sqrt((double)X) + 2; uint8_t *c = calloc(P + 1, 1); pr = malloc(sizeof(uint32_t) * P); npr = 0;
  for (uint64_t i = 2; i <= P; i++) if (!c[i]) { pr[npr++] = i; for (uint64_t j = i * i; j <= P; j += i) c[j] = 1; }
  pthread_t th[256];
  for (int t = 0; t < NT; t++) pthread_create(&th[t], 0, sieve_worker, 0); for (int t = 0; t < NT; t++) pthread_join(th[t], 0);
  fprintf(stderr, "bitmap done\n");
  for (int t = 0; t < NT; t++) pthread_create(&th[t], 0, check_worker, 0); for (int t = 0; t < NT; t++) pthread_join(th[t], 0);
  printf("X=2^%d: n in [4,X) with no P_2 at budget <=2: %llu (first %llu); odd n with no P_2 remainder at one power: %llu (largest %llu)\n",
         LX, (unsigned long long)cnt_g2fail, (unsigned long long)first_g2fail, (unsigned long long)cnt_g1ge3, (unsigned long long)last_g1ge3);
  fclose(FL); return 0;
}

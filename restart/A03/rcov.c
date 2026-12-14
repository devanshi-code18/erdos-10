// Greedy randomized R-fold covering of Z/M by one class per (modulus, copy). Input file: count, then "d c" lines.
// Usage: ./rcov M R modsfile seeds threads
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
static int M, R, NMOD, SEEDS, NT; static int md[4096];
static volatile int found = 0, nextseed = 0; static int bestdef = 1 << 30; static int bestcls[4096];
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static uint64_t rng(uint64_t *s) { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; return *s; }
static void *work(void *arg) {
  uint8_t *cov = malloc(M); int *gain = malloc(sizeof(int) * M); int cls[4096]; int ord[4096];
  for (;;) {
    int seed = __sync_fetch_and_add(&nextseed, 1); if (seed >= SEEDS || found) break;
    uint64_t s = 0x9E3779B97F4A7C15ULL * (seed + 1);
    memset(cov, 0, M);
    for (int i = 0; i < NMOD; i++) ord[i] = i;
    // sort by modulus with random perturbation
    double key[4096]; for (int i = 0; i < NMOD; i++) key[i] = md[i] * (1.0 + 0.35 * (rng(&s) % 1000) / 1000.0);
    for (int i = 1; i < NMOD; i++) { int j = i; while (j > 0 && key[ord[j - 1]] > key[ord[j]]) { int t = ord[j]; ord[j] = ord[j - 1]; ord[j - 1] = t; j--; } }
    for (int ii = 0; ii < NMOD; ii++) {
      int i = ord[ii], d = md[i];
      memset(gain, 0, sizeof(int) * d);
      for (int a = 0; a < M; a++) if (cov[a] < R) gain[a % d] += (R - cov[a]) * (R - cov[a]);
      int mx = -1, cntmx = 0, best = 0;
      for (int r = 0; r < d; r++) { if (gain[r] > mx) { mx = gain[r]; cntmx = 1; best = r; } else if (gain[r] == mx) { cntmx++; if (rng(&s) % cntmx == 0) best = r; } }
      cls[i] = best;
      for (int a = best; a < M; a += d) cov[a]++;
    }
    // repair: coordinate descent on classes
    for (int pass = 0; pass < 6; pass++) {
      int improved = 0;
      for (int ii = 0; ii < NMOD; ii++) {
        int i = ord[NMOD - 1 - ii], d = md[i];
        for (int a = cls[i]; a < M; a += d) cov[a]--;
        memset(gain, 0, sizeof(int) * d);
        for (int a = 0; a < M; a++) if (cov[a] < R) gain[a % d] += (R - cov[a]) * (R - cov[a]);
        int mx = gain[cls[i]], best = cls[i], cntmx = 1;
        for (int r = 0; r < d; r++) { if (gain[r] > mx) { mx = gain[r]; best = r; cntmx = 1; improved = 1; } else if (gain[r] == mx && r != cls[i]) { cntmx++; if (rng(&s) % cntmx == 0) best = r; } }
        cls[i] = best;
        for (int a = best; a < M; a += d) cov[a]++;
      }
      int def0 = 0; for (int a = 0; a < M; a++) if (cov[a] < R) def0 += R - cov[a];
      if (def0 == 0 || !improved) break;
    }
    int def = 0; for (int a = 0; a < M; a++) if (cov[a] < R) def += R - cov[a];
    pthread_mutex_lock(&mu);
    if (def < bestdef) { bestdef = def; memcpy(bestcls, cls, sizeof(int) * NMOD); fprintf(stderr, "seed %d deficit %d\n", seed, def); }
    if (def == 0) found = 1;
    pthread_mutex_unlock(&mu);
  }
  return 0;
}
int main(int argc, char **argv) {
  M = atoi(argv[1]); R = atoi(argv[2]); FILE *f = fopen(argv[3], "r"); SEEDS = atoi(argv[4]); NT = atoi(argv[5]);
  int n; if (fscanf(f, "%d", &n) != 1) return 1; NMOD = 0;
  for (int i = 0; i < n; i++) { int d, c; if (fscanf(f, "%d %d", &d, &c) != 2) return 1; for (int j = 0; j < c; j++) md[NMOD++] = d; }
  pthread_t th[256]; for (int t = 0; t < NT; t++) pthread_create(&th[t], 0, work, 0); for (int t = 0; t < NT; t++) pthread_join(th[t], 0);
  printf("M %d R %d best deficit %d\n", M, R, bestdef);
  if (bestdef == 0) for (int i = 0; i < NMOD; i++) printf("%d %d\n", md[i], bestcls[i]);
  return 0;
}

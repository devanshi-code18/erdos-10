// fodd.c (odd n only): exact distribution of f(n) = min_{p<=n prime} s_2(n-p), n in [2, 2^B).
// Output: per dyadic block [2^L, 2^{L+1}) and parity, counts of f = 0..6; lists n with f >= LISTMIN.
// Build: python3 -m ziglang cc -O3 -march=native -pthread fdist.c -o fdist
// Run:   ./fdist B threads LISTMIN
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>

static uint64_t *bits;   // bit i <-> odd 2i+1 is prime
static uint64_t NMAX;    // 2^B
static int NT, LISTMIN;
static uint32_t *bp; static int nbp;

static inline int isp(uint64_t t){
  if (t < 2) return 0;
  if (t == 2) return 1;
  if (!(t & 1)) return 0;
  uint64_t i = t >> 1;
  return (bits[i >> 6] >> (i & 63)) & 1;
}

typedef struct { int id; } targ;

static void *sieve_thr(void *a){
  int id = ((targ*)a)->id;
  uint64_t nw = (NMAX/2 + 63)/64;
  uint64_t w0 = nw*id/NT, w1 = nw*(id+1)/NT;
  for (uint64_t w = w0; w < w1; w++) bits[w] = ~0ULL;
  uint64_t lo = 2*(w0*64) + 1, hi = 2*(w1*64) + 1; // odd numbers in [lo, hi)
  for (int j = 0; j < nbp; j++){
    uint64_t p = bp[j];
    if (p*p >= hi) break;
    uint64_t s = p*p;
    if (s < lo){ s = ((lo + p - 1)/p)*p; if (!(s & 1)) s += p; }
    for (; s < hi; s += 2*p){ uint64_t i = s >> 1; bits[i>>6] &= ~(1ULL << (i&63)); }
  }
  if (id == 0) bits[0] &= ~1ULL; // 1 is not prime
  return 0;
}

static int s2(uint64_t x){ return __builtin_popcountll(x); }

// search m with exactly k bits among positions [lo_bit .. maxbit], plus forced bits 'base'
static int rec(uint64_t n, uint64_t base, int k, int from, int maxbit){
  if (k == 0){ uint64_t m = base; if (m + 2 <= n && isp(n - m)) return 1; return 0; }
  for (int b = from; b <= maxbit; b++){
    uint64_t m = base | (1ULL << b);
    if (m + 2 > n) break;
    if (rec(n, m, k-1, b+1, maxbit)) return 1;
  }
  return 0;
}

static int f_of(uint64_t n){
  if (isp(n)) return 0;
  int maxbit = 63 - __builtin_clzll(n);
  for (int k = 1; k <= 7; k++){
    if (n >= 2 && s2(n-2) == k) return k;          // p = 2
    if (n & 1){ if (rec(n, 0, k, 1, maxbit)) return k; }
    else      { if (rec(n, 1, k-1, 1, maxbit)) return k; }
  }
  return 99;
}

#define MAXL 64
static uint64_t hist[512][MAXL][2][8];
static uint64_t *lst[512]; static int nl[512], cap[512];

static void *work_thr(void *a){
  int id = ((targ*)a)->id;
  // interleave blocks of 2^16 for balance
  uint64_t BS = 1ULL<<16;
  for (uint64_t blk = id; blk*BS < NMAX; blk += NT){
    uint64_t s = blk*BS, e = s + BS; if (s < 2) s = 2; if (e > NMAX) e = NMAX;
    for (uint64_t n = s | 1; n < e; n += 2){
      int f = f_of(n); int L = 63 - __builtin_clzll(n);
      hist[id][L][n&1][f > 7 ? 7 : f]++;
      if (f - (int)(1 - (n&1)) >= LISTMIN){
        if (nl[id] == cap[id]){ cap[id] = cap[id] ? 2*cap[id] : 1024; lst[id] = realloc(lst[id], cap[id]*sizeof(uint64_t)); }
        lst[id][nl[id]++] = n*8 + (uint64_t)(f > 7 ? 7 : f);
      }
    }
  }
  return 0;
}

static int cmpu(const void *a, const void *b){ uint64_t x=*(uint64_t*)a, y=*(uint64_t*)b; return x<y?-1:x>y; }

int main(int argc, char **argv){
  int B = atoi(argv[1]); NT = atoi(argv[2]); LISTMIN = atoi(argv[3]);
  NMAX = 1ULL << B;
  uint32_t lim = 1; while ((uint64_t)lim*lim < NMAX) lim++;
  char *c = calloc(lim+1, 1); bp = malloc(sizeof(uint32_t)*lim); nbp = 0;
  for (uint32_t i = 3; i <= lim; i += 2) if (!c[i]){ bp[nbp++] = i; for (uint64_t j = (uint64_t)i*i; j <= lim; j += 2*i) c[j] = 1; }
  uint64_t nw = (NMAX/2 + 63)/64; bits = malloc(nw*8);
  pthread_t th[512]; targ ta[512];
  for (int i = 0; i < NT; i++){ ta[i].id = i; pthread_create(&th[i], 0, sieve_thr, &ta[i]); }
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  for (int i = 0; i < NT; i++){ pthread_create(&th[i], 0, work_thr, &ta[i]); }
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  printf("# L parity count_f0 f1 f2 f3 f4 f5 f6 f7+\n");
  for (int L = 1; L < B; L++) for (int par = 0; par < 2; par++){
    printf("%d %s", L, par ? "odd" : "even");
    for (int f = 0; f < 8; f++){ uint64_t s = 0; for (int i = 0; i < NT; i++) s += hist[i][L][par][f]; printf(" %llu", (unsigned long long)s); }
    printf("\n");
  }
  uint64_t tot = 0; for (int i = 0; i < NT; i++) tot += nl[i];
  uint64_t *all = malloc((tot+1)*8); uint64_t q = 0;
  for (int i = 0; i < NT; i++){ memcpy(all+q, lst[i], nl[i]*8); q += nl[i]; }
  qsort(all, tot, 8, cmpu);
  for (uint64_t i = 0; i < tot; i++) printf("LIST %llu %llu\n", (unsigned long long)(all[i]>>3), (unsigned long long)(all[i]&7));
  return 0;
}

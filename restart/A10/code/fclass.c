// fclass.c: exact budget-2 failures (f(n) >= 3) among odd n ≡ 0 mod M in [2^L, 2^{L+1}),
// using deterministic Miller-Rabin (valid for all n < 3.3e24). For each failure also computes f(n) exactly.
// Build: python3 -m ziglang cc -O3 -march=native -pthread fclass.c -o fclass
// Run: ./fclass L M threads
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <pthread.h>
typedef unsigned __int128 u128;
static int L, NT; static uint64_t M;
static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m){ return (uint64_t)((u128)a*b % m); }
static inline uint64_t powmod(uint64_t a, uint64_t e, uint64_t m){ uint64_t r=1; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1; } return r; }
static const uint32_t SP[] = {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};
static int isprime(uint64_t n){
  if (n < 2) return 0; if (n < 4) return 1; if (!(n&1)) return 0;
  for (int i=0;i<24;i++){ if (n == SP[i]) return 1; if (n % SP[i] == 0) return 0; }
  if (n < 10000) return 1;
  uint64_t d=n-1; int s=0; while(!(d&1)){ d>>=1; s++; }
  static const uint64_t B[] = {2,3,5,7,11,13,17,19,23,29,31,37};
  for (int i=0;i<12;i++){ uint64_t x=powmod(B[i],d,n); if (x==1||x==n-1) continue; int ok=0;
    for (int r=1;r<s;r++){ x=mulmod(x,x,n); if (x==n-1){ ok=1; break; } } if(!ok) return 0; }
  return 1;
}
static int rep(uint64_t n, int k){ // is there even m, s_2(m) <= k (k<=3), with n-m prime? (+ p=2)
  if (__builtin_popcountll(n-2) <= k) return 1;
  if (isprime(n)) return 1;
  int mb = 63-__builtin_clzll(n);
  if (k>=1) for (int a=1;a<=mb;a++){ uint64_t m=1ULL<<a; if (m+3>n) break; if (isprime(n-m)) return 1; }
  if (k>=2) for (int a=1;a<=mb;a++) for (int b=a+1;b<=mb;b++){ uint64_t m=(1ULL<<a)|(1ULL<<b); if (m+3>n) break; if (isprime(n-m)) return 1; }
  if (k>=3) for (int a=1;a<=mb;a++) for (int b=a+1;b<=mb;b++) for (int c=b+1;c<=mb;c++){ uint64_t m=(1ULL<<a)|(1ULL<<b)|(1ULL<<c); if (m+3>n) break; if (isprime(n-m)) return 1; }
  return 0;
}
typedef struct { int id; uint64_t cnt; uint64_t list[4096]; int f[4096]; int nl; } T;
static void *thr(void *v){
  T *a=v; uint64_t lo=1ULL<<L, hi=lo<<1;
  uint64_t first = ((lo + M - 1)/M)*M; if (!(first&1)) first += M; // odd multiples: step 2M
  for (uint64_t n = first + (uint64_t)a->id*2*M; n < hi; n += (uint64_t)NT*2*M){
    if (rep(n,2)) continue;
    int f = rep(n,3) ? 3 : 4;
    if (a->nl < 4096){ a->list[a->nl]=n; a->f[a->nl]=f; a->nl++; }
    a->cnt++;
  }
  return 0;
}
static int cmp(const void*x,const void*y){ uint64_t a=*(uint64_t*)x,b=*(uint64_t*)y; return a<b?-1:a>b; }
int main(int c,char**v){
  L=atoi(v[1]); M=strtoull(v[2],0,10); NT=atoi(v[3]);
  pthread_t th[512]; T*ta=calloc(NT,sizeof(T));
  for(int i=0;i<NT;i++){ta[i].id=i; pthread_create(&th[i],0,thr,&ta[i]);}
  for(int i=0;i<NT;i++) pthread_join(th[i],0);
  uint64_t tot=0; int f4=0; uint64_t all[65536]; int na=0;
  for(int i=0;i<NT;i++){ tot+=ta[i].cnt; for(int j=0;j<ta[i].nl;j++){ if(ta[i].f[j]==4) f4++; if(na<65536) all[na++]=ta[i].list[j]; } }
  qsort(all,na,8,cmp);
  printf("L=%d M=%llu budget2_failures=%llu with_f>=4=%d\n",L,(unsigned long long)M,(unsigned long long)tot,f4);
  for(int i=0;i<na;i++) printf("EXC %llu mod65535=%llu\n",(unsigned long long)all[i],(unsigned long long)(all[i]%65535));
  return 0;
}

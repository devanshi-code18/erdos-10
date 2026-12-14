// localmin.c: exact minimum over ALL residue classes n mod prod(S) of the complete-residue local density
//   sigma_k(n) = Pr_{a_1..a_k uniform mod Lambda}[ for all q in S: q ∤ n - (2^{a_1}+...+2^{a_k}) ] * prod (1-1/q)^{-1}
// Lambda = lcm ord_q(2). k = 2 or 3. Exhaustive: histogram over residue vectors, then the
// per-coordinate transform g -> (fiber total) - g gives the survival count for every class at once.
// Build: python3 -m ziglang cc -O3 -march=native -pthread localmin.c -o localmin -lm
// Run: ./localmin k q1 q2 ... (odd primes)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
static int K, NS; static uint64_t Q[16], ORD[16], STR[16], N, LAM; static uint64_t *H; static uint64_t P2[16][4096];
static uint64_t gcd(uint64_t a, uint64_t b){ while(b){ uint64_t t=a%b; a=b; b=t; } return a; }
static int NT=170;
typedef struct { int id; } T;
static void *thr(void *v){
  int id=((T*)v)->id;
  // partition over a (first exponent); atomic adds into shared histogram
  for (uint64_t a=id; a<LAM; a+=NT){
    if (K==2){ for (uint64_t b=0;b<LAM;b++){ uint64_t idx=0; for(int i=0;i<NS;i++){ uint64_t x=P2[i][a%ORD[i]]+P2[i][b%ORD[i]]; x%=Q[i]; idx+=x*STR[i]; } __atomic_fetch_add(&H[idx],1,__ATOMIC_RELAXED);} }
    else for (uint64_t b=0;b<LAM;b++) for (uint64_t c=0;c<LAM;c++){ uint64_t idx=0; for(int i=0;i<NS;i++){ uint64_t x=P2[i][a%ORD[i]]+P2[i][b%ORD[i]]+P2[i][c%ORD[i]]; x%=Q[i]; idx+=x*STR[i]; } __atomic_fetch_add(&H[idx],1,__ATOMIC_RELAXED);} 
  }
  return 0;
}
int main(int c, char **v){
  K=atoi(v[1]); NS=c-2; N=1; LAM=1;
  for (int i=0;i<NS;i++){ Q[i]=strtoull(v[i+2],0,10); uint64_t d=1,x=2%Q[i]; while(x!=1){ x=x*2%Q[i]; d++; } ORD[i]=d; LAM=LAM/gcd(LAM,d)*d; STR[i]=N; N*=Q[i];
    uint64_t y=1; for(uint64_t a=0;a<d;a++){ P2[i][a]=y; y=y*2%Q[i]; } }
  fprintf(stderr,"N=%llu Lambda=%llu\n",(unsigned long long)N,(unsigned long long)LAM);
  H=calloc(N,8);
  pthread_t th[512]; T ta[512]; for(int i=0;i<NT;i++){ta[i].id=i; pthread_create(&th[i],0,thr,&ta[i]);} for(int i=0;i<NT;i++) pthread_join(th[i],0);
  // transform: for each coordinate i, within each fiber along i: g(x) <- total - g(x)
  for (int i=0;i<NS;i++){
    uint64_t q=Q[i], s=STR[i];
    for (uint64_t base=0; base<N; base++){
      if ((base/s)%q) continue; // base has coordinate i == 0
      uint64_t tot=0; for(uint64_t x=0;x<q;x++) tot+=H[base+x*s];
      for(uint64_t x=0;x<q;x++) H[base+x*s]=tot-H[base+x*s];
    }
  }
  double norm=1; for(int i=0;i<NS;i++) norm/= (1-1.0/Q[i]);
  double tot=pow((double)LAM,K);
  uint64_t mn=~0ULL, arg=0; double s1=0; uint64_t cnt_lo[6]={0}; double th_[6]={0.1,0.2,0.3,0.5,0.7,1.0};
  for (uint64_t r=0;r<N;r++){ if (getenv("NZ0") && (r % Q[0]) == 0) continue; if(H[r]<mn){mn=H[r];arg=r;} double sg=H[r]/tot*norm; s1+=sg; for(int j=0;j<6;j++) if(sg<th_[j]) cnt_lo[j]++; }
  printf("k=%d S={",K); for(int i=0;i<NS;i++) printf("%llu%s",(unsigned long long)Q[i],i<NS-1?",":"}"); printf(" Lambda=%llu classes=%llu\n",(unsigned long long)LAM,(unsigned long long)N);
  printf("mean sigma=%.6f  min sigma=%.6f  at residues:",s1/N, mn/tot*norm); for(int i=0;i<NS;i++) printf(" %llu mod %llu",(unsigned long long)((arg/STR[i])%Q[i]),(unsigned long long)Q[i]); printf("\n");
  printf("fraction of classes with sigma < 0.1,0.2,0.3,0.5,0.7,1.0:"); for(int j=0;j<6;j++) printf(" %.3g",(double)cnt_lo[j]/N); printf("\n");
  return 0;
}

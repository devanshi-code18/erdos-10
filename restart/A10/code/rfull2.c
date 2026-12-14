// rfull.c (S=0: every odd n in the block): representation counts r_k(n) = #{even m, s_2(m) <= k, m <= n-3 : n-m prime} (+1 if p=2 works)
// versus model means lambda_k(n) = sum_m p_model(n-m), p_model as in model.c (y-rough, 2 C_y/ln t).
// Samples odd n in [2^L, 2^{L+1}) uniformly, or n ≡ 0 mod M (stratum), S samples.
// Output: for k=2,3: histogram of r_k (capped), mean of Poisson pmf predictions, min r_3 with its n,
// and binned (lambda, r) means.
// Build: python3 -m ziglang cc -O3 -march=native -pthread rcount.c -o rcount -lm
// Run: ./rcount L M S y threads seed     (M=1: uniform odd n)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <pthread.h>
static uint64_t *prime, *rough; static int L, NT; static uint64_t M, S, SEED; static double CY; static uint32_t Y;
static inline int getb(uint64_t *b, uint64_t t){ uint64_t i=t>>1; return (b[i>>6]>>(i&63))&1; }
static inline int isp(uint64_t t){ if (t<2) return 0; if (t==2) return 1; if(!(t&1)) return 0; return getb(prime,t); }
static inline double pm(uint64_t t){ if (t<3) return 0; if (t < (1u<<22)) return isp(t)?1.0:0.0; if(!getb(rough,t)) return 0; double p=2*CY/log((double)t); return p>1?1:p; }
#define RC 400
typedef struct { int id; double h2[RC], h3[RC], pp2[RC], pp3[RC]; uint64_t minr3, minn; double minlam3; uint64_t minz3; double minratio, minratio_l, minzratio; uint64_t minratio_n; double lb2[64], rb2[64], cb2[64]; } T;
static uint64_t rng(uint64_t *s){ *s ^= *s<<13; *s ^= *s>>7; *s ^= *s<<17; return *s; }
static void *thr(void *v){
  T *a=v; uint64_t s = SEED*1000003ULL + a->id*7919ULL + 1; for(int i=0;i<10;i++) rng(&s);
  a->minr3 = ~0ULL; a->minz3 = ~0ULL; a->minratio=1e9; a->minzratio=1e9;
  uint64_t lo=1ULL<<L;
  uint64_t cnt = (S==0) ? (lo>>1) : S;
  for (uint64_t it=a->id; it<cnt; it+=NT){
    uint64_t n;
    if (S==0) n = lo + 2*it + 1;
    else do { n = lo + (rng(&s) & (lo-1)); n -= n % M; } while (n < lo || !(n&1)); // n ≡ 0 mod M, odd
    int maxbit=63-__builtin_clzll(n);
    uint64_t r2=0, r3=0, z2=0, z3=0; double l2=0, l3=0, u;
    int two2 = __builtin_popcountll(n-2) <= 2, two3 = __builtin_popcountll(n-2) <= 3;
    r2 += two2; r3 += two3; l2 += two2; l3 += two3; z2 += two2; z3 += two3;
    { int x=isp(n); double p=pm(n); r2+=x; r3+=x; l2+=p; l3+=p; u=(rng(&s)>>11)*0x1.0p-53; z2+=u<p; z3+=u<p; }
    for (int i=1;i<=maxbit;i++){ uint64_t m1=1ULL<<i; if (m1+3>n) break;
      { int x=isp(n-m1); double p=pm(n-m1); r2+=x; r3+=x; l2+=p; l3+=p; u=(rng(&s)>>11)*0x1.0p-53; z2+=u<p; z3+=u<p; }
      for (int j=i+1;j<=maxbit;j++){ uint64_t m2=m1|(1ULL<<j); if (m2+3>n) break;
        { int x=isp(n-m2); double p=pm(n-m2); r2+=x; r3+=x; l2+=p; l3+=p; u=(rng(&s)>>11)*0x1.0p-53; z2+=u<p; z3+=u<p; }
        for (int k=j+1;k<=maxbit;k++){ uint64_t m3=m2|(1ULL<<k); if (m3+3>n) break;
          int x=isp(n-m3); double p=pm(n-m3); r3+=x; l3+=p; u=(rng(&s)>>11)*0x1.0p-53; z3+=u<p; }
      }
    }
    a->h2[r2<RC?r2:RC-1]+=1; a->h3[r3<RC?r3:RC-1]+=1; a->pp2[z2<RC?z2:RC-1]+=1; a->pp3[z3<RC?z3:RC-1]+=1; if (z3 < a->minz3) a->minz3=z3;
    if (l3>0 && (double)r3/l3 < a->minratio){ a->minratio=(double)r3/l3; a->minratio_n=n; a->minratio_l=l3; }
    if (l3>0 && (double)z3/l3 < a->minzratio) a->minzratio=(double)z3/l3;
    if (r3 < a->minr3){ a->minr3=r3; a->minn=n; a->minlam3=l3; }
    int b=(int)l2; if(b>63)b=63; a->lb2[b]+=l2; a->rb2[b]+=r2; a->cb2[b]+=1;
  }
  return 0;
}
static void sieve(uint64_t *b, uint64_t N, uint64_t lim, int roughmode){
  uint64_t nw=(N/2+63)/64; for(uint64_t w=0;w<nw;w++) b[w]=~0ULL; b[0]&=~1ULL;
  for (uint64_t q=3;q<=lim;q+=2){ int isq=1; for(uint64_t r=3;r*r<=q;r+=2) if(q%r==0){isq=0;break;} if(!isq) continue;
    uint64_t st = roughmode?3*q:q*q; for(uint64_t t=st;t<N;t+=2*q){ uint64_t i=t>>1; b[i>>6]&=~(1ULL<<(i&63)); } }
}
int main(int c, char **v){
  L=atoi(v[1]); M=strtoull(v[2],0,10); S=strtoull(v[3],0,10); Y=atoi(v[4]); NT=atoi(v[5]); SEED=strtoull(v[6],0,10);
  uint64_t N=1ULL<<(L+1);
  CY=1; for(uint32_t q=3;q<=Y;q+=2){int isq=1; for(uint32_t r=3;r*r<=q;r+=2) if(q%r==0){isq=0;break;} if(isq) CY/=(1-1.0/q);}
  prime=malloc((N/2+63)/64*8); rough=malloc((N/2+63)/64*8);
  uint64_t lim=1; while(lim*lim<N) lim++;
  sieve(prime,N,lim,0); sieve(rough,N,Y,1);
  pthread_t th[512]; T *ta=calloc(NT,sizeof(T));
  for(int i=0;i<NT;i++){ta[i].id=i; pthread_create(&th[i],0,thr,&ta[i]);}
  for(int i=0;i<NT;i++) pthread_join(th[i],0);
  double h2[RC]={0},h3[RC]={0},p2[RC]={0},p3[RC]={0},lb[64]={0},rb[64]={0},cb[64]={0}; uint64_t mr=~0ULL,mn=0,mz=~0ULL; double ml=0;
  for(int i=0;i<NT;i++){ for(int j=0;j<RC;j++){h2[j]+=ta[i].h2[j];h3[j]+=ta[i].h3[j];p2[j]+=ta[i].pp2[j];p3[j]+=ta[i].pp3[j];}
    for(int j=0;j<64;j++){lb[j]+=ta[i].lb2[j];rb[j]+=ta[i].rb2[j];cb[j]+=ta[i].cb2[j];}
    if(ta[i].minz3<mz) mz=ta[i].minz3; if(ta[i].minr3<mr){mr=ta[i].minr3;mn=ta[i].minn;ml=ta[i].minlam3;} }
  printf("L=%d M=%llu S=%llu y=%u\n",L,(unsigned long long)M,(unsigned long long)S,Y);
  printf("r2 hist (obs:sim) j=0..24:"); for(int j=0;j<25;j++) printf(" %d:%.0f:%.0f",j,h2[j],p2[j]); printf("\n");
  printf("r3 low tail (obs:sim) cumulative counts r3<=j, j=0..400 step 20:"); {double c1=0,c2=0; for(int j=0;j<RC;j++){c1+=h3[j];c2+=p3[j]; if(j%20==0) printf(" %d:%.0f:%.0f",j,c1,c2);}} printf("\n");
  printf("min r3 = %llu at n=%llu (model lambda3=%.1f); min simulated r3 = %llu\n",(unsigned long long)mr,(unsigned long long)mn,ml,(unsigned long long)mz);
  { double mr_=1e9, mz_=1e9, ml_=0; uint64_t mn_=0; for(int i=0;i<NT;i++){ if(ta[i].minratio<mr_){mr_=ta[i].minratio; mn_=ta[i].minratio_n; ml_=ta[i].minratio_l;} if(ta[i].minzratio<mz_) mz_=ta[i].minzratio; }
    printf("min r3/lambda3 = %.4f at n=%llu (lambda3=%.1f); min simulated z3/lambda3 = %.4f\n", mr_, (unsigned long long)mn_, ml_, mz_); }
  printf("lambda2 bins (bin: mean lambda, mean r2, count):"); for(int j=0;j<64;j++) if(cb[j]>0) printf(" %d:%.2f/%.2f/%.0f",j,lb[j]/cb[j],rb[j]/cb[j],cb[j]); printf("\n");
  return 0;
}

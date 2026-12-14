// model3.c: sampled model expectation of budget-k failures for odd n in a stratum.
// Stratum: n odd in [2^L, 2^{L+1}), n ≡ 0 mod M, and (if M2 > 1) n ≢ 0 mod M2.
// p(t) = 1[t has no prime factor in [3,y]] * 2 C_y / ln t (t >= 2^22 assumed; for L >= 26 every
// candidate t = n - m with m <= n/2... small t occur only when m is near n; those t < 2^22 use exact primality).
// Output: mean Pfail, implied expected count in the stratum, and sampling s.e.
// Build: python3 -m ziglang cc -O3 -march=native -pthread model3.c -o model3 -lm
// Run: ./model3 L k y M M2 S threads seed
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <pthread.h>
static int L,K,NT; static uint32_t Y; static uint64_t M,M2,S,SEED; static double CY;
static uint64_t Q[2000]; static int NQ; static uint64_t P2[2000][64]; static int EXTRA;
static uint64_t *sp; // small primes bitset < 2^22
#define SM (1u<<22)
static inline int smallp(uint64_t t){ if(t<2) return 0; if(t==2) return 1; if(!(t&1)) return 0; uint64_t i=t>>1; return (sp[i>>6]>>(i&63))&1; }
static uint64_t rng(uint64_t *s){ *s^=*s<<13; *s^=*s>>7; *s^=*s<<17; return *s; }
typedef struct { int id; double s1, s2, mx, se; double minlf; double byres[6][256]; } T;
static const int RQ[6]={7,13,241,31,73,41};
static void *thr(void *v){
  T *a=v; uint64_t s=SEED*0x9E3779B97F4A7C15ULL + a->id*0xBF58476D1CE4E5B9ULL + 7; for(int i=0;i<20;i++) rng(&s);
  uint64_t lo=1ULL<<L; uint64_t nr[2000];
  for(uint64_t it=a->id; it<S; it+=NT){
    uint64_t n;
    do { n = lo + (rng(&s)&(lo-1)); n -= n%M; } while(n<lo || !(n&1) || (M2>1 && n%M2==0));
    for(int i=0;i<NQ;i++) nr[i]=n%Q[i];
    int maxbit=63-__builtin_clzll(n);
    double lf=0; int dead=0;
    if(__builtin_popcountll(n-2)<=K) dead=1;
    // enumerate exponent sets: up to K distinct exponents in [1,maxbit]
    int e[8]; int depth;
    // iterative enumeration via recursion emulation
    for(int j=0;j<=K && !dead;j++){
      // combinations of j exponents
      if(j==0){ e[0]=0; }
      int c[8]; for(int i=0;i<j;i++) c[i]=i+1;
      while(!dead){
        uint64_t m=0; for(int i=0;i<j;i++) m|=1ULL<<c[i];
        if(j==0 || c[j-1]<=maxbit){
          if(m+3<=n){
            uint64_t t=n-m; double p;
            if(t<SM) p=smallp(t)?1:0;
            else { int r=1; for(int i=0;i<NQ;i++){ uint64_t q=Q[i]; uint64_t x=nr[i]+ 8*q; for(int h=0;h<j;h++) x-=P2[i][c[h]]; if(x%q==0){ r=0; break; } }
                   p = r ? 2*CY/log((double)t) : 0; if(p>1)p=1; }
            if(p>=1){ dead=1; break; }
            lf+=log1p(-p);
          }
        }
        if(j==0) break;
        // next combination
        int i=j-1; while(i>=0 && c[i]==maxbit-(j-1-i)) i--;
        if(i<0) break;
        c[i]++; for(int h=i+1;h<j;h++) c[h]=c[h-1]+1;
      }
    }
    double w = dead?0:exp(lf); a->s1+=w; a->s2+=w*w; for(int z=0;z<6;z++) a->byres[z][n%RQ[z]]+=w;
    if(!dead){ if(lf>a->mx){ a->se = a->se*exp(a->mx-lf) + 1; a->mx=lf; } else a->se += exp(lf-a->mx); }
  }
  return 0;
}
int main(int c,char**v){
  L=atoi(v[1]);K=atoi(v[2]);Y=atoi(v[3]); EXTRA = (c>9) ? atoi(v[9]) : 0;M=strtoull(v[4],0,10);M2=strtoull(v[5],0,10);S=strtoull(v[6],0,10);NT=atoi(v[7]);SEED=strtoull(v[8],0,10);
  CY=1; NQ=0;
  for(uint32_t q=3;q<=Y;q+=2){int isq=1; for(uint32_t r=3;r*r<=q;r+=2) if(q%r==0){isq=0;break;} if(isq){CY/=(1-1.0/q); Q[NQ]=q; uint64_t x=1; for(int a=0;a<64;a++){P2[NQ][a]=x; x=x*2%q;} NQ++;}}
  if(EXTRA){ FILE*f=fopen("extra_primes.txt","r"); unsigned long long q; while(fscanf(f,"%llu",&q)==1){ CY/=(1-1.0/q); Q[NQ]=q; unsigned __int128 x=1; for(int a=0;a<64;a++){P2[NQ][a]=(uint64_t)x; x=x*2%q;} NQ++; } fclose(f); }
  sp=malloc((SM/2+63)/64*8); { uint64_t nw=(SM/2+63)/64; for(uint64_t w=0;w<nw;w++) sp[w]=~0ULL; sp[0]&=~1ULL;
    for(uint64_t q=3;q*q<SM;q+=2){ uint64_t i=q>>1; if(!((sp[i>>6]>>(i&63))&1)) continue; for(uint64_t t=q*q;t<SM;t+=2*q){uint64_t j=t>>1; sp[j>>6]&=~(1ULL<<(j&63));} } }
  pthread_t th[512]; T*ta=calloc(NT,sizeof(T)); for(int i=0;i<NT;i++){ta[i].mx=-1e300;}
  for(int i=0;i<NT;i++){ta[i].id=i; pthread_create(&th[i],0,thr,&ta[i]);}
  for(int i=0;i<NT;i++) pthread_join(th[i],0);
  double s1=0,s2=0,MX=-1e300,SE=0; for(int i=0;i<NT;i++){s1+=ta[i].s1;s2+=ta[i].s2; if(ta[i].mx>MX){SE=SE*exp(MX-ta[i].mx); MX=ta[i].mx;} SE+=ta[i].se*exp(ta[i].mx-MX);}
  double mean=s1/S, var=s2/S-mean*mean; if(var<0)var=0;
  // stratum size: odd n in block, ≡0 mod M (M odd), minus ≡0 mod M2
  double blk=(double)(1ULL<<(L-1)); double sz=blk/M; if(M2>1) sz-=blk/M2;
  double blk0=(double)(1ULL<<(L-1)); double sz0=blk0/M; if(M2>1) sz0-=blk0/M2;
  printf("log10(expected)=%.2f (max single-sample log10 Pfail=%.2f)\n", (MX+log(SE/S)+log(sz0))/log(10), MX/log(10));
  { double br[6][256]={{0}}; for(int i=0;i<NT;i++) for(int z=0;z<6;z++) for(int r=0;r<RQ[z];r++) br[z][r]+=ta[i].byres[z][r];
    for(int z=0;z<6;z++){ printf("mass by n mod %d:",RQ[z]); for(int r=0;r<RQ[z];r++){ double f=br[z][r]/s1; if(RQ[z]<50 || f>0.02) printf(" %d:%.3f",r,f);} printf("\n"); } }
  printf("L=%d k=%d y=%u M=%llu M2=%llu S=%llu meanPfail=%.4g se=%.2g stratum=%.4g expected=%.4g +- %.2g\n",L,K,Y,(unsigned long long)M,(unsigned long long)M2,(unsigned long long)S,mean,sqrt(var/S),sz,mean*sz,sqrt(var/S)*sz);
  return 0;
}

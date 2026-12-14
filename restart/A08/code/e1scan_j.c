// For p prime, n: list all monic f of degree n with d(f) >= 2 (no f + c t^a irreducible), split by f(0)=0 / f(0)!=0.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
int P,N,JMAX; uint64_t PW[40];
int main(int argc,char**argv){
  P=atoi(argv[1]);N=atoi(argv[2]);JMAX=argc>3?atoi(argv[3]):N; PW[0]=1; for(int i=1;i<40;i++)PW[i]=PW[i-1]*P;
  uint64_t QN=PW[N]; uint8_t*red=calloc(QN,1);
  // sieve reducibles: all products g*h, g monic deg a (any), h monic deg N-a, 1<=a<=N/2
  uint8_t g[40],h[40],pr[40];
  for(int a=1;a<=N/2;a++) for(uint64_t gi=0;gi<PW[a];gi++){ uint64_t x=gi; for(int i=0;i<a;i++){g[i]=x%P;x/=P;} g[a]=1;
    for(uint64_t hi=0;hi<PW[N-a];hi++){ uint64_t y=hi; for(int i=0;i<N-a;i++){h[i]=y%P;y/=P;} h[N-a]=1;
      memset(pr,0,N+1); for(int i=0;i<=a;i++) if(g[i]) for(int j=0;j<=N-a;j++) pr[i+j]=(pr[i+j]+g[i]*h[j])%P;
      uint64_t idx=0; for(int i=N-1;i>=0;i--) idx=idx*P+pr[i]; red[idx]=1; } }
  uint64_t e0=0,e1=0; int shown=0;
  for(uint64_t x=0;x<QN;x++){ int ok=0;
    for(int j=0;j<JMAX&&!ok;j++){ int dig=(x/PW[j])%P; uint64_t base=x-dig*PW[j]; for(int v=0;v<P;v++) if(!red[base+v*PW[j]]){ok=1;break;} }
    if(!ok){ if(x%P==0) e0++; else { e1++; if(shown<5){ printf("f(0)!=0 exception: t^%d",N); uint64_t y=x; for(int j=0;j<N;j++){int c=y%P;y/=P; if(c) printf(" + %d t^%d",c,j);} printf("\n"); shown++; } } } }
  printf("p=%d n=%d E1 with f(0)=0: %llu ; E1 with f(0)!=0: %llu\n",P,N,(unsigned long long)e0,(unsigned long long)e1);
}

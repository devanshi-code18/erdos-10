// Odd-only sieve. For odd n < N: report odd n not of form p + b with s_2(b) <= 2 (p prime <= n).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static uint64_t *cw; // bit i <-> odd number 2i+1, 1 = composite
static inline int isp(uint64_t m){ if(m<2) return 0; if(!(m&1)) return m==2; uint64_t i=m>>1; return !((cw[i>>6]>>(i&63))&1); }
int main(int argc,char**argv){
  uint64_t N=strtoull(argv[1],0,10); uint64_t M=N/2+1;
  cw=calloc(M/64+2,8); cw[0]|=1; // 1 not prime
  for(uint64_t p=3;p*p<N;p+=2) if(!((cw[(p>>1)>>6]>>((p>>1)&63))&1))
    for(uint64_t j=p*p;j<N;j+=2*p){uint64_t i=j>>1; cw[i>>6]|=1ULL<<(i&63);}
  fprintf(stderr,"sieved\n");
  uint64_t cnt=0;
  for(uint64_t n=3;n<N;n+=2){
    if(isp(n)) continue;
    int ok=0;
    for(int a=0;(1ULL<<a)<n;a++){
      uint64_t m=n-(1ULL<<a);
      if(isp(m)){ok=1;break;}
      for(int b=a;(1ULL<<b)<=m;b++){ if(isp(m-(1ULL<<b))){ok=1;break;} }
      if(ok)break;
    }
    if(!ok){cnt++; printf("%llu\n",(unsigned long long)n); fflush(stdout);}
  }
  fprintf(stderr,"count %llu\n",(unsigned long long)cnt);
}

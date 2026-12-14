// For odd n < N: compute A(n) restricted to <=2 powers; output odd n with no rep p + b, s_2(b)<=2 (p<=n prime).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint8_t *comp; // bit array over all integers
#define ISP(x) (!(comp[(x)>>3]>>((x)&7)&1))
int main(int argc,char**argv){
  uint64_t N=strtoull(argv[1],0,10);
  comp=calloc(N/8+1,1);
  comp[0]|=3; // 0,1 not prime
  for(uint64_t i=2;i*i<N;i++) if(ISP(i)) for(uint64_t j=i*i;j<N;j+=i) comp[j>>3]|=1<<(j&7);
  uint64_t cnt=0;
  for(uint64_t n=3;n<N;n+=2){
    int ok=0;
    if(ISP(n)) continue;
    for(int a=0;(1ULL<<a)<n && !ok;a++){
      uint64_t m=n-(1ULL<<a);
      if(m>=2 && ISP(m)) {ok=1;break;}
      for(int b=a;(1ULL<<b)<=m && !ok;b++){
        uint64_t mm=m-(1ULL<<b);
        if(mm>=2 && ISP(mm)) ok=1;
      }
    }
    if(!ok){cnt++; printf("%llu\n",(unsigned long long)n);}
  }
  fprintf(stderr,"count %llu\n",(unsigned long long)cnt);
}

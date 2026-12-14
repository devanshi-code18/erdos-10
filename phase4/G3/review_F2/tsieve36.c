// tsieve lo hi out : segmented sieve on [lo,hi) (hi <= 2^32+1), accumulate per (bitlen b, popcount k): count and sum log p (long double)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned long long u64;
int main(int argc,char**argv){
  u64 lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10);
  long double S[40][40]; u64 C[40][40]; memset(S,0,sizeof S); memset(C,0,sizeof C);
  // small primes up to 65536
  int LIM=262145; char*c=calloc(LIM,1); int *sp=malloc(sizeof(int)*30000); int ns=0;
  for(int i=2;i<LIM;i++){ if(!c[i]){ sp[ns++]=i; for(long j=(long)i*i;j<LIM;j+=i) c[j]=1; } }
  const u64 SEG=1<<22; unsigned char *seg=malloc(SEG);
  for(u64 a=lo;a<hi;a+=SEG){ u64 b=a+SEG; if(b>hi) b=hi; u64 len=b-a; memset(seg,1,len);
    for(int t=0;t<ns;t++){ u64 p=sp[t]; if(p*p>=b) break; u64 st=((a+p-1)/p)*p; if(st<p*p) st=p*p; for(u64 x=st;x<b;x+=p) seg[x-a]=0; }
    for(u64 i=0;i<len;i++) if(seg[i]){ u64 n=a+i; if(n<2) continue; int bl=64-__builtin_clzll(n); int k=__builtin_popcountll(n); S[bl][k]+=logl((long double)n); C[bl][k]++; }
  }
  FILE*o=fopen(argv[3],"w"); for(int bl=1;bl<40;bl++) for(int k=0;k<40;k++) if(C[bl][k]) fprintf(o,"%d %d %llu %.21Lg\n",bl,k,C[bl][k],S[bl][k]); fclose(o); return 0; }

// Incomplete capacity: for prime q, H, compute max_beta #{(a,b,c) in [0,H)^3 ordered : 2^a+2^b+2^c = beta mod q}
// Uses hash counting over H^3 triples (H up to ~200).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned long long u64; typedef __uint128_t u128;
static u64 mulmod(u64 a,u64 b,u64 m){return (u64)((u128)a*b%m);}
int main(int argc,char**argv){
  u64 q=strtoull(argv[1],0,10); int H=atoi(argv[2]);
  u64 *p=malloc(sizeof(u64)*H); p[0]=1%q; for(int i=1;i<H;i++) p[i]=mulmod(p[i-1],2,q);
  // order
  u64 x=2%q; u64 d=1; while(x!=1 && d<= (u64)4*H){x=mulmod(x,2,q);d++;}
  size_t N=(size_t)H*H*H; size_t cap=1; while(cap<2*N) cap<<=1;
  u64 *key=malloc(sizeof(u64)*cap); uint32_t *cnt=calloc(cap,4);
  memset(key,0xff,sizeof(u64)*cap);
  uint32_t best=0; u64 bb=0;
  for(int a=0;a<H;a++)for(int b=0;b<H;b++){u64 s=p[a]+p[b]; if(s>=q)s-=q; for(int c=0;c<H;c++){u64 t=s+p[c]; if(t>=q)t-=q;
    size_t h=(t*0x9E3779B97F4A7C15ULL)>>3 & (cap-1);
    while(key[h]!=~0ULL && key[h]!=t) h=(h+1)&(cap-1);
    key[h]=t; cnt[h]++; if(cnt[h]>best){best=cnt[h];bb=t;}}}
  printf("q=%llu H=%d ord=%s%llu max_ordered=%u ratio_to_H2=%.4f beta=%llu\n",q,H,(d>(u64)4*H)?">":"",d,best,best/(double)H/H,bb);
  return 0;}

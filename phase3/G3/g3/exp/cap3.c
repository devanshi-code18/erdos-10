// cap3 q E : max_r #{(a,b,c) in [0,E)^3 ordered : 2^a+2^b+2^c = r mod q}, q < 2^250 odd.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
#define L 4
typedef struct { u64 w[L]; } N;
static N Q;
static int geq(const N*a,const N*b){for(int i=L-1;i>=0;i--){if(a->w[i]!=b->w[i])return a->w[i]>b->w[i];}return 1;}
static void sub(N*a,const N*b){u64 br=0;for(int i=0;i<L;i++){u128 t=(u128)a->w[i]-b->w[i]-br;a->w[i]=(u64)t;br=(t>>64)?1:0;}}
static void add(N*r,const N*a,const N*b){u64 c=0;for(int i=0;i<L;i++){u128 t=(u128)a->w[i]+b->w[i]+c;r->w[i]=(u64)t;c=(u64)(t>>64);} }
static void addmod(N*r,const N*a,const N*b){add(r,a,b); if(geq(r,&Q)) sub(r,&Q);}
static void parse(N*a,const char*s){memset(a,0,sizeof(N));for(;*s;s++){u64 c=*s-'0';for(int i=0;i<L;i++){u128 t=(u128)a->w[i]*10+c;a->w[i]=(u64)t;c=(u64)(t>>64);}}}
int main(int argc,char**argv){
  parse(&Q,argv[1]); int E=atoi(argv[2]);
  N*p=malloc(sizeof(N)*E); memset(&p[0],0,sizeof(N)); p[0].w[0]=1; if(geq(&p[0],&Q)) sub(&p[0],&Q);
  for(int i=1;i<E;i++) addmod(&p[i],&p[i-1],&p[i-1]);
  size_t n=(size_t)E*E*E, cap=1; while(cap<2*n) cap<<=1;
  N*key=malloc(sizeof(N)*cap); uint32_t*cnt=calloc(cap,4); unsigned char*used=calloc(cap,1);
  uint32_t best=0; size_t distinct=0; double sumsq=0;
  for(int a=0;a<E;a++)for(int b=0;b<E;b++){N s; addmod(&s,&p[a],&p[b]); for(int c=0;c<E;c++){N t; addmod(&t,&s,&p[c]);
    u64 h=(t.w[0]*0x9E3779B97F4A7C15ULL)^(t.w[1]*0xC2B2AE3D27D4EB4FULL)^(t.w[2]*0x165667B19E3779F9ULL)^t.w[3];
    size_t j=(h>>7)&(cap-1);
    while(used[j] && memcmp(&key[j],&t,sizeof(N))) j=(j+1)&(cap-1);
    if(!used[j]){used[j]=1;key[j]=t;distinct++;}
    cnt[j]++; if(cnt[j]>best)best=cnt[j];}}
  for(size_t j=0;j<cap;j++) if(used[j]) sumsq+=(double)cnt[j]*cnt[j];
  printf("%s %d %u %zu %.0f\n",argv[1],E,best,distinct,sumsq);
  return 0;}

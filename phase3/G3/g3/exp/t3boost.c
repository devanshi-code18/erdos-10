// For all primes q in [qlo,qhi] (segment), compute R2H(q)=max_{gamma != 0} #{(a,b) in [0,H)^2 ordered: 2^a+2^b = gamma mod q}
// and T3(q)=max_beta #{(a,b,c) in [0,H)^3} when mode=3. Output top results grouped by order bucket.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned long long u64;
int main(int argc,char**argv){
  int H=atoi(argv[1]); u64 qlo=strtoull(argv[2],0,10), qhi=strtoull(argv[3],0,10); int mode=atoi(argv[4]);
  // sieve primes up to qhi
  char*comp=calloc(qhi+1,1); for(u64 i=2;i*i<=qhi;i++) if(!comp[i]) for(u64 j=i*i;j<=qhi;j+=i) comp[j]=1;
  u64 *p=malloc(8*H); size_t cap=1; size_t n=(mode==3)?(size_t)H*H*H:(size_t)H*H; while(cap<2*n) cap<<=1;
  u64*key=malloc(8*cap); uint32_t*cnt=malloc(4*cap);
  double bestratio[4]={0}; u64 bestq[4]={0}; u64 bestd[4]={0}; uint32_t bestv[4]={0};
  for(u64 q=(qlo|1);q<=qhi;q+=2){ if(comp[q]) continue;
    // order of 2 up to 4H (cap)
    u64 x=2%q,d=1; while(x!=1 && d<=(u64)H*H){x=x*2%q;d++;}
    if(d<(u64)H) continue; int bucket = (q<(u64)H*H)?0:((q<(u64)H*H*H/8)?1:((q<(u64)H*H*H*4)?2:3));
    p[0]=1; for(int i=1;i<H;i++) p[i]=p[i-1]*2%q;
    memset(key,0xff,8*cap); memset(cnt,0,4*cap); uint32_t best=0;
    if(mode==2){ for(int a=0;a<H;a++)for(int b=0;b<H;b++){u64 t=p[a]+p[b]; if(t>=q)t-=q; if(t==0) continue;
        size_t h=(t*0x9E3779B97F4A7C15ULL)>>11&(cap-1); while(key[h]!=~0ULL&&key[h]!=t) h=(h+1)&(cap-1); key[h]=t; if(++cnt[h]>best)best=cnt[h];}}
    else { for(int a=0;a<H;a++)for(int b=0;b<H;b++){u64 s=p[a]+p[b]; if(s>=q)s-=q; for(int c=0;c<H;c++){u64 t=s+p[c]; if(t>=q)t-=q;
        size_t h=(t*0x9E3779B97F4A7C15ULL)>>11&(cap-1); while(key[h]!=~0ULL&&key[h]!=t) h=(h+1)&(cap-1); key[h]=t; if(++cnt[h]>best)best=cnt[h];}}}
    double r = (mode==2)? best/(double)H : (double)best*q/((double)H*H*H); if(q>(u64)H*H*H*4) r=best;
    // subtract random expectation: mode3 mean H^3/q
    if(r>bestratio[bucket]){bestratio[bucket]=r;bestq[bucket]=q;bestd[bucket]=d;bestv[bucket]=best;}
  }
  const char*nm[4]={"d>=H, q<H^2: boost Tq*q/H^3","d>=H, H^2<=q<H^3/8: boost","d>=H, H^3/8<=q<4H^3: boost","d>=H, q>=4H^3: raw Tq"};
  for(int b=0;b<4;b++) printf("H=%d mode=%d q in [%llu,%llu] %s: max ratio %.4f (count %u at q=%llu, d=%llu)\n",H,mode,qlo,qhi,nm[b],bestratio[b],bestv[b],bestq[b],bestd[b]);
  return 0;}

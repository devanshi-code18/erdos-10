// exhaustive optimum: primes small, all residue combos; elements = K-subsets of [0,H)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned long long u64;
int K,H,np; u64 P[16]; size_t N, W; u64 **bs[16];
int main(int argc,char**argv){ K=atoi(argv[1]); H=atoi(argv[2]); np=argc-3; for(int i=0;i<np;i++) P[i]=strtoull(argv[3+i],0,10);
  // enumerate subsets
  int a[8]; size_t cap=1<<26; int (*S)[8]=malloc(sizeof(int[8])*cap); N=0;
  for(int i=0;i<K;i++) a[i]=i;
  while(1){ memcpy(S[N++],a,sizeof(int)*K); int j=K-1; while(j>=0 && a[j]==H-K+j) j--; if(j<0) break; a[j]++; for(int l=j+1;l<K;l++) a[l]=a[l-1]+1; }
  W=(N+63)/64;
  for(int i=0;i<np;i++){ u64 q=P[i]; bs[i]=malloc(sizeof(u64*)*q); for(u64 r=0;r<q;r++) bs[i][r]=calloc(W,8);
    u64 pw[256]; pw[0]=1%q; for(int e=1;e<H;e++) pw[e]=pw[e-1]*2%q;
    for(size_t x=0;x<N;x++){ u64 s=0; for(int j=0;j<K;j++) s=(s+pw[S[x][j]])%q; bs[i][s][x>>6]|=1ULL<<(x&63); } }
  // DFS over residues with cumulative OR
  u64 *acc=malloc(8*W*(np+1)); memset(acc,0,8*W); u64 best=0; u64 r[16]={0}; u64 bestr[16];
  int lvl=0; r[0]=(u64)-1;
  while(lvl>=0){
    r[lvl]++; if(r[lvl]>=P[lvl]){ lvl--; continue; }
    u64 *prev=acc+W*lvl, *cur=acc+W*(lvl+1); u64 *b=bs[lvl][r[lvl]];
    for(size_t w=0;w<W;w++) cur[w]=prev[w]|b[w];
    if(lvl==np-1){ u64 c=0; for(size_t w=0;w<W;w++) c+=__builtin_popcountll(cur[w]); if(c>best){best=c; memcpy(bestr,r,sizeof(r));} }
    else { lvl++; r[lvl]=(u64)-1; }
  }
  printf("K=%d H=%d primes:",K,H); for(int i=0;i<np;i++) printf(" %llu",P[i]); printf("  N=%zu exhaustive min uncovered=%llu (%.5f) residues:",N,N-best,(double)(N-best)/N); for(int i=0;i<np;i++) printf(" %llu",bestr[i]); printf("\n");
  return 0;}

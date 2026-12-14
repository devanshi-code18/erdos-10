// headmin.c: exact minimum over ALL residue classes of the raw survival fraction of ordered triples
// t in (Z/Lambda)^3 (repeats allowed) with q !| r_q - (2^t1+2^t2+2^t3) for every prime q in E u X.
// Stage 1 (tensor): survival for every class of the E primes at once (per-axis transform g -> total - g).
// Stage 2: classes in increasing E-survival; for each, exact branch and bound over the X primes on its alive set.
// Stop when (E-survival - sum of global max kills of X) >= best found. Rigorous min.
// Usage: ./headmin Lambda nE q1 .. qnE  x1 .. xm
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
static int LAM, NE, NX; static uint64_t QE[32], QX[64];
static uint64_t pw(uint64_t q, int e){ uint64_t r=1%q, b=2%q; while(e){ if(e&1) r=(u128)r*b%q; b=(u128)b*b%q; e>>=1;} return r; }
static uint64_t ord(uint64_t q){ uint64_t x=2%q; uint64_t d=1; while(x!=1){ x=(u128)x*2%q; d++; } return d; }
static int T; // number of triples
static uint32_t *sE[32]; static uint64_t *sX[64];
// X B&B data
static int *alive; static int nalive;
typedef struct { uint64_t v; int c; } VC;
static int cmpvc(const void*a,const void*b){ const VC*x=a,*y=b; return (x->v<y->v)?-1:(x->v>y->v); }
static uint64_t bestX; // max kill found within current class
static char *dead; // per alive index
static int *ordX;
// For each X prime: values of its residues on alive list; we compute kill counts dynamically.
static uint64_t *tmpv;
static long long nodes;
static uint32_t *cntarr[64]; static uint32_t *stamp[64]; static uint32_t curstamp[64];
static uint64_t killcount_max(int qi, int *idx, int nidx, uint64_t *bestval){
  if (QX[qi] <= (1u<<22)){
    uint32_t st=++curstamp[qi]; uint32_t *c=cntarr[qi], *sp=stamp[qi]; uint64_t bm=0,bv=0;
    for(int i=0;i<nidx;i++){ int a=idx[i]; if(dead[a]) continue; uint64_t v=sX[qi][alive[a]];
      if(sp[v]!=st){ sp[v]=st; c[v]=0; } c[v]++; if(c[v]>bm){ bm=c[v]; bv=v; } }
    *bestval=bv; return bm;
  }
  int n=0; for(int i=0;i<nidx;i++){ int a=idx[i]; if(!dead[a]) tmpv[n++]=sX[qi][alive[a]]; }
  if(!n){ *bestval=0; return 0; }
  int cmp(const void*a,const void*b){ uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b; return x<y?-1:x>y; }
  qsort(tmpv,n,8,cmp);
  uint64_t bm=0,bv=tmpv[0]; int run=1;
  for(int i=1;i<=n;i++){ if(i<n && tmpv[i]==tmpv[i-1]) run++; else { if((uint64_t)run>bm){bm=run;bv=tmpv[i-1];} run=1; } }
  *bestval=bv; return bm;
}
static int *allidx;
static void bb(int lvl, uint64_t killed){
  nodes++;
  if (killed > bestX) bestX = killed;
  if (lvl==NX) return;
  // upper bound: killed + sum over remaining of their max kill on current alive (restricted bound)
  uint64_t ub=killed; uint64_t mk[64];
  for(int j=lvl;j<NX;j++){ uint64_t bv; mk[j]=killcount_max(j,allidx,nalive,&bv); ub+=mk[j]; }
  if (ub <= bestX) return;
  // branch on prime lvl: candidate values sorted by kill desc (only values present + "kill nothing")
  int n=0; for(int i=0;i<nalive;i++) if(!dead[i]) tmpv[n++]=sX[lvl][alive[i]];
  int cmp(const void*a,const void*b){ uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b; return x<y?-1:x>y; }
  qsort(tmpv,n,8,cmp);
  VC *vc=malloc(sizeof(VC)*(n+1)); int nv=0; int run=1;
  for(int i=1;i<=n;i++){ if(i<n && tmpv[i]==tmpv[i-1]) run++; else { vc[nv].v=tmpv[i-1]; vc[nv].c=run; nv++; run=1; } }
  // sort by count desc
  int cmpc(const void*a,const void*b){ return ((VC*)b)->c - ((VC*)a)->c; }
  qsort(vc,nv,sizeof(VC),cmpc);
  int *marked=malloc(sizeof(int)*nalive);
  for(int k=0;k<nv;k++){
    // bound for this branch: killed + vc[k].c + sum_{j>lvl} mk[j]
    uint64_t b2=killed+vc[k].c; for(int j=lvl+1;j<NX;j++) b2+=mk[j];
    if (b2 <= bestX) break;
    int nm=0; for(int i=0;i<nalive;i++) if(!dead[i] && sX[lvl][alive[i]]==vc[k].v){ dead[i]=1; marked[nm++]=i; }
    bb(lvl+1, killed+nm);
    for(int i=0;i<nm;i++) dead[marked[i]]=0;
  }
  // option: value hitting nothing (killed unchanged) -- dominated by any value with c>=0, skip unless nv==0
  if(nv==0) bb(lvl+1, killed);
  free(marked); free(vc);
}
int main(int argc,char**argv){
  LAM=atoi(argv[1]); NE=atoi(argv[2]); for(int i=0;i<NE;i++) QE[i]=strtoull(argv[3+i],0,10);
  NX=argc-3-NE; for(int i=0;i<NX;i++) QX[i]=strtoull(argv[3+NE+i],0,10);
  T=LAM*LAM*LAM;
  for(int i=0;i<NE;i++) if(LAM%ord(QE[i])){ fprintf(stderr,"ord(%llu) !| Lambda\n",(unsigned long long)QE[i]); return 1; }
  for(int i=0;i<NX;i++) if(LAM%ord(QX[i])){ fprintf(stderr,"ord(%llu) !| Lambda\n",(unsigned long long)QX[i]); return 1; }
  uint64_t N=1, stride[32]; for(int i=0;i<NE;i++){ stride[i]=N; N*=QE[i]; }
  fprintf(stderr,"Lambda=%d T=%d classes(E)=%llu\n",LAM,T,(unsigned long long)N);
  for(int i=0;i<NE;i++){ sE[i]=malloc(4*(size_t)T); uint64_t q=QE[i]; uint64_t *p2=malloc(8*LAM); for(int a=0;a<LAM;a++) p2[a]=pw(q,a);
    int t=0; for(int a=0;a<LAM;a++) for(int b=0;b<LAM;b++) for(int c=0;c<LAM;c++) sE[i][t++]=(p2[a]+p2[b]+p2[c])%q; free(p2); }
  for(int i=0;i<NX;i++){ sX[i]=malloc(8*(size_t)T); uint64_t q=QX[i]; uint64_t *p2=malloc(8*LAM); for(int a=0;a<LAM;a++) p2[a]=pw(q,a);
    int t=0; for(int a=0;a<LAM;a++) for(int b=0;b<LAM;b++) for(int c=0;c<LAM;c++){ u128 s=(u128)p2[a]+p2[b]+p2[c]; sX[i][t++]=(uint64_t)(s%q);} free(p2); }
  for(int i=0;i<NX;i++) if(QX[i]<=(1u<<22)){ cntarr[i]=malloc(4*QX[i]); stamp[i]=calloc(QX[i],4); curstamp[i]=0; }
  // global max kill per X prime
  uint64_t G=0; tmpv=malloc(8*(size_t)T);
  for(int i=0;i<NX;i++){ memcpy(tmpv,sX[i],8*(size_t)T); int cmp(const void*a,const void*b){ uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b; return x<y?-1:x>y; }
    qsort(tmpv,T,8,cmp); uint64_t bm=0; int run=1; for(int k=1;k<=T;k++){ if(k<T&&tmpv[k]==tmpv[k-1]) run++; else { if((uint64_t)run>bm) bm=run; run=1; } }
    G+=bm; fprintf(stderr,"X q=%llu ord=%llu maxkill=%.5f\n",(unsigned long long)QX[i],(unsigned long long)ord(QX[i]),(double)bm/T); }
  // tensor
  uint32_t *g=calloc(N,4); if(!g){ fprintf(stderr,"oom\n"); return 1; }
  for(int t=0;t<T;t++){ uint64_t idx=0; for(int i=0;i<NE;i++) idx+=sE[i][t]*stride[i]; g[idx]++; }
  for(int i=0;i<NE;i++){ uint64_t q=QE[i], s=stride[i];
    #pragma omp parallel for schedule(static)
    for(uint64_t base=0; base<N; base++){ if((base/s)%q) continue; // base has digit i = 0
      uint64_t tot=0; for(uint64_t v=0;v<q;v++) tot+=g[base+v*s]; for(uint64_t v=0;v<q;v++) g[base+v*s]=(uint32_t)(tot-g[base+v*s]); } }
  uint32_t mn=UINT32_MAX; uint64_t amin=0; for(uint64_t r=0;r<N;r++) if(g[r]<mn){ mn=g[r]; amin=r; }
  fprintf(stderr,"E-only min survival %u/%d = %.6f\n",mn,T,(double)mn/T);
  alive=malloc(4*(size_t)T); dead=calloc(T,1); allidx=malloc(4*(size_t)T); for(int i=0;i<T;i++) allidx[i]=i;
  uint64_t best=UINT64_MAX; uint64_t bestr=0; long long ncand=0;
  // evaluate one class r: returns exact survival with X optimised
  #define EVAL(r) ({ uint64_t rr[32]; uint64_t x_=(r); for(int i=0;i<NE;i++){ rr[i]=x_%QE[i]; x_/=QE[i]; } \
      nalive=0; for(int t=0;t<T;t++){ int ok=1; for(int i=0;i<NE;i++) if(sE[i][t]==rr[i]){ok=0;break;} if(ok) alive[nalive++]=t; } \
      bestX=0; nodes=0; if(NX) bb(0,0); ncand++; (uint64_t)(nalive-bestX); })
  best=EVAL(amin); bestr=amin;
  fprintf(stderr,"first class surv %.6f\n",(double)best/T);
  uint64_t thr=best+G; // candidates must have g < thr
  uint64_t nc=0; for(uint64_t r=0;r<N;r++) if(g[r]<thr) nc++;
  fprintf(stderr,"candidates with E-surv < best+G: %llu\n",(unsigned long long)nc);
  uint64_t *cand=malloc(8*(nc+1)); uint64_t k=0; for(uint64_t r=0;r<N;r++) if(g[r]<thr) cand[k++]=(((uint64_t)g[r])<<40)|r;
  int cmpu(const void*a,const void*b){ uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b; return x<y?-1:x>y; }
  qsort(cand,nc,8,cmpu);
  for(uint64_t i=0;i<nc;i++){ uint64_t gv=cand[i]>>40, r=cand[i]&((1ULL<<40)-1);
    if ((int64_t)gv-(int64_t)G >= (int64_t)best) break;
    if (r==amin) continue;
    { // canonical under simultaneous doubling (t -> t+1): skip if some image has smaller index
      uint64_t rr[32], x_=r; for(int i=0;i<NE;i++){ rr[i]=x_%QE[i]; x_/=QE[i]; }
      int skip=0; for(int k=1;k<LAM && !skip;k++){ uint64_t idx=0; for(int i=0;i<NE;i++){ rr[i]=rr[i]*2%QE[i]; idx+=rr[i]*stride[i]; } if(idx<r) skip=1; }
      if(skip) continue;
      // quick conditional bound
      for(int i=0;i<NE;i++){ rr[i]=0; } x_=r; for(int i=0;i<NE;i++){ rr[i]=x_%QE[i]; x_/=QE[i]; }
      nalive=0; for(int t=0;t<T;t++){ int ok=1; for(int i=0;i<NE;i++) if(sE[i][t]==rr[i]){ok=0;break;} if(ok) alive[nalive++]=t; }
      uint64_t ub=0, bv; for(int j=0;j<NX;j++) ub+=killcount_max(j,allidx,nalive,&bv);
      if ((int64_t)nalive-(int64_t)ub >= (int64_t)best) continue;
    }
    uint64_t sv=EVAL(r);
    if(sv<best){ best=sv; bestr=r; fprintf(stderr,"class %llu: E-surv %llu, surv %.6f (nodes %lld)\n",(unsigned long long)r,(unsigned long long)gv,(double)sv/T,nodes); }
  }
  uint64_t x=bestr; printf("Lambda=%d E={",LAM); for(int i=0;i<NE;i++){ printf("%llu%s",(unsigned long long)QE[i],i<NE-1?",":""); } printf("} X={"); for(int i=0;i<NX;i++) printf("%llu%s",(unsigned long long)QX[i],i<NX-1?",":"");
  printf("}\nexact min raw survival = %llu/%d = %.6f  (E-only min %.6f, candidates %lld, sumXmaxkill %.5f)\nargmin E residues:",(unsigned long long)best,T,(double)best/T,(double)mn/T,ncand,(double)G/T);
  for(int i=0;i<NE;i++){ printf(" %llu mod %llu",(unsigned long long)(x%QE[i]),(unsigned long long)QE[i]); x/=QE[i]; } printf("\n");
  return 0;
}

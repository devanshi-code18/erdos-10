// bb.c: exact minimum over all residue classes n of the complete-residue survival fraction of k-tuples
// (a_1..a_k) mod Lambda with q ∤ n - sum 2^{a_i} for every q in S, by branch and bound (max coverage).
// Requires ord_q(2) | Lambda for all q. Tuples are ordered, k = 2 or 3, Lambda^k <= ~1e8.
// Run: ./bb k Lambda q1 q2 ...   (primes sorted by increasing q recommended)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
static int RLIM=6; static pthread_mutex_t mu=PTHREAD_MUTEX_INITIALIZER;
typedef unsigned __int128 u128;
static int K, NS; static uint64_t LAM, NT_; static uint64_t Q[64], D[64];
static uint64_t W; // words per bitset
// per prime: list of distinct values v and for each the bitset of tuples t with s_q(t) = v
typedef struct { int nv; uint64_t *val; uint64_t **bits; uint64_t *cnt; uint64_t maxcnt; } PR;
static PR P[64];
static volatile uint64_t best = ~0ULL; static int bestr_set=0; static uint64_t bestv[64];
static volatile long long nodes=0; static uint64_t DEF_SUM=0, DEFQ[64]; static int NDEF=0;
static int cmpu(const void*a,const void*b){ uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b; return x<y?-1:x>y; }
static inline uint64_t popc(const uint64_t *a){ uint64_t s=0; for(uint64_t i=0;i<W;i++) s+=__builtin_popcountll(a[i]); return s; }
static uint64_t suffix_max[65];
static uint64_t restricted_bound(int lvl, uint64_t *alive){
  uint64_t tot=0;
  for (int j=lvl;j<NS;j++){
    if (j >= lvl + RLIM){ tot += P[j].maxcnt; continue; }
    uint64_t mx=0; PR *pr=&P[j];
    for (int v=0; v<pr->nv; v++){ uint64_t s=0; uint64_t *b=pr->bits[v]; for(uint64_t i=0;i<W;i++) s+=__builtin_popcountll(b[i]&alive[i]); if(s>mx) mx=s; if (mx==pr->maxcnt) break; }
    tot += mx;
  }
  return tot;
}
static void dfs(int lvl, uint64_t *alive, uint64_t nalive, uint64_t *curv){
  __atomic_fetch_add(&nodes,1,__ATOMIC_RELAXED);
  if (lvl == NS){ pthread_mutex_lock(&mu); if (nalive < best){ best = nalive; memcpy(bestv, curv, 64*8); bestr_set=1; } pthread_mutex_unlock(&mu); return; }
  if (nalive > suffix_max[lvl] && nalive - suffix_max[lvl] >= best) return;
  { uint64_t rb = restricted_bound(lvl, alive); if (nalive > rb && nalive - rb >= best) return; }
  PR *pr = &P[lvl];
  // candidate residues: values sorted by killed-among-alive (compute)
  uint64_t *kill = malloc(sizeof(uint64_t)*pr->nv); int *ord = malloc(sizeof(int)*pr->nv);
  for (int v=0; v<pr->nv; v++){ uint64_t s=0; uint64_t *b=pr->bits[v]; for(uint64_t i=0;i<W;i++) s+=__builtin_popcountll(b[i]&alive[i]); kill[v]=s; ord[v]=v; }
  // sort ord by kill desc (insertion sort fine for small nv; use qsort-like simple)
  for (int i=1;i<pr->nv;i++){ int x=ord[i]; int j=i-1; while(j>=0 && kill[ord[j]]<kill[x]){ ord[j+1]=ord[j]; j--; } ord[j+1]=x; }
  uint64_t *na = malloc(W*8);
  // option: residue not among values (kills nothing) is dominated by any value with kill >= 0; values cover all useful cases
  for (int ii=0; ii<pr->nv; ii++){
    int v = ord[ii];
    uint64_t nn = nalive - kill[v];
    if (nn - (nn > suffix_max[lvl+1] ? suffix_max[lvl+1] : nn) >= best && nn > suffix_max[lvl+1]) { if (nn - suffix_max[lvl+1] >= best) continue; }
    uint64_t *b=pr->bits[v]; for(uint64_t i=0;i<W;i++) na[i]=alive[i]&~b[i];
    curv[lvl]=pr->val[v];
    dfs(lvl+1, na, nn, curv);
    if (kill[v]==0) break; // remaining values kill nothing either
  }
  free(na); free(kill); free(ord);
}
struct targ2 { int v0, v1, v2; uint64_t *alive; };
void *runner(void *x){
  struct targ2 *t = x; uint64_t curv[64];
  uint64_t *a = malloc(W*8); uint64_t n=0;
  for (uint64_t i=0;i<W;i++){ a[i] = t->alive[i] & ~P[0].bits[t->v0][i]; if (NS>1) a[i] &= ~P[1].bits[t->v1][i]; if (NS>2) a[i] &= ~P[2].bits[t->v2][i]; n += __builtin_popcountll(a[i]); }
  curv[0]=P[0].val[t->v0]; if (NS>1) curv[1]=P[1].val[t->v1]; if (NS>2) curv[2]=P[2].val[t->v2];
  dfs(NS>2?3:(NS>1?2:1), a, n, curv); free(a); return 0;
}
int main(int argc, char **argv){
  K=atoi(argv[1]); LAM=strtoull(argv[2],0,10); NS=argc-3;
  uint64_t NT = 1; for(int i=0;i<K;i++) NT*=LAM; NT_=NT; W=(NT+63)/64;
  for (int i=0;i<NS;i++){
    Q[i]=strtoull(argv[i+3],0,10); uint64_t d=1, x=2%Q[i]; while(x!=1){ x=(uint64_t)((u128)x*2%Q[i]); d++; } D[i]=d;
    if (LAM % d){ fprintf(stderr,"order %llu of %llu does not divide Lambda\n",(unsigned long long)d,(unsigned long long)Q[i]); return 1; }
    uint64_t *p2 = malloc(LAM*8); uint64_t y=1; for(uint64_t a=0;a<LAM;a++){ p2[a]=y; y=(uint64_t)((u128)y*2%Q[i]); }
    // values per tuple
    uint64_t *vt = malloc(NT*8);
    for (uint64_t t=0;t<NT;t++){ uint64_t tt=t, s=0; for(int j=0;j<K;j++){ s+=p2[tt%LAM]; tt/=LAM; } vt[t]=s%Q[i]; }
    // distinct values: sort copy
    uint64_t *sv = malloc(NT*8); memcpy(sv, vt, NT*8);
    qsort(sv, NT, 8, cmpu);
    int nv=0; for (uint64_t t=0;t<NT;t++) if (t==0 || sv[t]!=sv[t-1]) sv[nv++]=sv[t];
    // keep only the values with largest counts if too many? keep all but cap memory: nv * W * 8 bytes
    if ((double)nv * W * 8 > 1.5e9){ // defer: union bound with exact max kill
      uint64_t mc=0, run=1; for (uint64_t t=1;t<=NT;t++){ if (t<NT && sv[t]==sv[t-1]) run++; else { if(run>mc) mc=run; run=1; } }
      // sv is sorted with duplicates removed already? (no: dedup happened above) -> recompute from vt
      qsort(vt, NT, 8, cmpu); mc=0; run=1; for (uint64_t t=1;t<=NT;t++){ if (t<NT && vt[t]==vt[t-1]) run++; else { if(run>mc) mc=run; run=1; } }
      DEF_SUM += mc; DEFQ[NDEF++]=Q[i];
      fprintf(stderr,"q=%llu ord=%llu deferred (values=%d), maxkill=%.6f\n",(unsigned long long)Q[i],(unsigned long long)d,nv,(double)mc/NT);
      free(p2); free(vt); free(sv); i--; NS--; for(int j=i+1;j<NS;j++){} memmove(&argv[i+4], &argv[i+5], sizeof(char*)*(NS-i-1+1)); continue; }
    P[i].nv=nv; P[i].val=malloc(nv*8); P[i].bits=malloc(nv*sizeof(uint64_t*)); P[i].cnt=calloc(nv,8);
    for (int v=0; v<nv; v++){ P[i].val[v]=sv[v]; P[i].bits[v]=calloc(W,8); }
    for (uint64_t t=0;t<NT;t++){ // binary search value index
      int lo=0, hi=nv-1; while(lo<hi){ int m=(lo+hi)/2; if (sv[m]<vt[t]) lo=m+1; else hi=m; }
      P[i].bits[lo][t>>6] |= 1ULL<<(t&63); P[i].cnt[lo]++;
    }
    P[i].maxcnt=0; for(int v=0;v<nv;v++) if(P[i].cnt[v]>P[i].maxcnt) P[i].maxcnt=P[i].cnt[v];
    free(p2); free(vt); free(sv);
    fprintf(stderr,"q=%llu ord=%llu values=%d maxkill=%.5f\n",(unsigned long long)Q[i],(unsigned long long)d,nv,(double)P[i].maxcnt/NT);
  }
  suffix_max[NS]=0; for (int i=NS-1;i>=0;i--) suffix_max[i]=suffix_max[i+1]+P[i].maxcnt;
  uint64_t *alive = malloc(W*8); for(uint64_t i=0;i<W;i++) alive[i]=~0ULL; if (NT%64) alive[W-1] = (1ULL<<(NT%64))-1;
  // greedy incumbent first (single thread), then parallel over first-level values
  { uint64_t cv[64]; RLIM=0; /* quick */ }
  typedef struct { int v; } J; 
  int nv0 = P[0].nv, nv1 = NS>1 ? P[1].nv : 1, nv2 = NS>2 ? P[2].nv : 1;
  int nj = nv0*nv1*nv2; pthread_t *th = malloc(sizeof(pthread_t)*nj);
  struct targ2 *ta = malloc(sizeof(*ta)*nj);
  void *runner(void *x);
  RLIM = getenv("RLIM") ? atoi(getenv("RLIM")) : 6;
  for (int a0=0;a0<nv0;a0++) for (int a1=0;a1<nv1;a1++) for (int a2=0;a2<nv2;a2++){ int t=(a0*nv1+a1)*nv2+a2; ta[t].v0=a0; ta[t].v1=a1; ta[t].v2=a2; ta[t].alive=alive; pthread_create(&th[t],0,runner,&ta[t]); }
  for (int t=0;t<nj;t++) pthread_join(th[t],0);
  double norm=1; for(int i=0;i<NS;i++) norm/= (1-1.0/Q[i]); for(int i=0;i<NDEF;i++) norm/=(1-1.0/DEFQ[i]);
  if (NDEF) printf("deferred %d primes, union-bound kill %.6f: survival >= %.6f, normalized sigma_min >= %.6f\n", NDEF, (double)DEF_SUM/NT, ((double)best-DEF_SUM)/NT, ((double)best-DEF_SUM)/NT*norm);
  printf("k=%d Lambda=%llu primes=%d nodes=%lld  min survival=%llu/%llu=%.6f  normalized sigma_min=%.6f\n", K,(unsigned long long)LAM, NS, nodes,
    (unsigned long long)best,(unsigned long long)NT,(double)best/NT,(double)best/NT*norm);
  printf("argmin residues:"); for(int i=0;i<NS;i++) printf(" %llu mod %llu",(unsigned long long)bestv[i],(unsigned long long)Q[i]); printf("\n");
  return 0;
}

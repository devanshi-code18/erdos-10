// cov.c — adversarial covering of K-subsets of [0,H) by one residue class per prime.
// Usage: cov K H primes.txt mode sweeps seed [resid_in] > out
//   primes.txt: one prime per line (odd, < 2^40)
//   mode 0: random residues (seeded), report uncovered
//   mode 1: coordinate ascent from random start (seeded), `sweeps` passes, report uncovered + write residues to resid.out
//   mode 2: evaluate residues read from resid_in (one per line, same order as primes)
// Element = K-subset {a1<...<aK} of [0,H) (distinct exponents); value s = sum 2^{ai}.
// Coverage count per element stored as uint16 (saturating safe for <= 65535 primes).
// Tie-break in ascent: smallest residue among those with maximal count of currently-uncovered elements.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned long long u64;
static int K,H; static size_t NEL;
static size_t binom(int n,int k){ if(k<0||k>n) return 0; size_t r=1; for(int i=1;i<=k;i++){ r=r*(n-k+i)/i; } return r; }
static u64 *pw; // pw[a] = 2^a mod q (current prime)
static u64 Q;
// iterate all K-subsets lexicographically; callback via macro-like function pointer on (index, residue)
typedef void (*cb_t)(size_t idx, u64 r, void*ctx);
static void iterate(cb_t cb, void*ctx){
  int a[8]; u64 ps[9]; size_t idx=0;
  // recursive-free nested loop for general K using stack
  int lvl=0; a[0]=-1; ps[0]=0;
  while(lvl>=0){
    a[lvl]++;
    int maxv = H-(K-lvl);
    if(a[lvl]>maxv){ lvl--; continue; }
    ps[lvl+1]=ps[lvl]+pw[a[lvl]]; if(ps[lvl+1]>=Q) ps[lvl+1]-=Q;
    if(lvl==K-1){ cb(idx++, ps[K], ctx); }
    else { a[lvl+1]=a[lvl]; lvl++; }
  }
}
static uint16_t *cnt; static u64 *hist; static u64 curbeta; static u64 *buf; static size_t nbuf; static int bigmode;
static int cmpu(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b;return x<y?-1:x>y;}
static void cb_add(size_t i,u64 r,void*c){ if(r==curbeta) cnt[i]++; }
static void cb_dec(size_t i,u64 r,void*c){ if(r==curbeta) cnt[i]--; }
static void cb_remove_hist(size_t i,u64 r,void*c){ if(r==curbeta) cnt[i]--; if(cnt[i]==0){ if(bigmode) buf[nbuf++]=r; else hist[r]++; } }
static void setprime(u64 q){ Q=q; pw[0]=1%q; for(int i=1;i<H;i++){ pw[i]=(pw[i-1]*2)%q; } }
static u64 rng_state;
static u64 rnd(){ rng_state^=rng_state<<13; rng_state^=rng_state>>7; rng_state^=rng_state<<17; return rng_state; }
int main(int argc,char**argv){
  if(argc<7){fprintf(stderr,"usage\n");return 1;}
  K=atoi(argv[1]); H=atoi(argv[2]); const char*pf=argv[3]; int mode=atoi(argv[4]); int sweeps=atoi(argv[5]); rng_state=strtoull(argv[6],0,10)*2654435761ULL+88172645463325252ULL;
  FILE*f=fopen(pf,"r"); u64 *P=malloc(sizeof(u64)*100000); int np=0; while(fscanf(f,"%llu",&P[np])==1) np++; fclose(f);
  NEL=binom(H,K); pw=malloc(sizeof(u64)*H); cnt=calloc(NEL,sizeof(uint16_t));
  u64 *beta=malloc(sizeof(u64)*np);
  if(mode==2){ FILE*g=fopen(argv[7],"r"); for(int i=0;i<np;i++) if(fscanf(g,"%llu",&beta[i])!=1){fprintf(stderr,"bad resid\n");return 1;} fclose(g); }
  else for(int i=0;i<np;i++) beta[i]=rnd()%P[i];
  for(int i=0;i<np;i++){ setprime(P[i]); curbeta=beta[i]; iterate(cb_add,0); }
  size_t unc0=0; for(size_t i=0;i<NEL;i++) if(!cnt[i]) unc0++;
  int rounds = (mode==3 && argc>7)? atoi(argv[7]) : 0;
  if(mode==1||mode==3){
    u64 LIM=(1ULL<<26); hist=malloc(sizeof(u64)*LIM); buf=malloc(sizeof(u64)*NEL);
    for(int s=0;s<sweeps;s++){
      for(int i=0;i<np;i++){
        setprime(P[i]); bigmode=(P[i]>=LIM); nbuf=0; if(!bigmode) memset(hist,0,sizeof(u64)*P[i]); curbeta=beta[i]; iterate(cb_remove_hist,0);
        u64 best=0;
        if(!bigmode){ for(u64 r=1;r<P[i];r++) if(hist[r]>hist[best]) best=r; }
        else { qsort(buf,nbuf,sizeof(u64),cmpu); size_t bc=0; best=0; size_t j=0; while(j<nbuf){ size_t k=j; while(k<nbuf&&buf[k]==buf[j]) k++; if(k-j>bc){bc=k-j;best=buf[j];} j=k; } }
        beta[i]=best; curbeta=best; iterate(cb_add,0);
      }
      size_t u=0; for(size_t j=0;j<NEL;j++) if(!cnt[j]) u++;
      fprintf(stderr,"sweep %d uncovered %zu\n",s,u);
    }
    if(mode==3){
      size_t bestu=0; for(size_t j=0;j<NEL;j++) if(!cnt[j]) bestu++;
      u64 *bb=malloc(sizeof(u64)*np); memcpy(bb,beta,sizeof(u64)*np);
      for(int rd=0;rd<rounds;rd++){
        // perturb: reassign ~25% of residues randomly (update counts)
        for(int i=0;i<np;i++) if(rnd()%4==0){ setprime(P[i]); curbeta=beta[i];
            // remove old
            nbuf=0; bigmode=1; // use remove without hist: emulate by decrement pass
            iterate(cb_dec,0); beta[i]=rnd()%P[i]; curbeta=beta[i]; iterate(cb_add,0); }
        for(int s2=0;s2<2;s2++) for(int i=0;i<np;i++){
          setprime(P[i]); bigmode=(P[i]>=LIM); nbuf=0; if(!bigmode) memset(hist,0,sizeof(u64)*P[i]); curbeta=beta[i]; iterate(cb_remove_hist,0);
          u64 best=0;
          if(!bigmode){ for(u64 r=1;r<P[i];r++) if(hist[r]>hist[best]) best=r; }
          else { qsort(buf,nbuf,sizeof(u64),cmpu); size_t bc=0; best=0; size_t j=0; while(j<nbuf){ size_t k=j; while(k<nbuf&&buf[k]==buf[j]) k++; if(k-j>bc){bc=k-j;best=buf[j];} j=k; } }
          beta[i]=best; curbeta=best; iterate(cb_add,0);
        }
        size_t u=0; for(size_t j=0;j<NEL;j++) if(!cnt[j]) u++;
        if(u<bestu){ bestu=u; memcpy(bb,beta,sizeof(u64)*np); }
        else { // revert to best: rebuild counts
          memset(cnt,0,sizeof(uint16_t)*NEL); memcpy(beta,bb,sizeof(u64)*np);
          for(int i=0;i<np;i++){ setprime(P[i]); curbeta=beta[i]; iterate(cb_add,0); } }
        fprintf(stderr,"round %d best %zu\n",rd,bestu);
      }
    }
    FILE*o=fopen("resid.out","w"); for(int i=0;i<np;i++) fprintf(o,"%llu\n",beta[i]); fclose(o);
  }
  size_t unc=0; for(size_t i=0;i<NEL;i++) if(!cnt[i]) unc++;
  double bits=0; for(int i=0;i<np;i++){ double x=(double)P[i]; bits+=__builtin_log2(x); }
  printf("K=%d H=%d np=%d bits=%.1f (%.2fH) N=%zu uncovered_start=%zu (%.5f) uncovered_final=%zu (%.5f)\n",K,H,np,bits,bits/H,NEL,unc0,(double)unc0/NEL,unc,(double)unc/NEL);
  return 0;
}

// model4.c: Cramér model M(Q) with "virtual n" (residues mod Q + real magnitude), budget 2, odd n,
// stratified by the Fermat level r = max{r : 2^{2^r}-1 | n}. Works for any L (no big integers).
// Q = odd primes <= Y, plus primes q <= QX with ord_q(2) <= DX, plus listed Fermat-number factors.
// Expected count of odd n in [2^L, 2^{L+1}) with no budget-2 witness:
//   E(L) = 2^{L-1} * sum_r w_r * mean_r(Pfail),  w_r = density of level exactly r among odd n.
// Build: python3 -m ziglang cc -O3 -march=native -pthread model4.c -o model4 -lm
// Run: ./model4 Lmin Lmax Lstep S threads Y DX QX
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <pthread.h>
typedef unsigned __int128 u128;
#define MAXQ 20000
static uint64_t Q[MAXQ]; static int NQ; static uint64_t *P2[MAXQ]; static double CY; static int LMAXG;
static int level_of[MAXQ]; // r such that q | F_{r-1} (q | 2^{2^r}-1 minimal), else -1
static int L, NT, KB=2; static uint64_t S;
static uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m){ return (uint64_t)((u128)a*b % m); }
static uint64_t ordq(uint64_t q, uint64_t lim){ uint64_t x=2%q; for(uint64_t d=1; d<=lim; d++){ if(x==1) return d; x=mulmod(x,2,q);} return 0; }
static uint64_t rng(uint64_t *s){ *s^=*s<<13; *s^=*s>>7; *s^=*s<<17; return *s; }
typedef struct { int id, r; double sum; } T;
static void *thr(void *v){
  T *a=v; int r=a->r; uint64_t s=0x9E3779B97F4A7C15ULL*(a->id+1) + 1315423911ULL*(r+3) + L; for(int i=0;i<20;i++) rng(&s);
  uint64_t *nr = malloc(NQ*8);
  for (uint64_t it=a->id; it<S; it+=NT){
    for (int i=0;i<NQ;i++){
      if (level_of[i] >= 1 && level_of[i] <= r) nr[i]=0;
      else { do { nr[i] = rng(&s) % Q[i]; } while (level_of[i] == r+1 && r+1 <= 5 && nr[i]==0 && Q[i] < 70000); }
    }
    double u = 1.0 + (rng(&s)>>11)*0x1.0p-53; double nreal = ldexp(u, L);
    double lf = 0; int dead = 0;
    // candidates: m=0, 2^x (1<=x<=L), 2^x+2^y (1<=x<y<=L)
    for (int x=0; x<=L && !dead; x++){
      if (KB==1 && x>0) break;
      for (int y=(x==0?0:x+1); y<=L && !dead; y++){
        // x==0 && y==0: m=0 ; x==0,y>0 : single 2^y ; x>0: pair (x,y)
        double mreal = (x==0 ? (y==0 ? 0 : ldexp(1.0,y)) : ldexp(1.0,x)+ldexp(1.0,y));
        if (mreal + 3 > nreal) { if (x>0 || y>0) break; else continue; }
        int rough = 1;
        for (int i=0;i<NQ;i++){
          uint64_t q=Q[i], mm;
          if (x==0) mm = (y==0) ? 0 : P2[i][y];
          else mm = (P2[i][x] + P2[i][y]) % q;
          if (nr[i] == mm){ rough=0; break; }
        }
        if (!rough) continue;
        double p = 2*CY/log(nreal - mreal); if (p >= 1){ dead=1; break; }
        lf += log1p(-p);
      }
    }
    a->sum += dead ? 0 : exp(lf);
  }
  free(nr); return 0;
}
int main(int c, char **v){
  int Lmin=atoi(v[1]), Lmax=atoi(v[2]), Lstep=atoi(v[3]); S=strtoull(v[4],0,10); NT=atoi(v[5]);
  int Y=atoi(v[6]); int DX=atoi(v[7]); uint64_t QX=strtoull(v[8],0,10);
  LMAXG = Lmax; if (getenv("KB")) KB = atoi(getenv("KB"));
  // primes up to max(Y, QX) by simple sieve (QX <= 2e8)
  uint64_t lim = QX > (uint64_t)Y ? QX : (uint64_t)Y;
  char *comp = calloc(lim+1,1);
  for (uint64_t i=3;i*i<=lim;i+=2) if(!comp[i]) for(uint64_t j=i*i;j<=lim;j+=2*i) comp[j]=1;
  NQ=0; CY=1;
  for (uint64_t q=3;q<=lim;q+=2){ if (comp[q]) continue;
    int take = (q <= (uint64_t)Y);
    if (!take){ if ((q-1) % 2) continue; uint64_t o = ordq(q, DX); take = (o>0); }
    if (take && NQ<MAXQ){ Q[NQ++]=q; }
  }
  uint64_t big[] = {67280421310721ULL, 59649589127497217ULL, 1238926361552897ULL};
  for (int i=0;i<3;i++) Q[NQ++]=big[i];
  for (int i=0;i<NQ;i++){
    CY /= (1 - 1.0/(double)Q[i]);
    P2[i] = malloc((Lmax+2)*8); uint64_t x=1; for(int a2=0;a2<=Lmax+1;a2++){ P2[i][a2]=x; x=mulmod(x,2,Q[i]); }
    level_of[i] = -1;
    for (int rr=1; rr<=6; rr++){ // q | 2^{2^rr}-1 ?
      uint64_t e = 1ULL<<rr; // compute 2^(2^rr) mod q
      uint64_t y=2%Q[i]; for(int t=0;t<rr;t++) y=mulmod(y,y,Q[i]);
      if (y==1){ level_of[i]=rr; break; }
      (void)e;
    }
  }
  fprintf(stderr,"|Q|=%d C=%.4f\n", NQ, CY);
  // level densities among odd n: M_r = 2^{2^r}-1 ; w_r = 1/M_r - 1/M_{r+1}, r=0..5 (r=6 lumped into 5's tail)
  double M[8]; for(int r=0;r<=6;r++) M[r] = ldexp(1.0, 1<<r) - 1; // M_0 = 1
  printf("# L  E_total  [per-level contributions r=0..5]   (log2 E)\n");
  for (L=Lmin; L<=Lmax; L+=Lstep){
    double E=0, contrib[7];
    for (int r=0;r<=5;r++){
      double w = 1.0/M[r] - 1.0/M[r+1];
      pthread_t th[512]; T ta[512];
      for(int i=0;i<NT;i++){ ta[i].id=i; ta[i].r=r; ta[i].sum=0; pthread_create(&th[i],0,thr,&ta[i]); }
      double sm=0; for(int i=0;i<NT;i++){ pthread_join(th[i],0); sm+=ta[i].sum; }
      contrib[r] = ldexp(1.0, L-1) * w * sm / S; E += contrib[r];
    }
    printf("%d %.4g ", L, E); for(int r=0;r<=5;r++) printf(" %.3g", contrib[r]); printf("  (%.2f)\n", log2(E)); fflush(stdout);
  }
  return 0;
}

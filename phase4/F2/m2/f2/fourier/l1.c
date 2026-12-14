// Fourier L1 norms of digit weights on Z/2^L.
// mode 0: tilted product measure, bit=1 w.p. q:  mu^(t)=prod_j ((1-q)+q e(2^j t/N));  prints log2(sum_t |mu^(t)|)/L
// mode 1: cylinder with prescribed set T = every k-th bit (density 1/k) -> normalized |C^(t)|/|C| = prod_{j notin T} |cos(pi 2^j t/N)|
// mode 2: cylinder with prescribed top block of r bits (short interval) for comparison
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
int main(int argc,char**argv){
  int mode=atoi(argv[1]); int L=atoi(argv[2]); double par=atof(argv[3]);
  long N=1L<<L; double s=0;
  for(long t=0;t<N;t++){
    double prod=1;
    for(int j=0;j<L;j++){
      double ang=2*M_PI*(double)((t<<j)&(N-1))/(double)N;
      if(mode==0){ double complex w=(1-par)+par*cexp(I*ang); prod*=cabs(w);}
      else if(mode==1){ int k=(int)par; if(j%k!=k-1) prod*=fabs(cos(ang/2)); }
      else { int r=(int)par; if(j<L-r) prod*=fabs(cos(ang/2)); }
    }
    s+=prod;
  }
  printf("mode=%d L=%d par=%g  sumL1=%.6g  log2/L=%.5f\n",mode,L,par,s,log2(s)/L);
  return 0;
}

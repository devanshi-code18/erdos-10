#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(){ long N=100000000; char *c=calloc(N+1,1); double S=0; double worst=0; long wx=0; long nextck=100;
 for(long i=2;i<=N;i++){ if(!c[i]){ if(i<=N/i) for(long j=i*i;j<=N;j+=i) c[j]=1; if(i>=3) S+=1.0/log((double)i);} 
   if(i>=100){ double r=S/(2.0*i/(log((double)i)*log((double)i))); if(r>worst){worst=r;wx=i;} } }
 printf("max over 100<=x<=1e8 of sum_{3<=p<=x} 1/ln p / (2x/ln^2 x) = %.4f at x=%ld\n",worst,wx); return 0;}

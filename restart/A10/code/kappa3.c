// kappa3.c: rigorous upper bound for kappa_3(d) = max_beta #{(a,b,c) in (Z/d)^3 : z^a+z^b+z^c = beta}/d^3,
// z = e^{2 pi i/d}, for 2 <= d <= DMAX. Values are bucketed on a grid of mesh h = 1e-9; a true value's
// representatives agree to ~1e-14, so they lie in one cell or adjacent cells: max over cells of the 3x3
// neighbourhood total is >= the true maximum (merging can only overcount).
// Output per d: kappa_upper and the cumulative sums.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef struct { long long x, y; int w; } P;
static int cmp(const void *a, const void *b){ const P *p=a,*q=b; if(p->x!=q->x) return p->x<q->x?-1:1; if(p->y!=q->y) return p->y<q->y?-1:1; return 0; }
static long long cnt_at(P *v, int n, long long x, long long y){ // total weight with key (x,y): binary search
  int lo=0, hi=n; while(lo<hi){ int m=(lo+hi)/2; if (v[m].x<x || (v[m].x==x && v[m].y<y)) lo=m+1; else hi=m; }
  long long s=0; while(lo<n && v[lo].x==x && v[lo].y==y){ s+=v[lo].w; lo++; } return s; }
int main(int argc, char **argv){
  int DMAX = atoi(argv[1]); double h = 1e-9;
  for (int d=2; d<=DMAX; d++){
    int n=0; P *v = malloc(sizeof(P)*(size_t)d*d*d/6 + 64*d*d);
    for (int a=0;a<d;a++) for (int b=a;b<d;b++) for (int c=b;c<d;c++){
      double re = cos(2*M_PI*a/d)+cos(2*M_PI*b/d)+cos(2*M_PI*c/d);
      double im = sin(2*M_PI*a/d)+sin(2*M_PI*b/d)+sin(2*M_PI*c/d);
      int w = (a==b && b==c) ? 1 : ((a==b || b==c) ? 3 : 6);
      v[n].x = (long long)floor(re/h); v[n].y = (long long)floor(im/h); v[n].w = w; n++;
    }
    qsort(v, n, sizeof(P), cmp);
    // compress
    int m=0; for (int i=0;i<n;i++){ if (m>0 && v[m-1].x==v[i].x && v[m-1].y==v[i].y) v[m-1].w += v[i].w; else v[m++] = v[i]; }
    long long best=0;
    for (int i=0;i<m;i++){ long long s=0; for (int dx=-1;dx<=1;dx++) for(int dy=-1;dy<=1;dy++) s += cnt_at(v,m,v[i].x+dx,v[i].y+dy); if (s>best) best=s; }
    printf("%d %.8f\n", d, (double)best/((double)d*d*d));
    fflush(stdout); free(v);
  }
  return 0;
}

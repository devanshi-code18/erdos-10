// conv.c — exact R-fold convolution of the uniform measure on H = <2> mod p (counts of ordered tuples).
// usage: conv p d  -> prints, for R = 1..8: R max_count argmax n_argmax count_at_0 support max_nonzero_residue
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned long long u64;
int main(int argc, char **argv) {
  u64 p = strtoull(argv[1], 0, 10); int d = atoi(argv[2]); int Rmax = argc > 3 ? atoi(argv[3]) : 8;
  u64 *H = malloc(sizeof(u64) * d); H[0] = 1 % p;
  for (int j = 1; j < d; j++) H[j] = (H[j - 1] * 2) % p;
  if ((H[d - 1] * 2) % p != 1) { fprintf(stderr, "order mismatch\n"); return 1; }
  u64 *cur = calloc(p, 8), *nxt = calloc(p, 8);
  cur[0] = 1;  // R = 0
  for (int R = 1; R <= Rmax; R++) {
    memset(nxt, 0, 8 * p);
    for (int j = 0; j < d; j++) {
      u64 h = H[j];
      // nxt[x+h mod p] += cur[x]
      u64 split = p - h;  // x < split -> x+h < p
      for (u64 x = 0; x < split; x++) nxt[x + h] += cur[x];
      for (u64 x = split; x < p; x++) nxt[x + h - p] += cur[x];
    }
    u64 *t = cur; cur = nxt; nxt = t;
    u64 mx = 0, am = 0, nam = 0, sup = 0, mxnz = 0; unsigned __int128 ss = 0;
    for (u64 x = 0; x < p; x++) {
      u64 v = cur[x];
      if (v) sup++; ss += (unsigned __int128)v * v;
      if (v > mx) { mx = v; am = x; nam = 1; } else if (v == mx && v) nam++;
      if (x && v > mxnz) mxnz = v;
    }
    char buf[64]; int bl=0; unsigned __int128 t2=ss; char tmp[64]; if(!t2){tmp[bl++]='0';} while(t2){tmp[bl++]='0'+(int)(t2%10); t2/=10;} for(int i=0;i<bl;i++) buf[i]=tmp[bl-1-i]; buf[bl]=0;
    printf("%llu %d %d %llu %llu %llu %llu %llu %llu %s\n", p, d, R, mx, am, nam, cur[0], sup, mxnz, buf);
  }
  return 0;
}

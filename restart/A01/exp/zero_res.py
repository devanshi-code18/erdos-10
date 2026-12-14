# Zero-residue covering at budget 3 (normalized): fraction of 0<u<v<T with gcd(1+2^u+2^v, 2^T-1)=1.
# Contrast budget 2: fraction of 0<t<T with gcd(1+2^t, 2^T-1)=1.
import sys, math
from math import gcd
def run(T):
    M=(1<<T)-1
    p=[1<<i for i in range(T)]
    unc3=0; tot3=0
    for u in range(1,T):
        base=1+p[u]
        for v in range(u+1,T):
            tot3+=1
            if gcd(base+p[v],M)==1: unc3+=1
    unc2=sum(1 for t in range(1,T) if gcd(1+p[t],M)==1)
    return unc3,tot3,unc2,T-1
for T in map(int,sys.argv[1:]):
    a,b,c,d=run(T)
    print(T, f"k3_uncovered={a}/{b}={a/b:.4f}", f"k2_uncovered={c}/{d}={c/d:.4f}", flush=True)

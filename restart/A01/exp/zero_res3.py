# fraction of normalized 4-term sums 1+2^u+2^v+2^w (0<u<v<w<T) coprime to 2^T-1  (budget-4 zero-residue / Mersenne targets with 3 cleared bits)
import sys
from math import gcd
for T in map(int,sys.argv[1:]):
    M=(1<<T)-1; p=[1<<i for i in range(T)]; unc=tot=0
    for u in range(1,T):
        for v in range(u+1,T):
            b=1+p[u]+p[v]
            for w in range(v+1,T):
                tot+=1
                if gcd(b+p[w],M)==1: unc+=1
    print(T, unc, tot, round(unc/tot,4), flush=True)

# Search for a covering of Z/L by residue classes r mod e, e | L, e>1, using modulus e at most
# N(e) = phi(e)/ord_e(2) times (one class per irreducible factor of Phi_e(t) over F_2).
import sys, random
import numpy as np
from sympy import divisors, totient, n_order
m=int(sys.argv[1]); trials=int(sys.argv[2]) if len(sys.argv)>2 else 20
L=2**m-1
mods=[(e,int(totient(e)//n_order(2,e))) for e in divisors(L) if e>1]
best=None
for tr in range(trials):
    rng=random.Random(tr)
    U=np.ones(L,dtype=bool)
    left={e:N for e,N in mods}
    chosen=[]
    while U.any():
        bestgain=0;bestc=None
        for e,N in mods:
            if left[e]==0: continue
            cnt=U.reshape(L//e,e).sum(axis=0)
            mx=cnt.max()
            # gain normalized: prefer absolute coverage; random tie-break
            if mx>bestgain or (mx==bestgain and rng.random()<0.3):
                bestgain=mx; r=int(rng.choice(np.flatnonzero(cnt==mx))); bestc=(e,r)
        if bestc is None or bestgain==0: break
        e,r=bestc; left[e]-=1; chosen.append(bestc)
        U.reshape(L//e,e)[:,r]=False
    unc=int(U.sum())
    if best is None or unc<best[0]: best=(unc,chosen)
    print("trial",tr,"uncovered",unc,"classes",len(chosen),flush=True)
    if unc==0: break
print("BEST uncovered",best[0])
if best[0]==0: print("COVER",sorted(best[1]))

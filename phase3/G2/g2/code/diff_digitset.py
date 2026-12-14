# diff(S') = (1/M) log2( sum_{a<2^M} |hat 1_{S'}(a/2^M)| / |S'| ) for S' = {s<2^M : wt(s) <= uM}
import numpy as np, math, sys
def popcounts(M):
    s=np.arange(2**M,dtype=np.int64); c=np.zeros(2**M,dtype=np.int64)
    for i in range(M): c+= (s>>i)&1
    return c
H=lambda u: 0 if u<=0 or u>=1 else -u*math.log2(u)-(1-u)*math.log2(1-u)
for M in [12,14,16,18,20,22]:
    pc=popcounts(M)
    out=[]
    for u in [0.1,0.2,0.25,0.3,0.4]:
        ind=(pc<=u*M).astype(float)
        F=np.fft.fft(ind)
        l1=np.abs(F).sum(); mass=ind.sum()
        diff=math.log2(l1/mass)/M
        out.append((u, round(diff,4), round(1-diff,4), round(H(u),4)))
    print(M,out,flush=True)

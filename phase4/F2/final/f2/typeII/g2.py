# 2-adic correlation after van der Corput: G2(u) = E_{y odd mod 2^lam} w(y) w(u y mod 2^lam) / (E w)^2, u odd unit.
# Mauduit-Rivat need E_u |G2(u) - 1| -> 0 (as for unimodular g); for tilts it stays Theta(1).
import random, math
from multiprocessing import Pool
def one(args):
    lam,q,u=args; z=q/(1-q); mod=1<<lam
    S=0.0; S1=0.0
    for y in range(1,mod,2):
        a=z**(y.bit_count()); b=z**(((u*y)%mod).bit_count()); S+=a*b; S1+=a
    n=mod//2
    return S*n/(S1*S1)
if __name__=='__main__':
    random.seed(3); jobs=[]
    for lam in (12,16):
        for q in (0.5,0.4,0.3,0.24):
            for t in range(160): jobs.append((lam,q,random.randrange(1,1<<lam,2)))
    with Pool(160) as P: res=P.map(one,jobs)
    agg={}
    for (lam,q,u),g in zip(jobs,res): agg.setdefault((lam,q),[]).append(g)
    for (lam,q),v in sorted(agg.items()):
        print(f"lam={lam} q={q}: E_u|G2-1|={sum(abs(x-1) for x in v)/len(v):.4f}  mean G2={sum(v)/len(v):.4f}  max={max(v):.2f}")

# Type I relative error for the tilted digit weight in the class 0 mod d: A(d) = sum_{a != 0 mod d} |w^(a/d)| / w^(0)
# (exact: (#{...weighted in class 0 mod d} - main)/main is bounded by A(d)).  Measure log2 A(d)/L for d ~ 2^{tau L}.
import math, random
from multiprocessing import Pool
def A(args):
    d,L,q=args
    lg=[math.log(abs((1-q)+q*complex(math.cos(2*math.pi*r/d),math.sin(2*math.pi*r/d)))) for r in range(d)]
    tot=0.0
    for a in range(1,d):
        s=0.0; x=a
        for j in range(L):
            s+=lg[x]; x=(2*x)%d
        tot+=math.exp(s)
    return math.log2(tot)/L if tot>0 else -99
if __name__=='__main__':
    random.seed(11); jobs=[]
    for L in (24,32):
        for tau in (0.2,0.3,0.4,0.5,0.6):
            lo=int(2**(tau*L))
            for k in range(10):
                d=random.randrange(lo,2*lo)|1
                for q in (0.5,0.4,0.3,0.24):
                    jobs.append((d,L,q,tau))
    with Pool(150) as P:
        res=P.map(A,[(d,L,q) for d,L,q,tau in jobs])
    agg={}
    for (d,L,q,tau),r in zip(jobs,res): agg.setdefault((q,tau,L),[]).append(r)
    for key in sorted(agg):
        v=agg[key]; print(f"q={key[0]} tau={key[1]} L={key[2]}: mean log2 A/L={sum(v)/len(v):+.4f} worst={max(v):+.4f}   (heuristic tau-(1-r(q)))")

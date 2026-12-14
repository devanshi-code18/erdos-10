# Type I requirement for digit tilts: M(d) = max_{a != 0 mod d} prod_{j<L} |(1-q)+q e(a 2^j/d)|  (normalized Fourier coefficient
# of the tilted digit measure at a/d). Type I equidistribution in APs mod d needs M(d) small; we measure log2 M(d)/L for d ~ 2^{tau L}.
import math, random, sys, json
from multiprocessing import Pool
def M(args):
    d,L,q=args
    best=0.0; bestavg=0.0
    c=[abs((1-q)+q*complex(math.cos(2*math.pi*r/d),math.sin(2*math.pi*r/d))) for r in range(d)]
    lg=[math.log(v) if v>0 else -1e9 for v in c]
    for a in range(1,d):
        s=0.0; x=a
        for j in range(L):
            s+=lg[x]; x=(2*x)%d
            if s < -1e8: break
        if s>best or best==0.0: best=s if best==0.0 else max(best,s)
    return d, best/math.log(2)/L
if __name__=='__main__':
    random.seed(7)
    jobs=[]
    for L in (24,36):
        for tau in (0.15,0.25,0.35,0.45):
            lo=int(2**(tau*L)); 
            for k in range(12):
                d=random.randrange(lo,2*lo)|1
                for q in (0.5,0.4,0.3,0.24):
                    jobs.append((d,L,q,tau))
    with Pool(150) as P:
        res=P.map(M,[(d,L,q) for d,L,q,tau in jobs])
    agg={}
    for (d,L,q,tau),(dd,r) in zip(jobs,res):
        agg.setdefault((L,tau,q),[]).append(r)
    for key in sorted(agg):
        v=agg[key]; print(f"L={key[0]} tau={key[1]} q={key[2]}: mean log2 M/L={sum(v)/len(v):.4f}  worst={max(v):.4f}")

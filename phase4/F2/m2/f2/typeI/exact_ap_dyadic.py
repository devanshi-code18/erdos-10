# DYADIC RANGE [2^(L-1),2^L). Exact Type I relative error for the tilted digit weight in the class 0 mod d:
# R(d) = | d * sum_{m<2^L, d|m} z^{s2(m)} / sum_{m<2^L} z^{s2(m)} - 1 |,  z = q/(1-q).
# Compare the zero crossing of log2 R / L in tau (d ~ 2^{tau L}) with 1 - s(q) (random model) and 1 - r(q) (complete-sum l1 bound).
import math, random, sys
from multiprocessing import Pool
def hist(args):
    d,L=args
    H=[0]*(L+1); top=1<<L; m=((1<<(L-1))+d-1)//d*d
    while m<top:
        H[m.bit_count()]+=1; m+=d
    return d,L,H
if __name__=='__main__':
    random.seed(5); jobs=[]
    for L,taus in ((40,(0.40,0.45,0.5,0.55,0.6,0.65,0.7,0.75,0.8)),(48,(0.55,0.6,0.65,0.7,0.75,0.8))):
        for tau in taus:
            lo=int(2**(tau*L))
            for k in range(12):
                jobs.append((random.randrange(lo,2*lo)|1, L, tau))
    with Pool(160) as P:
        res=P.map(hist,[(d,L) for d,L,t in jobs])
    out={}
    for (d,L,tau),(dd,LL,H) in zip(jobs,res):
        for q in (0.5,0.4,0.3,0.24):
            z=q/(1-q)
            S=sum(H[k]*z**k for k in range(L+1)); T=z*(1+z)**(L-1)
            R=abs(d*S/T-1)
            out.setdefault((q,L,tau),[]).append(math.log2(max(R,1e-300))/L)
    for key in sorted(out):
        v=sorted(out[key]); med=v[len(v)//2]
        q=key[0]; s=math.log2(2*(q*q+(1-q)**2))
        print(f"q={q} L={key[1]} tau={key[2]}: median log2 R/L={med:+.4f}  max={v[-1]:+.4f}   random-model (tau+s-1)/2={(key[2]+s-1)/2:+.4f}")

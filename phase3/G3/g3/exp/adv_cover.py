# Adversarial residues for primes q <= c*H (CRT regime) covering 3-shifts A in E_3(H) (distinct exponents).
# Coordinate ascent (repeat sweeps), compare uncovered fraction with random residues and prod(1-1/q).
import numpy as np, sys, math, itertools
from sympy import primerange
H=int(sys.argv[1]); c=float(sys.argv[2]); sweeps=int(sys.argv[3]); seed=int(sys.argv[4])
rng=np.random.default_rng(seed)
a,b,cc=np.array(list(itertools.combinations(range(H),3))).T
P=[q for q in primerange(3,int(c*H)+1)]
R={q:(pow(2,0,q)*0+ (np.array([pow(2,int(x),q) for x in range(H)],dtype=np.int64))) for q in P}
res={q:(R[q][a]+R[q][b]+R[q][cc])%q for q in P}
N=len(a)
def uncovered(beta):
    cov=np.zeros(N,bool)
    for q in P: cov|=(res[q]==beta[q])
    return (~cov).sum()
# random baseline
rb=np.mean([uncovered({q:int(rng.integers(q)) for q in P}) for _ in range(20)])
beta={q:int(rng.integers(q)) for q in P}
for s in range(sweeps):
    for q in P:
        cov=np.zeros(N,bool)
        for p in P:
            if p!=q: cov|=(res[p]==beta[p])
        free=res[q][~cov]
        cnt=np.bincount(free,minlength=q)
        beta[q]=int(cnt.argmax())
u=uncovered(beta)
pr=np.prod([1-1/q for q in P])
bits=sum(math.log2(q) for q in P)
print(f"H={H} primes<= {c*H:.0f} (#{len(P)}, bits {bits:.0f} = {bits/H:.2f}H) |E3|={N} uncovered: optimized {u} ({u/N:.4f}), random {rb:.0f} ({rb/N:.4f}), prod(1-1/q)={pr:.4f}, gain random/opt={rb/max(u,1):.2f}, opt/H={u/H:.1f}")

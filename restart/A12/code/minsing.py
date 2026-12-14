# Minimal singular series for k-shifts of odd n: sigma_k(y) = min over residues r_q (q<=y odd prime) of
#   E_b [ prod_{q<=y} 1[q !| n-b] * q/(q-1) ],  b = sum of k distinct powers 2^e, 1<=e<Lbox (Monte Carlo sample of b).
# Coordinate descent over residues. k=2 vs k=3. Small sigma => an "engine" (systematic depletion of expected primes).
import numpy as np, sys
from sympy import primerange
k=int(sys.argv[1]); y=int(sys.argv[2]); N=int(sys.argv[3]); Lbox=int(sys.argv[4]); seed=int(sys.argv[5]) if len(sys.argv)>5 else 0
rng=np.random.default_rng(seed)
E=np.sort(np.stack([rng.choice(np.arange(1,Lbox),size=k,replace=False) for _ in range(N)]),axis=1) if N<=200000 else None
if E is None:
    E=rng.integers(1,Lbox,size=(N,k))
    E=E[np.all(np.diff(np.sort(E,axis=1),axis=1)>0,axis=1)]
P=list(primerange(3,y+1))
res={}
for q in P:
    v=np.zeros(len(E),dtype=np.int64)
    for j in range(E.shape[1]): v=(v+np.array([pow(2,int(e),q) for e in range(Lbox)],dtype=np.int64)[E[:,j]])%q
    res[q]=v.astype(np.int32)
r={q:0 for q in P}          # start: n = 0 mod every q (Fermat-engine-like start)
def weights(skip=None):
    w=np.ones(len(E))
    for q in P:
        if q==skip: continue
        w*= (res[q]!=r[q])*(q/(q-1))
    return w
for it in range(4):
    for q in P:
        w=weights(skip=q)
        tot=w.sum(); hit=np.bincount(res[q],weights=w,minlength=q)
        r[q]=int(np.argmax(hit))   # choose residue killing the most weighted mass
    sig=weights().mean()
    print("k=%d y=%d iter %d sigma=%.4f"%(k,y,it,sig),flush=True)
print("residues (first 12):",{q:r[q] for q in P[:12]})

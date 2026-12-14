# Cost-constrained adversarial search: fix residues only for a set of primes with sum log2 q <= B (so the class
# mod prod q contains integers of size 2^L when B <= L - 1); other primes are left random (their average
# effect on sigma is 1).  Greedy by decrease of log(sigma) per bit; reports sigma_L restricted to the chosen primes.
import numpy as np, itertools, math, sys
L=int(sys.argv[1]); Y=int(sys.argv[2]); B=float(sys.argv[3])
P=[p for p in range(3,Y+1) if all(p%d for d in range(2,int(p**0.5)+1))]
T=np.array(list(itertools.combinations(range(1,L),3)))
res={q: np.array([pow(2,int(a),q) for a in range(L)])[T].sum(1)%q for q in P}
alive=np.ones(len(T),bool); chosen={}; cost=0.0; logsig=0.0
while True:
    best=None
    for q in P:
        if q in chosen or cost+math.log2(q)>B: continue
        cnt=np.bincount(res[q][alive],minlength=q); r=int(np.argmax(cnt))
        frac_surv=1-cnt[r]/alive.sum()
        gain=-(math.log(frac_surv)-math.log(1-1/q))   # decrease of log sigma
        eff=gain/math.log2(q)
        if best is None or eff>best[0]: best=(eff,q,r,gain)
    if best is None or best[0]<=0: break
    _,q,r,g=best; chosen[q]=r; cost+=math.log2(q); alive&=(res[q]!=r); logsig-=g
sig=alive.mean()*math.prod(1/(1-1/q) for q in chosen)
print(f"L={L} Y={Y} budget={B} bits: chose {len(chosen)} primes ({cost:.1f} bits): sigma_L = {sig:.4f}; primes {sorted(chosen)[:20]}")

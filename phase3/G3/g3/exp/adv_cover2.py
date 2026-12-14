# Adversarial coordinate ascent with incremental counts; primes q <= Y (all), budget-3 distinct triples.
import numpy as np, sys, math, itertools
from sympy import primerange
H=int(sys.argv[1]); Ys=[int(x) for x in sys.argv[2].split(',')]; sweeps=int(sys.argv[3]); rng=np.random.default_rng(int(sys.argv[4]))
a,b,c=np.array(list(itertools.combinations(range(H),3))).T; N=len(a)
for Y in Ys:
    P=list(primerange(3,Y+1))
    res={}
    for q in P:
        pw=np.array([pow(2,int(x),q) for x in range(H)],dtype=np.int64); res[q]=(pw[a]+pw[b]+pw[c])%q
    beta={q:int(rng.integers(q)) for q in P}
    cnt=np.zeros(N,np.int32)
    for q in P: cnt+= (res[q]==beta[q])
    rand_unc=(cnt==0).mean()
    for s in range(sweeps):
        for q in P:
            cnt-= (res[q]==beta[q])
            free=res[q][cnt==0]
            beta[q]=int(np.bincount(free,minlength=q).argmax()) if len(free) else 0
            cnt+= (res[q]==beta[q])
    u=(cnt==0).mean(); pr=np.prod([1-1/q for q in P]); bits=sum(math.log2(q) for q in P)
    print(f"H={H} Y={Y} ({Y/H:.0f}H) #p={len(P)} bits={bits/H:.1f}H  uncovered opt={u:.4f} random={rand_unc:.4f} prod={pr:.4f} gain={rand_unc/max(u,1e-9):.2f} opt*N/H={u*N/H:.1f}",flush=True)

# Does the RH explicit formula see digit structure? Compare I = int_0^T |K(t)| dt with Cauchy-Schwarz T|S|^{1/2},
# K(t) = sum_{s in S} exp(i t phi(s)), S = {s < 2^Lp : s_2(s) <= k}, v = s/(8*2^Lp); nonlinear phi = -log(1-v) vs linear phi = v.
import numpy as np, math, itertools, sys
def S_set(Lp,k):
    out=[0]
    for j in range(1,k+1):
        for comb in itertools.combinations(range(Lp),j): out.append(sum(1<<i for i in comb))
    return np.array(sorted(out),dtype=np.float64)
for Lp,k in [(10,2),(12,2),(14,2),(16,2),(12,3),(14,3)]:
    S=S_set(Lp,k); v=S/(8*2**Lp)
    T=2*math.pi*8*2**Lp; dt=0.25; N=int(T/dt)
    res={}
    for name,phi in [("lin",v),("log",-np.log1p(-v))]:
        tot=0.0; chunk=200000
        for st in range(0,N,chunk):
            t=(np.arange(st,min(N,st+chunk))+0.5)*dt
            K=np.exp(1j*np.outer(t,phi)).sum(axis=1)
            tot+=np.abs(K).sum()*dt
        res[name]=tot/(T*math.sqrt(len(S)))
    print(f"Lp={Lp} k={k} |S|={len(S)}: I/(T|S|^1/2): linear {res['lin']:.4f}  log-phase {res['log']:.4f}",flush=True)

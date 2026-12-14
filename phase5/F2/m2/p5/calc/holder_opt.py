# Step-2 Hoelder accounting under GRH (Lemma G for all q <= N^{1/2}): classes (t,u): Q0=N^t, BN=N^u, 0<=t<=1/2, 0<=u<=1/2-t.
# exponent(p) = (u+2t rho_p)/p + (2t+2u+1)/p' + ((t+1+u)/2)(1-2/p');  need max_{t,u} min_p exponent < 1.
import math
from rho_p import rate
PS=[1+0.05*i for i in range(21)]
def worst(q):
    R={p:rate(q,p,m=11,iters=200) for p in PS}
    W=-9; arg=None
    for it in range(0,51):
        t=0.5*it/50
        for iu in range(0,51):
            u=(0.5-t)*iu/50
            best=9; bp=None
            for p in PS:
                pp=float('inf') if p==1 else p/(p-1)
                inv=0 if p==1 else 1/pp
                e=(2*t+u)*R[p]/p + (2*t+2*u+1)*inv + ((t+1+u)/2)*(1-2*inv)
                if e<best: best=e; bp=p
            if best>W: W=best; arg=(t,u,bp)
    return W,arg
for q in (0.55,0.555,0.56,0.565,0.57,0.575,0.58):
    W,a=worst(q); print(q, "worst exponent %.4f at t=%.3f u=%.3f (best p=%.2f)"%(W,*a))

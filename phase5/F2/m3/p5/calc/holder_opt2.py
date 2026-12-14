import math
from rho_p import rate
PS=[1+0.025*i for i in range(41)]
def worst(q, th, R):
    W=-9; arg=None
    for it in range(0,41):
        t=th*it/40
        umax=max(0.0,1-th-t)
        for iu in range(0,41):
            u=umax*iu/40
            best=9; bp=None
            for p in PS:
                inv=0 if p==1 else (p-1)/p
                e=(2*t+u)*R[p]/p + (2*t+2*u+1)*inv + ((t+1+u)/2)*(1-2*inv)
                if e<best: best=e; bp=p
            if best>W: W=best; arg=(t,u,bp)
    return W,arg
def best_theta(q):
    R={p:rate(q,p,m=11,iters=200) for p in PS}
    return min((worst(q,th,R)+(th,) for th in [0.40+0.01*i for i in range(21)]), key=lambda x:x[0])
lo,hi=0.55,0.62
for _ in range(9):
    m=(lo+hi)/2
    W,arg,th=best_theta(m)
    print("q=%.5f worst=%.4f theta=%.2f at t=%.3f u=%.3f p=%.3f"%(m,W,th,*arg), flush=True)
    if W<1: lo=m
    else: hi=m
print("window edge ~", lo)

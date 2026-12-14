import numpy as np, math, random
from sympy import primerange
PR=np.array(list(primerange(3,400)),dtype=np.int64)
def shifts(L):
    S=[1<<c for c in range(1,L)]+[(1<<a)+(1<<b) for a in range(1,L) for b in range(a+1,L)]
    return np.array(S,dtype=np.int64)
def P_exc(n,S):
    m=n-S[S<n-1]
    R=m[:,None]%PR[None,:]
    killed=(R==0)&(m[:,None]!=PR[None,:])
    alive=~killed.any(axis=1)
    if ((R==0)&(m[:,None]==PR[None,:])).any(): return 0.0
    boost=np.prod(np.where(R!=0, PR/(PR-1.0), 1.0),axis=1)
    f=np.where(alive, 2.0/np.log(m.astype(float))*boost, 0.0)
    if (f>=1).any(): return 0.0
    return float(np.exp(np.log1p(-f).sum()))
random.seed(7)
obs={31:1,32:6,33:6,34:4,35:6,36:10}
for L in range(31,37):
    S=shifts(L); tot=0.0; parts=[]
    for D in (8,16,32):
        W=2**D-1; Fj=2**D+1; trials=300; acc=0.0
        if 4*W>2**(L-1): parts.append(0); continue
        for _ in range(trials):
            while True:
                n=random.randrange(2**(L-1),2**L)//W*W
                if n%2==1 and n%Fj!=0 and n>=2**(L-1): break
            acc+=P_exc(n,S)
        dens=(2**(L-1)/W)/2*(1-1/Fj)
        est=dens*acc/trials; tot+=est; parts.append(round(est,2))
    print(L,"pred D=8,16,32:",parts,"total %.2f"%tot,"observed",obs[L],flush=True)

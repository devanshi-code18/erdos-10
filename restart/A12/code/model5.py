import numpy as np, math, random
from sympy import primerange
PR=np.array(list(primerange(3,400)),dtype=np.int64)
def pw(L): return np.array([[pow(2,e,int(q)) for q in PR] for e in range(L)],dtype=np.int64)   # L x |PR|
def shift_res(L):
    P=pw(L); rows=[P[c] for c in range(1,L-1)]
    rows+=[(P[a]+P[b])%PR for a in range(1,L-1) for b in range(a+1,L-1)]
    return np.array(rows)
def P_exc(n,SR,L):
    nr=np.array([n%int(q) for q in PR],dtype=np.int64)
    R=(nr[None,:]-SR)%PR[None,:]
    alive=~(R==0).any(axis=1)
    boost=np.prod(np.where(R!=0,PR/(PR-1.0),1.0),axis=1)
    f=np.where(alive,2.0/((L-0.5)*math.log(2))*boost,0.0)
    if (f>=1).any(): return 0.0
    return float(np.exp(np.log1p(-f).sum()))
random.seed(11)
for L in (36,48,64,80,96,128,160,192,256):
    SR=shift_res(L); parts={}
    for D in (8,16,32,64,128):
        W=2**D-1; Fj=2**D+1
        if 4*W>2**(L-1): continue
        trials=100; acc=0.0
        for _ in range(trials):
            while True:
                n=random.randrange(2**(L-1),2**L)//W*W
                if n%2==1 and n%Fj!=0: break
            acc+=P_exc(n,SR,L)
        ld=(L-2)*math.log(2)-math.log(W)+math.log(1-1/Fj)
        parts[D]=ld+math.log(acc/trials) if acc>0 else -1e9
    best=max(parts.values()); tot=best+math.log(sum(math.exp(v-best) for v in parts.values()))
    dens=tot-(L-1)*math.log(2)
    print(L,{D:round(v/math.log(10),1) for D,v in parts.items()},"log10 count %.2f"%(tot/math.log(10)),
          " -ln(density)/sqrt(L)=%.3f"%(-dens/math.sqrt(L)), flush=True)

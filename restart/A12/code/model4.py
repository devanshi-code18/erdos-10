import numpy as np, math, random
exec(open('model3.py').read().split("random.seed(7)")[0])
random.seed(11)
for L in (40,48,64,80,96,128,160,192,256):
    S=shifts(L); parts={}
    for D in (8,16,32,64,128):
        W=2**D-1; Fj=2**D+1
        if 4*W>2**(L-1): continue
        trials=120; acc=0.0
        for _ in range(trials):
            while True:
                n=random.randrange(2**(L-1),2**L)//W*W
                if n%2==1 and n%Fj!=0: break
            acc+=P_exc(n,S)
        ld=(L-2)*math.log(2)-math.log(W)+math.log(1-1/Fj)   # log of #odd n in class
        parts[D]=ld+math.log(acc/trials) if acc>0 else float('-inf')
    best=max(parts.values()); tot=best+math.log(sum(math.exp(v-best) for v in parts.values()))
    dens=tot-(L-1)*math.log(2)   # log density among all n in [2^{L-1},2^L)
    print(L,{D:round(v/math.log(10),2) for D,v in parts.items()},"log10 count %.2f"%(tot/math.log(10)),
          "  -log(density)/sqrt(L) = %.3f"%(-dens/math.sqrt(L)), flush=True)

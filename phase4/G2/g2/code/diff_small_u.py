import numpy as np, math
def popcounts(M):
    s=np.arange(2**M,dtype=np.int64); c=np.zeros(2**M,dtype=np.int64)
    for i in range(M): c+= (s>>i)&1
    return c
H=lambda u: 0 if u<=0 or u>=1 else -u*math.log2(u)-(1-u)*math.log2(1-u)
lam=0.5*math.log2((1-0.0669873)/0.0669873); base=H(0.0669873)/2-lam*0.0669873
print("lambda=%.4f base=%.4f"%(lam,base))
for M in [20,22,24]:
    pc=popcounts(M); row=[]
    for k in range(1,8):
        ind=(pc<=k).astype(float); u=k/M
        F=np.fft.rfft(ind); l1=2*np.abs(F).sum()-abs(F[0])-(abs(F[-1]) if M>0 else 0)
        R=1-math.log2(l1/ind.sum())/M
        row.append((round(u,3),round(R,3),round(H(u)/2,3),round(R-lam*u,3)))
    print(M,row,flush=True)

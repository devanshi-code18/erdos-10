# Exact union bound over the box [0,L)^3: B(L) = sum_q max_rho #{(a,b,c) in box : 2^a+2^b+2^c = rho mod q} / L^3
# exact for d<=128 (via residue weights), crude ceil bound for d>=256 (terms ~1e-4).
import numpy as np, math
rows=[]
for line in open('kappa3.out'):
    p=line.split()
    if len(p)>=4 and p[0].isdigit(): rows.append((int(p[1]),int(p[2]) if len(p[2])<25 else None,float(p[3])))
small=[(d,q) for d,q,_ in rows if d<=128]
big=[(d,rho) for d,q,rho in rows if d>128]
tabs={}
for d,q in small:
    H=np.array([pow(2,i,q) for i in range(d)],dtype=np.int64)
    S=(H[:,None,None]+H[None,:,None]+H[None,None,:])%q   # d^3 residues
    tabs[(d,q)]=S.reshape(-1)
def B(L):
    tot=0.0
    for (d,q),S in tabs.items():
        if d>L: continue
        m,r=divmod(L,d); w=np.full(d,m,dtype=np.float64); w[:r]+=1
        W=(w[:,None,None]*w[None,:,None]*w[None,None,:]).reshape(-1)
        cnt=np.bincount(S,weights=W,minlength=q) if q<10**7 else None
        if cnt is None:
            u,inv=np.unique(S,return_inverse=True); cnt=np.bincount(inv,weights=W)
        tot+=cnt.max()/L**3
    for d,rho in big:
        if d<=L: tot+=rho*(math.ceil(L/d)*d/L)**3
    return tot
vals=[(L,B(L)) for L in range(16,4097)]
w=max(vals,key=lambda t:t[1]); print("max B(L), 16<=L<=4096:",w)
for L0 in (16,24,32,48,64,100,128):
    print(L0, max(v for L,v in vals if L>=L0))
print("B(4096)=",dict(vals)[4096])

# Search a covering system in F_3[t] certifying d_3(f) >= 3 on a residue class:
# f == 0 mod t, and for each pair (c0,c) in {1,2}^2 and every a >= 1, f + c0 + c t^a is divisible
# by some prime Q of the modulus (deg > deg Q), plus f+1, f+2 reducible.
# Model: Q | t^L - 1, L = 3^m - 1; F_3[t]/Q = GF(3^d); x = t mod Q of order e | L.
import sys, random, itertools
import numpy as np
import galois
m=int(sys.argv[1]); seed=int(sys.argv[2]) if len(sys.argv)>2 else 0
random.seed(seed)
QQv=int(sys.argv[3]) if len(sys.argv)>3 else 3
L=QQv**m-1
QQ=int(sys.argv[3]) if len(sys.argv)>3 else 3
GF3=galois.GF(QQ)
T=galois.Poly([1,0],field=GF3)
F=galois.Poly.Degrees([L,0],coeffs=[1,-1],field=GF3)  # t^L - 1
facs,mult=F.factors()
facs=[q for q in facs]
print("L",L,"#irreducible factors",len(facs),flush=True)
pairs=[(a,b) for a in range(1,QQv) for b in range(1,QQv)]
cands=[]  # (Q, list of (rho, {pair: (e, r)}))
for Q in facs:
    d=Q.degree
    if d==1:
        K=GF3; xs=int(-Q.coeffs[-1])  # root of t - a: t == a
        x=K(xs)
    else:
        K=galois.GF(QQv**d,irreducible_poly=Q)
        x=K.primitive_element if False else K("x") if False else None
        x=K.Vector([0]*(d-1)+[1]) if False else K(QQv)  # element 't' in poly repr: integer 3 = 1*t + 0
    # order e of x
    e=1; y=x
    while y!=K(1): y=y*x; e+=1
    # discrete log table for <x>
    logt={}; y=K(1)
    for i in range(e): logt[int(y)]=i; y=y*x
    opts=[]
    for rho_int in range(K.order):
        rho=K(rho_int); cov={}
        for (c0,c) in pairs:
            val=-(rho+K(c0))/K(c)
            if int(val) in logt: cov[(c0,c)]=(e,logt[int(val)])
        opts.append((rho_int,cov))
    cands.append((Q,e,opts))
print("built candidates",flush=True)
U={p:np.ones(L,dtype=bool) for p in pairs}
U_list=None
chosen=[]; used=set()
def gain(cov):
    g=0
    for p,(e,r) in cov.items():
        g+=int(U[p].reshape(L//e,e)[:,r].sum())
    return g
while any(U[p].any() for p in pairs):
    best=(0,None)
    for qi,(Q,e,opts) in enumerate(cands):
        if qi in used: continue
        # sample rho options (all if small)
        sample=opts if len(opts)<=800 else random.sample(opts,800)
        for rho,cov in sample:
            g=gain(cov)
            if g>best[0] or (g==best[0] and g>0 and random.random()<0.2): best=(g,(qi,rho,cov))
    if best[1] is None: break
    qi,rho,cov=best[1]; used.add(qi)
    for p,(e,r) in cov.items(): U[p].reshape(L//e,e)[:,r]=False
    chosen.append((qi,rho))
    rem=sum(int(U[p].sum()) for p in pairs)
    print("pick Q#%d deg %d e=%d rho=%d gain=%d remaining=%d"%(qi,cands[qi][0].degree,cands[qi][1],rho,best[0],rem),flush=True)
rem=sum(int(U[p].sum()) for p in pairs)
print("FINAL remaining",rem,"primes used",len(chosen))
if rem==0:
    with open('./A08/data/fq_covering_q%d_m%d.txt'%(QQv,m),'w') as fh:
        for qi,rho in chosen:
            Q,e,_=cands[qi]
            fh.write("Q=%s e=%d rho=%d\n"%(Q,e,rho))
    print("saved")

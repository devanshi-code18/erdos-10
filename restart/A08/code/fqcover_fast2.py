# Fast greedy search for F_q[t] coverings certifying d_q(f) >= 3 (q prime):
# f == 0 mod t; for all (c0,c) in F_q^* x F_q^* and a >= 1, some prime Q | t^L - 1 (L = q^m - 1)
# divides f + c0 + c t^a. Elements of F_q[t]/Q coded as base-q integers (digit i = coeff of t^i).
import sys
import numpy as np
import galois
q=int(sys.argv[1]); ms=[int(x) for x in sys.argv[2].split(',')]; seed=int(sys.argv[3]) if len(sys.argv)>3 else 0
from math import lcm
m=sys.argv[2].replace(',','_')
rng=np.random.default_rng(seed)
L=1
for mm in ms: L=lcm(L,q**mm-1)
GF=galois.GF(q)
facs=[]; seen=set()
for mm in ms:
    F=galois.Poly.Degrees([q**mm-1,0],coeffs=[1,-1],field=GF)
    for Q in F.factors()[0]:
        if str(Q) not in seen: seen.add(str(Q)); facs.append(Q)
pairs=[(c0,c) for c0 in range(1,q) for c in range(1,q)]
inv={a:pow(a,-1,q) for a in range(1,q)}
cands=[]
for Q in facs:
    d=Q.degree; N=q**d
    co=[int(x) for x in Q.coeffs]
    low=np.array(co[::-1][:d],dtype=np.int64)
    codes=np.arange(N)
    digits=np.stack([(codes//q**i)%q for i in range(d)],axis=1)
    pw=q**np.arange(d)
    enc=lambda D:(D%q)@pw
    def mul_t(D):
        top=D[:,d-1].copy(); S=np.zeros_like(D); S[:,1:]=D[:,:-1]
        return (S-np.outer(top,low))%q
    logt=-np.ones(N,dtype=np.int64)
    y=np.zeros((1,d),dtype=np.int64); y[0,0]=1; e=0
    while True:
        c=int(enc(y)[0])
        if logt[c]>=0: break
        logt[c]=e; e+=1; y=mul_t(y)
    add0={}
    for c0 in range(1,q):
        D=digits.copy(); D[:,0]=(D[:,0]+c0)%q; add0[c0]=enc(D)
    scal={s:enc(digits*s) for s in range(1,q)}
    R=np.empty((len(pairs),N),dtype=np.int64)
    for k,(c0,c) in enumerate(pairs):
        R[k]=logt[scal[(-inv[c])%q][add0[c0]]]
    cands.append((Q,e,R))
print("q",q,"L",L,"#primes",len(cands),flush=True)
U=np.ones((len(pairs),L),dtype=bool)
used=set(); chosen=[]
while U.any():
    best=(0,None); cache={}
    for qi,(Q,e,R) in enumerate(cands):
        if qi in used: continue
        if e not in cache: cache[e]=U.reshape(len(pairs),L//e,e).sum(axis=1)
        cnt=cache[e]
        G=np.zeros(R.shape[1],dtype=np.int64)
        for k in range(len(pairs)):
            r=R[k]; ok=r>=0; G[ok]+=cnt[k][r[ok]]
        mx=int(G.max())
        if mx>best[0] or (mx==best[0] and mx>0 and rng.random()<0.3):
            rho=int(rng.choice(np.flatnonzero(G==mx))); best=(mx,(qi,rho))
    if best[1] is None: break
    qi,rho=best[1]; used.add(qi); Q,e,R=cands[qi]
    for k in range(len(pairs)):
        r=int(R[k][rho])
        if r>=0: U[k].reshape(L//e,e)[:,r]=False
    chosen.append((qi,rho))
print("FINAL remaining",int(U.sum()),"of",U.size,"primes used",len(chosen),"total deg",sum(cands[qi][0].degree for qi,_ in chosen),flush=True)
if U.sum()==0:
    with open('./A08/data/fq_covering_q%d_m%s.txt'%(q,m),'w') as fh:
        for qi,rho in chosen:
            Q,e,_=cands[qi]; fh.write("Q=%s e=%d rho=%d\n"%(Q,e,rho))
    print("saved")

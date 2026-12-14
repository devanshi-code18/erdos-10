# Saddle-point upper bound for Fourier-L1 exponent d(c') of D_{c'} (phase-averaged transfer growth Lam(r)), refined;
# then SQ (square-root minor arcs) + GRH conditional value c_SQ = min_{c'} 1/2 - (1/2-c')/(2 d(c')).
import numpy as np, math
H=lambda p: -p*math.log2(p)-(1-p)*math.log2(1-p)
def Lsum(r,L,nphi=24):
    x=2**L; a=np.arange(x,dtype=np.float64); tot=0.0
    for j in range(nphi):
        phi=(j+0.5)/nphi; P=np.ones(x)
        for i in range(L): P*=np.abs(1+r*np.exp(2j*np.pi*(phi+a*(2**i)/x)))
        tot+=P.sum()
    return math.log2(tot/nphi)
rs=[0.05,0.1,0.15,0.2,0.25,0.3,0.4,0.5,0.6,0.8]
lam={}
for r in rs:
    v=[Lsum(r,L) for L in (16,18,20)]
    lam[r]=(v[2]-v[1])/2; d1=(v[1]-v[0])/2
    print(f"r={r}: slope16-18 {d1:.4f} slope18-20 {lam[r]:.4f}")
best=None
for c in [i/1000 for i in range(20,300,5)]:
    d=min(lam[r]-c*math.log2(r) for r in rs)-H(c)
    d=min(d,1-H(c)/2)
    val=0.5-(0.5-c)/(2*d)
    if best is None or val<best[0]: best=(val,c,d)
print("c_SQ (saddle bound):",best)

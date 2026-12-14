# Large-deviation rate for Re(e(-phi) U(alpha))/L, U = sum_{j<L} e(2^j alpha), alpha uniform.
# Transfer operator of the doubling map: (L_t f)(x) = 1/2 sum_{2y=x mod 1} exp(t cos(2 pi y - phi)) f(y).
# P(t) = log spectral radius; I(lambda) = sup_t (t lambda - P(t)) in nats per digit.
import numpy as np, math, sys
N=4096
x=(np.arange(N)+0.5)/N
y1=x/2; y2=x/2+0.5
def interp(f,y):
    idx=y*N-0.5; i0=np.floor(idx).astype(int); fr=idx-i0
    return f[i0%N]*(1-fr)+f[(i0+1)%N]*fr
def P(t,phi,iters=60):
    g1=np.exp(t*np.cos(2*np.pi*y1-phi)); g2=np.exp(t*np.cos(2*np.pi*y2-phi))
    f=np.ones(N); r=1.0
    for _ in range(iters):
        g=0.5*(g1*interp(f,y1)+g2*interp(f,y2))
        r=np.linalg.norm(g)/np.linalg.norm(f); f=g/np.linalg.norm(g)
    return math.log(r)
ts=np.linspace(0,30,121)
phis=[k*math.pi/8 for k in range(9)]
Ptab={phi:[P(t,phi) for t in ts] for phi in phis}
def I(l):
    return min(max(t*l-p for t,p in zip(ts,Ptab[phi])) for phi in phis)
print("lambda  I(nats)  I/ln2 (bits)")
for l in [0.1,0.2,0.3,0.4,0.5,0.6,0.7,0.8,0.9,0.95]:
    v=I(l); print("%.2f %.4f %.4f"%(l,v,v/math.log(2)))
# threshold where I/ln2 = 1/2
lo,hi=0.05,0.99
for _ in range(40):
    m=(lo+hi)/2
    if I(m)/math.log(2)<0.5: lo=m
    else: hi=m
print("lambda_1/2 =",round(hi,4))

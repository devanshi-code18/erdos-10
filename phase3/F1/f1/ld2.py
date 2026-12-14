# Rigorous-style Chernoff upper bound for meas{|U(alpha)| >= lam*L}, U = sum_{j<L} e(2^j alpha), alpha uniform.
# Window W digits: theta_j ~ 0.d_{j+1}..d_{j+W} + [tail in [0,2^-W)]; use cell midpoint, error <= pi*2^-W in phase.
# Rate in bits: I(lam) >= max_t (t*lam' - log rho(t))/ln2 over directions; lam' = lam*cos(pi/m) - 2*pi*2^-W.
import numpy as np, math
W=10; n=1<<W
mid=np.array([ (s+0.5)/n for s in range(n)])
nxt0=np.array([(s<<1)&(n-1) for s in range(n)]); nxt1=nxt0|1
def logrho(t,phi):
    w=np.exp(t*np.cos(2*math.pi*mid-phi))
    v=np.ones(n)
    for it in range(400):
        u=0.5*w*(v[nxt0]+v[nxt1]); r=u.max()/v.max() if it==0 else None
        lamb=(u/v); v=u/u.max()
    # rigorous: rho <= max_s (Mv)_s/v_s for positive v (Collatz-Wielandt)
    u=0.5*w*(v[nxt0]+v[nxt1])
    return math.log((u/v).max())
m=16; phis=[2*math.pi*i/m for i in range(m)]
ts=np.concatenate([np.linspace(0.05,2,40),np.linspace(2.2,40,80)])
cache={}
for phi in phis[:m//2+1]:
    cache[phi]=[logrho(t,phi) for t in ts]
for lam in [0.2,0.3,0.4,0.5,0.6,0.7,0.8,0.85,0.9,0.95,0.98]:
    lp=lam*math.cos(math.pi/m)-2*math.pi*2.0**-W
    # by symmetry phi and 2pi-phi equivalent (conjugation alpha->-alpha); take min over directions of the rate
    rate=min(max(t*lp-lr for t,lr in zip(ts,cache[phi])) for phi in cache)
    print(f"lam={lam:.2f}  I_bits>={rate/math.log(2):.4f}  (McDiarmid {lam**2/(4*math.pi**2)/math.log(2):.4f})")

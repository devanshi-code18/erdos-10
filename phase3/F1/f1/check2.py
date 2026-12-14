# Second codes. (A) c_R partial via Moebius inversion over orders. (B) I(lam) via row-sum norm of M^m, W=12, 24 directions.
from sympy import factorint, mobius, divisors
from math import log, cos, pi, exp
import numpy as np
D=60
F={}
for e in range(1,D+1):
    prod=1.0
    for p in factorint(2**e-1):
        if p>2: prod*=1+1/(p-2)
    F[e]=prod
part=sum(sum(mobius(d//e)*F[e] for e in divisors(d))/d for d in range(1,D+1))
C2=0.6601618158468696
print("(A) partial sum ord<=60:",part," c_R<=",2*C2*(part+1.37*(2*(log(D)+1)-0.9)/D))
W=12; n=1<<W
mid=(np.arange(n)+0.5)/n; nx0=(np.arange(n)<<1)&(n-1); nx1=nx0|1
def logrho_rowsum(t,phi,m=300):
    w=np.exp(t*np.cos(2*pi*mid-phi))
    u=np.ones(n); lg=0.0
    for i in range(m):
        u=0.5*w*(u[nx0]+u[nx1]); s=u.max(); lg+=log(s); u/=s
    return lg/m   # log ||M^m||_inf^(1/m) >= log rho, rigorous upper bound on rho
for lam in [0.74,0.75,0.8]:
    M=24; lp=lam*cos(pi/M)-2*pi*2.0**-W
    best=1e9
    for i in range(M//2+1):
        phi=2*pi*i/M
        r=max(t*lp-logrho_rowsum(t,phi) for t in np.linspace(0.5,40,80))
        best=min(best,r)
    print(f"(B) lam={lam}: I_bits >= {best/log(2):.4f}")

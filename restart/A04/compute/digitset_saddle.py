# Upper bound for Fourier L1 of D={s<2^L: s_2(s)<=k} (k=cL) via Cauchy integral on |z|=r:
#  |1hat_D(theta)| <= r^{-k} * (1/2pi) int |prod_i (1 + r e(phi) e(2^i theta))| dphi   (for r<=1, sum_{j<=k} r^{j-k}<=..., use r<=1)
# => L1 <= r^{-k} * avg_phi sum_a prod_i |1 + r e(phi + a 2^i/2^L)| =: r^{-k} 2^{L Lam(r)}
# diff(D) <= min_r [Lam(r) - c log2 r] - H(c) ; compare with Cauchy-Schwarz 1 - H(c)/2.
import numpy as np, math
H=lambda p: -p*math.log2(p)-(1-p)*math.log2(1-p)
def Lam(r,L,nphi=16):
    x=2**L; a=np.arange(x,dtype=np.float64); tot=0
    for j in range(nphi):
        phi=(j+0.5)/nphi
        P=np.ones(x)
        for i in range(L): P*=np.abs(1+r*np.exp(2j*np.pi*(phi+a*(2**i)/x)))
        tot+=P.sum()
    return math.log2(tot/nphi)
rs=[0.3,0.5,0.7,0.85,1.0,1.2]
lam={}
for r in rs:
    v1,v2=Lam(r,16),Lam(r,18); lam[r]=(v2-v1)/2
    print(f"r={r}: Lam~{lam[r]:.4f}")
for c in [0.05,0.067,0.08,0.1,0.15]:
    # note for r>1 the bound needs sum_{j<=k} r^{j-k} <= k+1 factor, still fine (poly)
    b=min(lam[r]-c*math.log2(r) for r in rs)
    print(f"c={c}: saddle bound diff<= {b-H(c):.4f}   CS bound {1-H(c)/2:.4f}")

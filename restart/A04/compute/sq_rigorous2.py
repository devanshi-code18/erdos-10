# Rigorous-with-margins bound of sup_{psi,theta} P_{r,psi}^k 1(theta), P_{r,psi} f(t)=(1/2)sum_b |1+r e(psi+(t+b)/2)| f((t+b)/2).
# sum_{a<2^L} prod_{i<L} |1 + r e(psi + a 2^i/2^L)| = 2^L P_{r,psi}^L 1(0) <= 2^L (S_k)^{ceil(L/k)}.
# Margins: |d/dpsi log P^k 1| <= k*2*pi*r/(1-r), |d/dtheta log P^k 1| <= 2*pi*r/(1-r).
import numpy as np, math, sys
r=float(sys.argv[1]); k=12; NPSI=1024; NTH=128
b=np.arange(2**k,dtype=np.float64)
th=(np.arange(NTH)+0.5)/NTH
X=np.array([[(t+bb) for bb in b] for t in th])  # NTH x 2^k
best=0.0
for jp in range(NPSI//2+1):   # symmetry psi -> -psi with theta -> -theta
    psi=jp/NPSI
    P=np.ones_like(X)
    for i in range(1,k+1):
        P*=np.abs(1+r*np.exp(2j*np.pi*(psi+X/2.0**i)))
    best=max(best,P.mean(axis=1).max())
Lp=2*math.pi*r/(1-r)
marg=math.exp(k*Lp*(0.5/NPSI)+Lp*(0.5/NTH))
print(f"r={r} Sk_grid={best:.6f} with margin {best*marg:.6f} per-bit log2 {math.log2(best*marg)/k:.5f} (grid-only {math.log2(best)/k:.5f})",flush=True)

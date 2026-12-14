# L1 exponent of the tilted Riesz product  R_w(theta) = prod_{i=1}^{L} |1 + w e(theta 2^{L-i})|  sampled at theta=a/2^L
# lambda1(w) = lim (1/L) log2 sum_{a<2^L} prod_{i=1}^{L} |1 + w e(a/2^i)|
import numpy as np, sys
def S(w,L):
    a=np.arange(2**L,dtype=np.float64)
    P=np.ones(2**L)
    for i in range(1,L+1):
        t=a/2.0**i
        P*=np.abs(1+w*np.exp(2j*np.pi*t))
    return P.sum(), (P**2).sum()
for w in [1.0,0.8,0.6,0.5,0.4,0.35,0.3,0.25,0.2]:
    vals=[]
    for L in [16,18,20,22]:
        s1,s2=S(w,L); vals.append((L,np.log2(s1)))
    lam=(vals[-1][1]-vals[-2][1])/2
    print(f"w={w:.2f} lambda1~{lam:.4f}  mass log2(1+w)={np.log2(1+w):.4f}  diff={lam-np.log2(1+w):.4f}  minor(1/3) {0.5*np.log2(1-w+w*w):.4f}")

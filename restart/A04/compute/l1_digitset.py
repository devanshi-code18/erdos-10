# Fourier L1 "diff" exponent of the indicator of D_c={m<2^L: s_2(m)<=cL}
# diff = (log2 sum_a |hat 1_D(a/2^L)| - log2 |D|)/L ; short interval of size x^s has diff ~ 1-s ; compare with 1-2c line
import numpy as np, math
def l1_digitset(L,k):
    x=2**L; a=np.arange(x,dtype=np.float64)
    # DP: coeffs[j] = sum over processed bits of e(theta*m) with s_2 = j
    C=np.zeros((k+1,x),dtype=np.complex128); C[0]=1
    for i in range(L):
        ph=np.exp(2j*np.pi*a*(2**i)/x)
        C[1:]=C[1:]+C[:-1]*ph
    F=C.sum(axis=0)
    size=sum(math.comb(L,j) for j in range(k+1))
    return np.abs(F).sum(), size
def tilt(L,w):
    x=2**L; a=np.arange(x,dtype=np.float64); P=np.ones(x)
    for i in range(L): P*=np.abs(1+w*np.exp(2j*np.pi*a*(2**i)/x))
    return P.sum(), (1+w)**L
for c in [0.1,0.15,0.2,0.25,0.3,0.4]:
    out=[]
    for L in [16,18,20]:
        k=int(round(c*L)); s,sz=l1_digitset(L,k); out.append((L,math.log2(s),math.log2(sz)))
    (L1,a1,b1),(L2,a2,b2)=out[-2],out[-1]
    d=((a2-b2)-(a1-b1))/(L2-L1); dd=(a2-b2)/L2
    print(f"c={c:.2f}: diff slope {d:.4f} (raw {dd:.4f}), size exp {b2/L2:.3f}, line 1-2c={1-2*c:.3f}")
for w in [0.99,0.95,0.9]:
    v=[math.log2(tilt(L,w)[0]/tilt(L,w)[1]) for L in [18,20]]
    print(f"tilt w={w}: diff slope {(v[1]-v[0])/2:.4f}")

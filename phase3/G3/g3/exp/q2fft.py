# Q2 numerics: for primes q,q' <= cH, compute max over t,t' (both nonzero) of |sum_{a<H} e(t 2^a/q + t' 2^a/q')| via 2D FFT.
import numpy as np, sys, math, itertools
from sympy import primerange, n_order
H=int(sys.argv[1]); lo=int(sys.argv[2]); hi=int(sys.argv[3]); seed=int(sys.argv[4]); npairs=int(sys.argv[5])
rng=np.random.default_rng(seed)
P=[p for p in primerange(lo,hi) ]
res=[]
pairs=[(P[i],P[j]) for i in range(len(P)) for j in range(i+1,len(P))]
rng.shuffle(pairs)
for q,qq in pairs[:npairs]:
    d=n_order(2,q); dd=n_order(2,qq)
    M=np.zeros((q,qq))
    x=1;y=1
    for a in range(H):
        M[x,y]+=1; x=x*2%q; y=y*2%qq
    F=np.fft.fft2(M)
    A=np.abs(F); A[0,:]=0; A[:,0]=0
    mx=A.max()
    res.append((mx/math.sqrt(H), mx/H, q,qq,d,dd,math.gcd(d,dd)))
res.sort(reverse=True)
print(f"H={H} primes in [{lo},{hi}) pairs={len(res)}")
print(" top max|S|/sqrt(H), |S|/H, q, q', d, d', gcd:")
for r in res[:6]: print("  %.2f %.3f %d %d %d %d %d"%r)
vals=np.array([r[0] for r in res]); print(" median max|S|/sqrt(H)=%.2f  sqrt(2 log(qq'))~%.2f"%(np.median(vals), math.sqrt(2*math.log(hi*hi))))

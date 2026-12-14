# rho_3 for primes of order 3*2^j (j>=0), d<=384, union with Fermat class (kappa_11=0.663337)
import numpy as np
from sympy import factorint, n_order, cyclotomic_poly, Symbol
X=Symbol('x')
tot=0.663337
for j in range(0,8):
    d=3*2**j
    v=int(cyclotomic_poly(d,X).subs(X,2))
    fs=[p for p in factorint(v) if n_order(2,p)==d]
    for q in fs:
        H=[pow(2,i,q) for i in range(d)]
        if q<3*10**6:
            ind=np.zeros(q)
            for h in H: ind[h]=1
            f=np.fft.rfft(ind); r=np.fft.irfft(f**3,n=q).max()/d**3; how='exact'
        else:
            cnt={}
            for x in H:
                for y in H:
                    s=(x+y)%q
                    if s: cnt[s]=cnt.get(s,0)+1
            r=(1+max(cnt.values()))/d**2; how='bound'
        tot+=r; print(d,q,"%.6f"%r,how,"cum %.6f"%tot,flush=True)

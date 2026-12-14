# Independent check of R6 ingredients: (1) rho_3 by FFT vs direct for Fermat-type q < 2e5; (2) exact box counts in pure Python
import numpy as np, math
from sympy import n_order
def rho3_fft(q):
    d=n_order(2,q); ind=np.zeros(q); x=1
    for _ in range(d): ind[x]=1; x=x*2%q
    f=np.fft.rfft(ind); return np.fft.irfft(f**3,n=q).max()/d**3
for q,ref in [(3,0.375),(5,0.203125),(17,0.064453),(257,0.013916),(65537,0.003204),(641,0.002277)]:
    print(q, round(rho3_fft(q),6), ref)
# pure python exact box count for small L, all q with 2-power order <= L
Fq=[3,5,17,257,65537,641,6700417]
def box_bad_max(q,L):
    d=n_order(2,q); cnt={}
    p=[pow(2,e,q) for e in range(L)]
    for a in range(L):
        for b in range(L):
            s=(p[a]+p[b])%q
            for c in range(L):
                t=(s+p[c])%q; cnt[t]=cnt.get(t,0)+1
    return max(cnt.values())
for L in (17,24,40,70):
    tot=sum(box_bad_max(q,L) for q in Fq if n_order(2,q)<=L)
    print("L=%d union bound fraction %.4f"%(L,tot/L**3))

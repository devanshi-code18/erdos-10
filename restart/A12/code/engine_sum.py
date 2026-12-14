# S_k(Q) = sum_{q<=Q} (rho_k(q) - 1/q): "super-kill excess" of prime q against k-shifts (k=2,3).
# rho_k(q) = max_r P(sum of k uniform elements of H=<2> mod q = r). Exact via FFT on Z_q.
import numpy as np, sys
from sympy import primerange, n_order
Q=int(sys.argv[1])
S2=S3=0.0; rows=[]
for q in primerange(3,Q):
    d=n_order(2,q)
    ind=np.zeros(q); 
    x=1
    for _ in range(d): ind[x]=1; x=x*2%q
    f=np.fft.rfft(ind)
    c2=np.fft.irfft(f*f,n=q); c3=np.fft.irfft(f*f*f,n=q)
    r2=c2.max()/d**2; r3=c3.max()/d**3
    S2+=r2-1/q; S3+=r3-1/q
    rows.append((q,d,r2-1/q,r3-1/q))
    if q in (100,1000) or q>=Q-200:
        pass
for lim in (100,1000,10000,50000,100000,Q):
    s2=sum(r[2] for r in rows if r[0]<=lim); s3=sum(r[3] for r in rows if r[0]<=lim)
    print("Q=%d  S2=%.4f  S3=%.4f"%(lim,s2,s3))
top=sorted(rows,key=lambda r:-r[3])[:12]
print("largest rho3 excess:",[(q,d,round(e,4)) for q,d,_,e in top])

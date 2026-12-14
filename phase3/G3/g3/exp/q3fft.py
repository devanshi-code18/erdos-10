import numpy as np, sys, math
from sympy import primerange, n_order
H=int(sys.argv[1]); lo=int(sys.argv[2]); hi=int(sys.argv[3]); ntr=int(sys.argv[4]); rng=np.random.default_rng(int(sys.argv[5]))
P=list(primerange(lo,hi)); out=[]
for _ in range(ntr):
    q=sorted(rng.choice(P,3,replace=False).tolist())
    d=[n_order(2,x) for x in q]; L=math.lcm(*d)
    M=np.zeros(q)
    x=[1,1,1]
    for a in range(H):
        M[x[0],x[1],x[2]]+=1; x=[x[i]*2%q[i] for i in range(3)]
    F=np.abs(np.fft.fftn(M))
    nz=[(np.arange(qi)!=0) for qi in q]
    cnt=nz[0][:,None,None].astype(int)+nz[1][None,:,None]+nz[2][None,None,:]
    m2=F[cnt>=2].max(); m3=F[cnt==3].max()
    out.append((m3/math.sqrt(H), m2/math.sqrt(H), q, d, L>=H))
out.sort(key=lambda r:-r[0])
print(f"H={H} primes [{lo},{hi}) triples={ntr}, modulus ~ {lo**3:.1e}-{hi**3:.1e} (H^2={H*H})")
for r in out[:5]: print("  max|S|/sqrtH (3 comps) %.2f (>=2 comps) %.2f q=%s d=%s lcm>=H:%s"%r)
gen=[r for r in out if r[4]]
print("  generic (lcm>=H) median 3comp %.2f max %.2f; >=2comp max %.2f"%(np.median([r[0] for r in gen]),max(r[0] for r in gen),max(r[1] for r in gen)))

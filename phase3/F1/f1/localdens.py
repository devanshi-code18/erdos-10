# Monte Carlo of the profinite local density D_z^{(k)}(n): odd n, k-shifts sum of k powers 2^a (a>=1),
# exponents uniform mod T (approximated by uniform in [1,E] with E multiple of lcm of small orders and large).
import random, math, sys
from sympy import primerange, n_order
k=int(sys.argv[1]); z=int(sys.argv[2]); N=int(sys.argv[3]); S=int(sys.argv[4])
ps=list(primerange(3,z+1)); ords={p:n_order(2,p) for p in ps}
V=1.0
for p in ps: V*=1-1/p
random.seed(1)
res=[]
for t in range(N):
    nres={p:random.randrange(p) for p in ps}
    good=0
    for u in range(S):
        a=[random.randrange(1,10**9) for _ in range(k)]
        ok=True
        for p in ps:
            s=0
            for x in a: s+=pow(2,x%ords[p],p)
            if (nres[p]-s)%p==0: ok=False;break
        good+=ok
    res.append(good/S/V)
res.sort()
print(k,z,"mean",sum(res)/N,"quantiles",[round(res[int(q*N)],3) for q in (0,0.001,0.01,0.05,0.1,0.5)])

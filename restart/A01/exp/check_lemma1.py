# Sanity checks: (1) exact M3 by direct d^3 enumeration vs convolution code for small d;
# (2) Lemma 1(d) bound >= exact M3 for all primes q < 2e5 with d <= 160; report the max ratio exact/bound.
import math, itertools
from collections import Counter
from sympy import primerange, n_order
def M3_conv(q,d):
    G=[pow(2,i,q) for i in range(d)]
    P2=Counter((x+y)%q for x in G for y in G); best=0
    for r in set((a+z)%q for a in P2 for z in G):
        best=max(best,sum(P2.get((r-z)%q,0) for z in G))
    return best/d**3
def M3_direct(q,d):
    G=[pow(2,i,q) for i in range(d)]
    c=Counter((x+y+z)%q for x in G for y in G for z in G)
    return max(c.values())/d**3
def bound(q,d):
    t=d if d%2==0 else 2*d
    return 1/q + (8*(t**(1/3)+1)**2+1)/d**2
bad=0; worst=0; n=0
for q in primerange(3,200000):
    d=n_order(2,q)
    if d>160: continue
    m=M3_conv(q,d); n+=1
    if d<=40: assert abs(m-M3_direct(q,d))<1e-15,(q,d)
    b=bound(q,d); worst=max(worst,m/b)
    if m>b: bad+=1; print('VIOLATION',q,d,m,b)
    # also Gauss-sum bound (b)
    assert m <= 1/q + math.sqrt(q)/d**2 + 1e-12, ('gauss',q,d,m)
print('primes checked',n,'violations',bad,'max exact/bound',worst)

# rho_k(q) = max_r P(sum of k uniform powers of 2 (exponents mod d) == r mod q), d = ord_q(2); also argmax r
import sys
from sympy import primerange, n_order
def rho(q,k):
    d=n_order(2,q); H=[pow(2,e,q) for e in range(d)]
    dist={0:1}
    for _ in range(k):
        nd={}
        for r,c in dist.items():
            for h in H:
                s=(r+h)%q; nd[s]=nd.get(s,0)+c
        dist=nd
    r,c=max(dist.items(),key=lambda t:t[1])
    return d, c/d**k, r
for q in primerange(3,int(sys.argv[1])):
    d=n_order(2,q)
    if d>int(sys.argv[2]): continue
    d2,r2,a2=rho(q,2); d3,r3,a3=rho(q,3)
    print(q,d,"rho2=%.4f(r=%d) rho3=%.4f(r=%d) 1/q=%.4f 1/d=%.4f d*rho3=%.3f q*rho3=%.2f"%(r2,a2,r3,a3,1/q,1/d,d*r3,q*r3))

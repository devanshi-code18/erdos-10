# Rigorous (up to float rounding, margin added) upper bound for the phase-uniform L1 growth:
#  sum_{a<2^L} prod_{j<L} |1 + r e(phi + a 2^j/2^L)| <= 2^L * (S_k(r))^{ceil(L/k)},  S_k(r) = sup_theta P_r^k 1(theta)
#  P_r f(theta) = (1/2) sum_{b in {0,1}} |1 + r e((theta+b)/2)| f((theta+b)/2)   (positive operator; P^{m+n}1 <= ||P^m 1|| P^n 1)
# sup over theta via grid + Lipschitz: |d/dtheta log prod| <= sum_j 2 pi r 2^{-(k-j)} /(1-r) < 2 pi r/(1-r).
import numpy as np, math
H=lambda p: -p*math.log2(p)-(1-p)*math.log2(1-p)
def Sk(r,k=14,G=2048):
    th=(np.arange(G)+0.5)/G
    b=np.arange(2**k,dtype=np.float64)
    best=0.0
    for t in th:
        P=np.ones(2**k)
        for j in range(k):  # points (t+b)/2^k scaled by 2^j
            P*=np.abs(1+r*np.exp(2j*np.pi*((t+b)*2.0**j/2**k)))
        best=max(best,P.mean())
    margin=math.exp(2*math.pi*r/(1-r)*(0.5/G))
    return best*margin*(1+1e-9)
rs=[0.2,0.3,0.4,0.5,0.6]
rho={}
for r in rs:
    s=Sk(r); rho[r]=math.log2(s)/14
    print(f"r={r}: per-bit log2 growth bound {rho[r]:.5f} (vs (1/2)log2(1+r^2)={0.5*math.log2(1+r*r):.5f})")
best=None
for c in [i/1000 for i in range(60,250,5)]:
    d=1+min(rho[r]-c*math.log2(r) for r in rs)-H(c)
    val=0.5-(0.5-c)/(2*d)
    if best is None or val<best[0]: best=(val,c,d)
print("rigorous-saddle c_SQ <=",best)

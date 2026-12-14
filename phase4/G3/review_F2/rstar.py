# rstar.py — independent transfer-operator certificate for r*(q).
# B_b(v) = sum_{k mod 2^b} prod_{i=1}^b |g((k+v)/2^i)|, g(t) = (1-q) + q e(t).
# (L f)(v) = sum_{k0} |g((k0+v)/2)| f((k0+v)/2). Dyadic level m: I_i=[i/2^m,(i+1)/2^m).
# (k0+I_i)/2 = [(k0*2^m+i)/2^(m+1), (k0*2^m+i+1)/2^(m+1)) is inside I_j, j = k0*2^(m-1) + i//2.
# |g|^2 = (1-q)^2+q^2+2q(1-q)cos(2 pi t): monotone on [0,1/2] and [1/2,1] -> extrema over an interval at endpoints or t=1/2.
# Upper matrix uses sup (outward rounded), lower matrix uses inf. Collatz-Wielandt bounds from a power-iterated vector:
#   lambda_up = max_i (M_up h)_i/h_i (rigorous upper bound on spectral radius of M_up, which dominates sup_v B_b growth)
#   lambda_low = min_i (M_low h)_i/h_i (lower bound on growth of B_b, valid for every v).
import numpy as np, sys, math
def absg(q,t):
    return np.sqrt(np.maximum((1-q)**2+q**2+2*q*(1-q)*np.cos(2*np.pi*t),0.0))
def mats(q,m):
    n=1<<m; i=np.arange(n)
    S=[];I=[];J=[]
    for k0 in (0,1):
        a=(k0*n+i)/(2.0*n); b=(k0*n+i+1)/(2.0*n)
        ga=absg(q,a); gb=absg(q,b)
        sup=np.maximum(ga,gb); inf=np.minimum(ga,gb)
        # interval containing 1/2 in its interior? only possible if a<0.5<b; dyadic endpoints so 1/2 is an endpoint, never interior
        S.append(sup*(1+1e-12)+1e-15); I.append(inf*(1-1e-12)); J.append(k0*(n>>1)+i//2)
    return S,I,J
def apply(Wt,J,h): return Wt[0]*h[J[0]]+Wt[1]*h[J[1]]
def perron(W,J,iters=3000):
    n=len(J[0]); h=np.ones(n)
    for _ in range(iters):
        h2=apply(W,J,h)+h; h2/=h2.max(); 
        if np.max(np.abs(h2-h))<1e-15: h=h2; break
        h=h2
    r=apply(W,J,h)/h
    return r.max(), r.min(), h
def cert(q,m):
    S,I,J=mats(q,m)
    up,_,hu=perron(S,J); _,low,hl=perron(I,J)
    return math.log2(up), math.log2(low), hu.max()/hu.min()
if __name__=="__main__":
    m=int(sys.argv[1]); qs=[float(x) for x in sys.argv[2:]]
    for q in qs:
        u,l,kap=cert(q,m)
        print(f"q={q:.5f} m={m} r*_upper={u:.5f} r*_lower={l:.5f} kappa={kap:.3f}",flush=True)

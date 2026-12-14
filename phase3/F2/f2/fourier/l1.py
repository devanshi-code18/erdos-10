# Fourier L1 norms on Z/2^L of binary-digit weights (exact sums, recursive products).
# P(t) = prod_{k=1..L} w_k((t mod 2^k)/2^k), position j=L-k.
import cmath, math, sys
def l1(wfun, L):
    Q=[1.0]
    for k in range(1,L+1):
        M=1<<k; j=L-k
        Q=[Q[t & ((M>>1)-1)]*wfun(j, t/M) for t in range(M)]
    return sum(Q)
def tilt(q):   # product measure, bit=1 w.p. q
    return lambda j,x: abs((1-q)+q*cmath.exp(2j*math.pi*x))
def cyl(T):    # cylinder normalized: free bits give |cos(pi x)|, prescribed bits give 1
    return lambda j,x: 1.0 if j in T else abs(math.cos(math.pi*x))
if __name__=='__main__':
    for L in (12,16,18):
        for q in (0.742,0.7071,0.6,0.5):
            s=l1(tilt(q),L); print(f"tilt q={q} L={L} log2(L1)/L={math.log2(s)/L:.4f}")
    L=18
    for k in (2,3,4,8):
        T={j for j in range(L) if j%k==k-1}; r=len(T)
        s=l1(cyl(T),L); print(f"spread cylinder density 1/{k} (r={r}) L={L}: log2(L1)/L={math.log2(s)/L:.4f}  parseval r/L={r/L:.4f}")
        T2=set(range(L-r,L)); s2=l1(cyl(T2),L); print(f"   top block r={r}: log2(L1)/L={math.log2(s2)/L:.4f}")

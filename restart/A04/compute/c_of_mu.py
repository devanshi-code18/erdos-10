# c(mu) = inf_theta [theta/2 + (1-theta) Hinv((mu(theta)-theta)/(1-theta))] for mu(theta) = max(0, 1 - A theta)
# (A=1: RH/Selberg; A=k: 2k-th moment Gaussian bound for primes in short intervals, heuristic)
from math import log2
H=lambda p: 0 if p<=0 else (1.0 if p>=0.5 else -p*log2(p)-(1-p)*log2(1-p))
def Hinv(v):
    if v<=0: return 0.0
    if v>=1: return 0.5
    lo,hi=0.0,0.5
    for _ in range(60):
        m=(lo+hi)/2
        if H(m)<v: lo=m
        else: hi=m
    return hi
for A in [1,2,3,5,10,20]:
    best=min((t/2+(1-t)*Hinv((max(0,1-A*t)-t)/(1-t)),t) for t in [i/10000 for i in range(1,5000)])
    print(f"mu=1-{A}theta: c(mu)={best[0]:.4f} at theta={best[1]:.4f}")

# Granville-type model with local factors: P(odd n in E_2) = prod_{s in Surv(n)} (1 - p_s), p_s = (2/ln(n-s)) * prod_{3<=q<=Y} [q !| n-s] q/(q-1)
# averaged over random n in the engine class (n = 0 mod 2^D-1, odd, F_j !| n); all shifts with <= 2 powers that are odd and not
# divisible by the Fermat factors are survivors (the model applies local factors to every shift; killed ones get p=0 automatically).
import numpy as np, math, random, sys
from sympy import primerange
Y=200; PR=[q for q in primerange(3,Y)]
def shifts(L):
    S=[1<<c for c in range(1,L)]
    S+=[(1<<a)+(1<<b) for a in range(1,L) for b in range(a+1,L)]
    return S
def P_exc(n,S):
    lp=0.0
    for s in S:
        if s>=n-1: continue
        m=n-s
        f=2.0/math.log(m)
        for q in PR:
            if m%q==0:
                if m==q: f=1.0
                else: f=0.0
                break
            f*=q/(q-1)
        if f>=1: return 0.0
        lp+=math.log1p(-f)
    return math.exp(lp)
random.seed(7)
for L in range(31,37):
    S=shifts(L); tot=0.0
    for D in (8,16,32):
        W=2**D-1; Fj=2**D+1; trials=400; acc=0.0
        cnt_class=0
        for _ in range(trials):
            while True:
                n=random.randrange(2**(L-1),2**L)//W*W
                if n%2==1 and n%Fj!=0 and n>=2**(L-1): break
            acc+=P_exc(n,S)
        dens=(2**(L-1)/W)/2*(1-1/Fj)          # odd multiples of W in [2^{L-1},2^L), not divisible by F_j
        if D==8: dens*= (1-1/257)             # avoid double counting with D=16 class
        est=dens*acc/trials; tot+=est
        print(L,D,"pred %.2f"%est, end="  ")
    print(" total %.2f"%tot, flush=True)

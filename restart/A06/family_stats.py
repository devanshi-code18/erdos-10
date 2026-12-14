# Numerics for A06: compare actual prime counts in the budget-K family with
# (a) the 37-rough Cramer-Granville prediction R37/(V37 ln n)        [hypothesis H(K,lam)]
# (b) the structured-sieve prediction RQ/(VQ ln n), Q = 2 * all odd primes q with ord_q(2) <= L
# Family: ordered tuples a in [0,L)^K, L = floor(log2(n/(2K))), m(a) = sum 2^{a_i}.
import sys, math, itertools, random
from math import gcd, log
def is_prime(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41):
        if n % p == 0: return n == p
    d, s = n-1, 0
    while d % 2 == 0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37,41):   # deterministic below 3.3e24
        x = pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True
def rho(n):
    if n%2==0: return 2
    while True:
        c=random.randrange(1,n); f=lambda x:(x*x+c)%n; x=y=random.randrange(n); d=1
        while d==1: x=f(x); y=f(f(y)); d=gcd(abs(x-y),n)
        if d!=n: return d
def factor(n,out):
    if n==1: return
    if is_prime(n): out.add(n); return
    d=rho(n); factor(d,out); factor(n//d,out)
_fc={}
def mersenne_primes_upto(L):
    S=set()
    for d in range(1,L+1):
        if d not in _fc:
            s=set(); factor(2**d-1,s); _fc[d]=s
        S|=_fc[d]
    return S
P37=[2,3,5,7,11,13,17,19,23,29,31,37]
P0=math.prod(P37); V37=math.prod(1-1/q for q in P37)
def analyse(n,K,lo=0,distinct=False):
    L=int(math.floor(math.log2(n/(2*K))))
    Q=mersenne_primes_upto(L); GQ=2*math.prod(Q); VQ=0.5*math.prod(1-1/q for q in Q)
    T=R37=RQ=r=0
    fK=math.factorial(K)
    for ms in (itertools.combinations(range(lo,L),K) if distinct else itertools.combinations_with_replacement(range(lo,L),K)):
        w=fK
        for v in set(ms): w//=math.factorial(ms.count(v))
        N=n-sum(1<<a for a in ms); T+=w
        if gcd(N,P0)!=1: continue
        R37+=w
        if gcd(N,GQ)!=1: continue
        RQ+=w
        if is_prime(N): r+=w
    pred37=R37/(V37*log(n)); predQ=RQ/(VQ*log(n))
    lam=lambda ratio: (-log(ratio)/log(log(n))) if ratio>0 else float('inf')
    return dict(n=n,K=K,lo=lo,L=L,T=T,R37=R37,RQ=RQ,r=r,pred37=round(pred37,1),predQ=round(predQ,1),
                ratio37=round(r/pred37,3) if pred37 else None, ratioQ=round(r/predQ,3) if predQ else None,
                lam37=round(lam(r/pred37),2) if pred37 else None, fracQ_of_37=round(RQ/R37,4) if R37 else None)
if __name__=="__main__":
    K=int(sys.argv[1]); ns=[int(eval(x)) for x in sys.argv[2:]]
    for n in ns: print(analyse(n,K),flush=True)

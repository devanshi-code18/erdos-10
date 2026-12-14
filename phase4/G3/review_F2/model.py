import numpy as np, math, cmath, collections
from math import gcd
def mu(n):
    r=1; m=n; p=2
    while p*p<=m:
        if m%p==0:
            m//=p
            if m%p==0: return 0
            r=-r
        p+=1
    if m>1: r=-r
    return r
def phi(n): return sum(1 for b in range(1,n+1) if gcd(b,n)==1) if n<5000 else None
def what(q,b,qq,L):
    # prod_{j<L} g(2^j b/qq), g(t)=(1-q)+q e(t)
    x=b%qq; p=1+0j
    for j in range(L):
        p*=(1-q)+q*cmath.exp(2j*math.pi*x/qq); x=(2*x)%qq
    return p
T=collections.defaultdict(float)
for l in open('ctable36.txt'):
    bb,k,c,s=l.split(); T[(int(bb),int(k))]+=float(s)
def R(L,q):
    z=q/(1-q); num=sum(s*z**k for (b,k),s in T.items() if b<=L); return num/(2*z/(1+z)*(1+z)**L)-1
Qs=[n for n in range(3,600) if mu(n)!=0]
for q in [0.30,0.35,0.65,0.70]:
    print(f"q={q}: L, observed R-1 (1e-4), model sum_(3<=q'<600 sqfree)+65537 (1e-4), largest single q' term")
    for L in [26,28,30,32,34,36]:
        tot=0; best=(0,None)
        for qq in Qs+[65537]:
            ph=phi(qq) if qq<5000 else qq-1
            if qq==65537:
                # only orbit of +-2^j (32 elements) matters; others negligible
                bs=set()
                x=1
                for j in range(32): bs.add(x); x=2*x%qq
                s=sum(what(q,b,qq,L) for b in bs)
            else:
                s=sum(what(q,b,qq,L) for b in range(1,qq) if gcd(b,qq)==1)
            term=mu(qq)/ph*s/(2*q)
            tot+=term
            if abs(term)>abs(best[0]): best=(term,qq)
        print(f"   L={L} obs={1e4*R(L,q):+8.2f}  model={1e4*tot.real:+8.2f}  (imag {1e4*tot.imag:+.1e})  top q'={best[1]} ({1e4*best[0].real:+.2f})",flush=True)

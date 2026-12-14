from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd,isqrt,lcm
from fractions import Fraction
from time import monotonic
import sys

@cache
def factors(n):
    result={}
    k=2
    while k*k<=n:
        while n%k==0:
            result[k]=result.get(k,0)+1
            n//=k
        k+=1
    if n>1:
        result[n]=1
    return result

def primes_up_to(n):
    sieve=bytearray(b"\1")*(n+1)
    sieve[0:2]=b"\0\0"
    for k in range(2,isqrt(n)+1):
        if sieve[k]:
            sieve[k*k:n+1:k]=b"\0"*((n-k*k)//k+1)
    return [i for i in range(3,n+1,2) if sieve[i]]

@cache
def order(p):
    t=p-1
    for q in factors(t):
        while t%q==0 and pow(2,t//q,p)==1:
            t//=q
    return t

@cache
def probability(p,d):
    if d==2:
        return Fraction(3,8)
    if d>=70:
        return Fraction(1,d)
    base=pow(2,order(p)//d,p)
    H=[pow(base,k,p) for k in range(d)]
    h=Counter((a+b)%p for a in H for b in H)
    energy=sum(v*v for v in h.values())
    return min(Fraction(1,d),Fraction(isqrt(energy*d*10**20)+1,d**3*10**10))

def get_core(bound):
    primes=primes_up_to(bound)
    orders={p:order(p) for p in primes}
    groups={}
    for p,t in orders.items():
        for q in factors(t):
            groups.setdefault(q,set()).add(p)
    trace=[]
    while groups:
        proposals=[]
        for q, candidates in groups.items():
            if not candidates:
                continue
            max_exp=max(factors(orders[p])[q] for p in candidates)
            for e in range(max_exp):
                subset=[p for p in candidates if factors(orders[p])[q]>e]
                score=sum(probability(p,q**(factors(orders[p])[q]-e)) for p in subset)
                if score<1:
                    proposals.append((q**(max_exp-e),len(subset),q,e,subset,score))
                    break
        if not proposals:
            break
        _,_,q,e,subset,score=max(proposals)
        for p in subset:
            for r in factors(orders[p]):
                groups[r].discard(p)
            del orders[p]
        trace.append((q,e,sorted(subset),score))
    return orders,trace

if __name__=="__main__":
    for bound in map(int,sys.argv[1:]):
        start=monotonic()
        orders,trace=get_core(bound)
        print(bound,"core size",len(orders),"period",lcm(*orders.values()),"core",orders,"peels",len(trace),"seconds",round(monotonic()-start,2),flush=True)

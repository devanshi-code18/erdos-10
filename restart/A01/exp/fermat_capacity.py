"""Capacity of Fermat-number prime factors at budget 3.
M3(q) = max_r #{(x,y,z) in G^3 : x+y+z = r mod q} / d^3,  G = <2> mod q, d = |G|.
Exact for d <= 256; for larger d use the bound
  M3(q) <= max(8(t^{1/3}+1)^2/d^2 + 1/d^2 [needs q >= 4t(t^{1/3}+1), t = d (d even)],
               1/q + sqrt(q)/d^2 [always]) -> take the min of the applicable bounds.
Tail s >= 12: m_s <= (2^s+1)/(s+2) primes, each q = 1 mod 2^(s+2).
"""
from fractions import Fraction
import math, sys
from collections import Counter
from sympy import n_order, isprime

F = {0:[3],1:[5],2:[17],3:[257],4:[65537],5:[641,6700417],
     6:[274177,67280421310721],
     7:[59649589127497217,5704689200685129054721],
     8:[1238926361552897, 93461639715357977769163558199606896584051237541638188580280321],
     9:[2424833, 7455602825647884208337395736200454918783366342657],  # + p99 (bounded below)
     10:[45592577, 6487031809, 4659775785220018543264560743076778192897],  # + p252
     11:[319489, 974849, 167988556341760475137, 3560841906445833920513]}   # + p564
# cofactors: the remaining prime cofactor of F_9, F_10, F_11 (known prime); we only need q and d.
def cof(s):
    N = 2**(2**s)+1
    for p in F[s]: 
        assert N % p == 0; N//=p
    return N
COF={}
for s in (9,10,11):
    COF[s] = cof(s)   # do not assume primality: bounded below by a count argument
for s in range(12):
    for q in F[s]: assert isprime(q), (s,q)
from math import prod
for s in range(9): assert prod(F[s]) == 2**(2**s)+1, s   # complete factorizations F_0..F_8
def M3_exact(q,d):
    G=[pow(2,i,q) for i in range(d)]
    P2=Counter((x+y)%q for x in G for y in G)
    best=0
    for r in set((a+z)%q for a in P2 for z in G):
        c=sum(P2.get((r-z)%q,0) for z in G)
        if c>best: best=c
    return Fraction(best, d**3)
def M3_bound(q,d):
    t=d if d%2==0 else 2*d
    b1 = (1/q if q<10**300 else 0.0) + (math.sqrt(q)/d**2 if q<10**300 else float('inf'))
    if q >= 4*t*(t**(1/3)+1):
        b2 = 8*(t**(1/3)+1)**2/d**2 + 1/d**2
        return min(b1,b2)
    return b1
tot=0.0
rows=[]
for s in range(12):
    for q in F[s]:
        d=2**(s+1)
        assert pow(2,d,q)==1 and pow(2,d//2,q)!=1
        if d<=128:
            m=M3_exact(q,d); val=float(m); kind='exact'
        else:
            val=M3_bound(q,d); kind='bound'
        tot+=val; rows.append((s,q if q<10**25 else f'{str(q)[:8]}..({len(str(q))}d)',d,kind,val))
for r in rows: print(*r)
# cofactors of F_9,F_10,F_11: every prime factor q has q = 1 mod 2^(s+2), so at most log2(cof)/(s+2) of them
for s,c in COF.items():
    d=2**(s+1); m=c.bit_length()//(s+2)+1
    qmax_small=4*d*(d**(1/3)+1)
    per=max(8*(d**(1/3)+1)**2/d**2+1/d**2, math.sqrt(qmax_small)/d**2) + 1/2**(s+2)
    print(s,'cofactor bits',c.bit_length(),'<= %d primes'%m,'cap <=',m*per); tot+=m*per
print('sum s<=11:',tot)
# tail s>=12
tail=0.0
for s in range(12,400):
    d=2**(s+1); m=(2**s+1)//(s+2)
    # structured part: per prime <= 8(d^{1/3}+1)^2/d^2+1/d^2 if q large, else sqrt(q)/d^2 with q<4d(d^{1/3}+1)
    qmax_small=4*d*(d**(1/3)+1)
    per = max(8*(d**(1/3)+1)**2/d**2 + 1/d**2, math.sqrt(qmax_small)/d**2)
    inv = (1+math.log(m))/2**(s+2)
    tail += m*per + inv
print('tail s>=12 bound:',tail)
print('TOTAL capacity bound:',tot+tail,' delta =',1-tot-tail)

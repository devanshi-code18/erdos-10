# CHECK (exact, deterministic rule; the run itself is the certificate):
# 3-avoidance for S = {odd primes <= Z} cup {q : ord_q(2) <= D}. Exponent triples 1<=t1<t2<t3<=E are listed in a fixed
# pseudo-random order (seed). For each residue choice c at S0 = first s0 primes of S, B(c) = first BS listed triples avoiding c
# at every q in S0. Check: sum_{q in S \ S0} (max number of members of B(c) in one residue class mod q) < |B(c)|.
# Then for any residues at S \ S0 some member of B(c) survives, so it avoids all of S.
import itertools, random, sys
from collections import Counter
Z,D,s0,E,BS,seed=map(int,sys.argv[1:7])
def isp(q): return q>1 and all(q%p for p in range(2,int(q**.5)+1))
def factor(n):
    out=set(); p=3
    while p*p<=n:
        while n%p==0: out.add(p); n//=p
        p+=2
    if n>1: out.add(n)
    return out
S=set(q for q in range(3,Z+1) if isp(q))
for d in range(2,D+1): S|=factor(2**d-1)
S=sorted(S); S0=S[:s0]; S1=S[s0:]
tup=list(itertools.combinations(range(1,E+1),3)); random.Random(seed).shuffle(tup)
r0=[tuple(sum(pow(2,a,q) for a in t)%q for q in S0) for t in tup]
r1=[tuple(sum(pow(2,a,q) for a in t)%q for q in S1) for t in tup]
worst=10**9; ncomb=0
for c in itertools.product(*[range(q) for q in S0]):
    B=[]
    for i in range(len(tup)):
        if all(r0[i][j]!=c[j] for j in range(s0)):
            B.append(i)
            if len(B)==BS: break
    assert len(B)==BS, ("too few candidates", c)
    tot=sum(max(Counter(r1[i][j] for i in B).values()) for j in range(len(S1)))
    worst=min(worst,BS-tot); ncomb+=1
    assert tot<BS, ("fails", c, tot)
print("OK 3-avoidance: S =",S,"|S| =",len(S),"S0 =",S0,"combos",ncomb,"bundle",BS,"min slack",worst)

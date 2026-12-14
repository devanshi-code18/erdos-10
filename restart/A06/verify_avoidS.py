# Independent verifier for avoid_k{k}_D{D}.json: k-avoidance for the listed prime set S.
import json, itertools, sys
d=json.load(open(sys.argv[1])); k=d['k']; S=d['S']; S0=d['S0']; S1=[q for q in S if q not in S0]; B=d['bundles']
def isp(q): return q>1 and all(q%p for p in range(2,int(q**.5)+1))
assert all(isp(q) for q in S)
s=lambda t,q: sum(pow(2,a,q) for a in t)%q
for b in B:
    assert len(b)==len(S1)+1 and all(len(set(t))==k and min(t)>=1 for t in b)
    for q in S1: assert len({s(t,q) for t in b})==len(b)
for c in itertools.product(*[range(q) for q in S0]):
    assert any(all(s(t,q)!=c[i] for t in b for i,q in enumerate(S0)) for b in B)
from math import lcm
def order(q):
    e,x=1,2%q
    while x!=1: x=x*2%q; e+=1
    return e
M=1
for q in S: M=lcm(M,order(q))
print("OK",k,"-avoidance for S =",S,"| bundles",len(B),"| M_S =",M,"| max exponent",max(max(t) for b in B for t in b))

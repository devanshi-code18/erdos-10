# k-avoidance certificate with multiplicities: for each residue choice at S0 some bundle B avoids S0 entirely, and
# sum_{q in S1} mult_q(B) < |B|, where mult_q(B) = max number of members of B sharing one residue mod q.
# Then any residues at S1 exclude at most sum mult_q(B) members, so one member of B avoids all of S.
import itertools, random, sys, json
from collections import Counter
k=int(sys.argv[1]); zmax=int(sys.argv[2]); D=int(sys.argv[3]); s0n=int(sys.argv[4]); E=int(sys.argv[5]); seed=int(sys.argv[6])
def isp(q): return q>1 and all(q%p for p in range(2,int(q**.5)+1))
def factor(n):
    out=set(); p=3
    while p*p<=n:
        while n%p==0: out.add(p); n//=p
        p+=2
    if n>1: out.add(n)
    return out
S=set(q for q in range(3,zmax+1) if isp(q))
for d in range(2,D+1): S|=factor(2**d-1)
S=sorted(S); S0=S[:s0n]; S1=S[s0n:]
print("S",len(S),S,"S0",S0,flush=True)
random.seed(seed)
tup=list(itertools.combinations(range(1,E+1),k))
res={t:tuple(sum(pow(2,a,q) for a in t)%q for q in S) for t in tup}
combos=list(itertools.product(*[range(q) for q in S0])); i0=len(S0); n1=len(S1)
def avoids(B,c): return all(res[t][i]!=c[i] for t in B for i in range(i0))
def slack(B):
    return len(B)-sum(max(Counter(res[t][i0+j] for t in B).values()) for j in range(n1))
uncovered=set(combos); bundles=[]
while uncovered:
    c=next(iter(uncovered))
    cand=[t for t in tup if all(res[t][i]!=c[i] for i in range(i0))]
    best=None
    cap=[2 if S1[j]<=4*len(S1)//3 else 1 for j in range(n1)]
    target=1+sum(cap)
    for _ in range(30):
        random.shuffle(cand); B=[]; cnt=[Counter() for _ in range(n1)]
        for t in cand:
            if all(cnt[j][res[t][i0+j]]<cap[j] for j in range(n1)):
                B.append(t)
                for j in range(n1): cnt[j][res[t][i0+j]]+=1
                if len(B)==target: break
        if len(B)==target and slack(B)>=1:
            cov={cc for cc in uncovered if avoids(B,cc)}
            if best is None or len(cov)>len(best[1]): best=(B,cov)
    assert best,("no bundle",c)
    bundles.append(best[0]); uncovered-=best[1]
    if len(bundles)%50==0: print(len(bundles),len(uncovered),flush=True)
for B in bundles: assert slack(B)>=1
for c in combos: assert any(avoids(B,c) for B in bundles)
json.dump(dict(k=k,S=S,S0=S0,bundles=bundles),open(f"avoid2_k{k}_z{zmax}_D{D}.json","w"))
print("OK k",k,"z",zmax,"D",D,"primes",len(S),"bundles",len(bundles))

# Generalized bundle certificate: k-avoidance for an explicit finite set S of odd primes.
# For each residue choice at S0 some bundle avoids S0 entirely; inside a bundle the sums are pairwise distinct mod
# each q in S1, and |bundle| > |S1|, so S1 forbids at most |S1| members.
import itertools, random, sys, json
k=int(sys.argv[1]); D=int(sys.argv[2]); s0n=int(sys.argv[3]); E=int(sys.argv[4]); seed=int(sys.argv[5])
def isp(q): return q>1 and all(q%p for p in range(2,int(q**.5)+1))
def factor(n):
    out=set(); p=3
    while p*p<=n:
        while n%p==0: out.add(p); n//=p
        p+=2
    if n>1: out.add(n)
    return out
S=set(q for q in range(3,38) if isp(q))
for d in range(2,D+1): S|=factor(2**d-1)
S=sorted(S); S0=S[:s0n]; S1=S[s0n:]; B=len(S1)+1
print("S",S,"S0",S0,"bundle size",B,flush=True)
random.seed(seed)
tup=list(itertools.combinations(range(1,E+1),k))
res={t:tuple(sum(pow(2,a,q) for a in t)%q for q in S) for t in tup}
combos=list(itertools.product(*[range(q) for q in S0]))
i0=len(S0)
uncovered=set(combos); bundles=[]
def avoids(Bd,c): return all(res[t][i]!=c[i] for t in Bd for i in range(i0))
while uncovered:
    c=next(iter(uncovered))
    cand=[t for t in tup if all(res[t][i]!=c[i] for i in range(i0))]
    best=None
    for _ in range(40):
        random.shuffle(cand); Bd=[]; used=[set() for _ in S1]
        for t in cand:
            if all(res[t][i0+j] not in used[j] for j in range(len(S1))):
                Bd.append(t)
                for j in range(len(S1)): used[j].add(res[t][i0+j])
                if len(Bd)==B: break
        if len(Bd)==B:
            cov={cc for cc in uncovered if avoids(Bd,cc)}
            if best is None or len(cov)>len(best[1]): best=(Bd,cov)
    assert best, ("no bundle for",c)
    bundles.append(best[0]); uncovered-=best[1]
    if len(bundles)%20==0: print(len(bundles),len(uncovered),flush=True)
for Bd in bundles:
    assert len(Bd)==B
    for j in range(len(S1)): assert len({res[t][i0+j] for t in Bd})==B
for c in combos: assert any(avoids(Bd,c) for Bd in bundles)
json.dump(dict(k=k,S=S,S0=S0,bundles=bundles),open(f"avoid_k{k}_D{D}.json","w"))
print("OK k",k,"D",D,"primes",len(S),"bundles",len(bundles))

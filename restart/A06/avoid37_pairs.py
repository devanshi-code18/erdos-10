# CHECK: three distinct positive exponents avoid arbitrary forbidden residues at all odd primes <= 37.
# Certificate: bundles of 8 triples. For each of the 1155 residue choices at 3,5,7,11 some bundle
# avoids all four; within each bundle the 8 sums are pairwise distinct mod every q in 13..37,
# so each such q forbids at most one member: 7 primes forbid <= 7 of 8.
import itertools, random, sys
S0 = [3,5,7,11]; S1 = [13,17,19,23,29,31,37]
def s(t,q): return sum(pow(2,a,q) for a in t) % q
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
E = 60
triples = [t for t in itertools.combinations(range(1,E+1),2)]
combos = list(itertools.product(*[range(q) for q in S0]))
def good_bundle(B):
    for q in S1:
        if len({s(t,q) for t in B}) < len(B): return False
    return True
def avoids(B,c):
    return all(s(t,q)!=c[i] for t in B for i,q in enumerate(S0))
# a bundle is determined by its residue vector at S0 per member; build bundles greedily for uncovered combos
uncovered = set(combos); bundles=[]
while uncovered:
    c = next(iter(uncovered))
    cand = [t for t in triples if all(s(t,q)!=c[i] for i,q in enumerate(S0))]
    random.shuffle(cand)
    best=None
    for _ in range(300):
        B=[]
        for t in cand:
            if all(len({s(x,q) for x in B+[t]})==len(B)+1 for q in S1):
                B.append(t)
                if len(B)==8: break
        if len(B)==8:
            cov = {cc for cc in uncovered if avoids(B,cc)}
            if best is None or len(cov)>len(best[1]): best=(B,cov)
        random.shuffle(cand)
    assert best, c
    bundles.append(best[0]); uncovered -= best[1]
# independent verification
for B in bundles: assert len(B)==8 and good_bundle(B) and all(len(set(t))==2 and min(t)>=1 for t in B)
for c in combos: assert any(avoids(B,c) for B in bundles)
import json; json.dump(bundles,open("avoid37_pairs_cert.json","w")); print("bundles",len(bundles))

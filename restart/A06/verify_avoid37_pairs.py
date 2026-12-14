# Independent verifier for avoid37_pairs_cert.json (no search). Claim: for every choice of forbidden
# residues r_q mod q at all odd primes q<=37, some certificate pair t of distinct positive
# exponents has sum_i 2^{t_i} != r_q (mod q) for every such q.
import json, itertools
B = json.load(open("avoid37_pairs_cert.json"))
S0=[3,5,7,11]; S1=[13,17,19,23,29,31,37]
assert sorted(S0+S1)==[q for q in range(3,38) if all(q%p for p in range(2,q))]
s=lambda t,q: sum(pow(2,a,q) for a in t)%q
for b in B:
    assert len(b)==8 and all(len(set(t))==2 and min(t)>=1 for t in b)
    for q in S1: assert len({s(t,q) for t in b})==8   # each q in S1 forbids <=1 member
for c in itertools.product(*[range(q) for q in S0]):
    assert any(all(s(t,q)!=c[i] for t in b for i,q in enumerate(S0)) for b in B)
print("OK: 2-avoidance through 37 verified;", len(B), "bundles; max exponent", max(max(t) for b in B for t in b))

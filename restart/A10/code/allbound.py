# allbound.py: lower bound for min over ALL residue classes n of the normalized three-power local density w.r.t.
# ALL odd primes q with ord_q(2) <= T.  Core = primes with ord | Lambda0, exact minimum S_core from bb.c (with its
# deferred union bound).  Every other prime q: conditional kill
#   kc_q = max_{rho in (Z/g)^3, r} P[ 2^a+2^b+2^c ≡ r (q) | (a,b,c) ≡ rho mod g ],  g = gcd(ord_q, Lambda0),
# which bounds P[killed by q | residues mod Lambda0]. Then
#   P(survive all) >= S_core - sum_q P(survive core and killed by q) >= S_core (1 - sum_q kc_q),
#   sigma_min >= S_core (1 - sum kc_q) / prod_{all q}(1 - 1/q).
import sys, math, sympy
from collections import Counter
T = int(sys.argv[1]); Lam0 = int(sys.argv[2]); S_core = float(sys.argv[3])  # S_core: unnormalized survival from bb
core_primes = [int(x) for x in sys.argv[4].split(',')]
allq = []
for m in range(2, T+1):
    for q in sympy.factorint(2**m - 1):
        if q > 2 and sympy.n_order(2, q) == m: allq.append((q, m))
core = set(core_primes)
assert all((m % 1 == 0) for q, m in allq)
missing = [q for q, m in allq if Lam0 % m == 0 and q not in core]
assert not missing, f"core must contain all primes with order | Lambda0: missing {missing}"
def kc(q, d, g):
    pw = [pow(2, a, q) for a in range(d)]
    best = 0
    cnt = Counter()
    for a in range(d):
        for b in range(d):
            s = pw[a] + pw[b]
            for c in range(d):
                cnt[(a % g, b % g, c % g, (s + pw[c]) % q)] += 1
    return max(cnt.values()) / (d // g)**3
tot = 0.0; rows = []
for q, m in allq:
    if q in core: continue
    g = math.gcd(m, Lam0)
    k = kc(q, m, g); tot += k; rows.append((q, m, g, k))
norm = math.prod(1 - 1/q for q, m in allq)
print(f"T={T} Lambda0={Lam0}: {len(allq)} primes, {len(rows)} outside core; sum of conditional kills = {tot:.5f}")
for q, m, g, k in sorted(rows, key=lambda r: -r[3])[:12]:
    print(f"   q={q} ord={m} g={g} kc={k:.5f} (1/q={1/q:.5f})")
print(f"sigma_3 min over all classes >= {S_core*(1-tot)/norm:.5f}  (S_core={S_core})")

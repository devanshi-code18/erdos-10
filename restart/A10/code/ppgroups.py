# ppgroups.py: rigorous lower bound for the minimum, over all residue classes n, of the normalized three-power
# local density sigma_3(n; Q) when Q = all odd primes q with ord_q(2) a prime power <= T.
# Groups G_p (orders powers of p) depend on exponents mod Lambda_p (p-powers), independent across p (CRT), so
# min sigma over Q = prod_p min sigma over G_p.  Per group: exact minimum on a base subset (exhaustive, via
# ./localmin) and a union bound for the remaining primes:
#   S_G(r) >= S_base^min - sum_{q in rest} kappa_q,  kappa_q = max_r #{(a,b,c) mod d_q : 2^a+2^b+2^c ≡ r (q)}/d_q^3,
#   sigma_G >= (S_base^min - sum kappa_q) / prod_{q in G} (1 - 1/q).
import sympy, subprocess, sys, math
from collections import Counter
T = int(sys.argv[1]) if len(sys.argv) > 1 else 64
def ordq(q):
    return sympy.n_order(2, q)
def is_pp(m):
    f = sympy.factorint(m); return len(f) == 1
prim = {}  # order -> list of primes with that exact order
for m in range(2, T+1):
    if not is_pp(m): continue
    for q in sympy.factorint(2**m - 1):
        if q > 2 and ordq(q) == m: prim.setdefault(m, []).append(q)
groups = {}
for m, qs in prim.items():
    p = list(sympy.factorint(m))[0]
    groups.setdefault(p, []).extend((q, m) for q in qs)
def kappa(q, d):
    pw = [pow(2, a, q) for a in range(d)]
    c = Counter()
    for a in range(d):
        for b in range(d):
            s = pw[a] + pw[b]
            for e in range(d):
                c[(s + pw[e]) % q] += 1
    return max(c.values()) / d**3
def localmin_exact(qs):
    out = subprocess.run(['./localmin', '3'] + [str(q) for q in qs], capture_output=True, text=True).stdout
    for line in out.splitlines():
        if line.startswith('mean sigma'):
            return float(line.split('min sigma=')[1].split()[0])
    raise RuntimeError(out)
total = 1.0
rows = []
for p in sorted(groups):
    G = sorted(groups[p])
    qs = [q for q, m in G]
    # base: greedily take primes while product <= 4e8 and Lambda^3 <= 3e9
    base = []; prod = 1; lam = 1
    for q, m in G:
        nl = lam * m // math.gcd(lam, m)
        if prod * q <= 4e8 and nl**3 <= 3e9:
            base.append(q); prod *= q; lam = nl
    rest = [(q, m) for q, m in G if q not in base]
    norm_base = math.prod(1 - 1/q for q in base)
    if base:
        sig_base = localmin_exact(base); S_base = sig_base * norm_base
    else:
        S_base = 1.0
    kap = sum(kappa(q, m) for q, m in rest)
    norm_all = math.prod(1 - 1/q for q in qs)
    sig_lower = (S_base - kap) / norm_all
    total *= sig_lower
    rows.append((p, qs, base, S_base, kap, sig_lower))
    print(f"p={p}: primes {qs}  base {base}  S_base_min={S_base:.5f}  sum kappa(rest)={kap:.5f}  sigma_p >= {sig_lower:.5f}", flush=True)
print(f"T={T}: min over all classes of sigma_3(n; prime-power-order primes, order <= T) >= {total:.5f}")

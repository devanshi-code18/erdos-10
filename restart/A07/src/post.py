# Post-processing of the E_2 list (odd n with b°(n) >= 3).
# Recomputes b°(n) with gmpy2 (BPSW, GMP), derives b(n) and b(n+1) via Lemma 0, writes the
# dyadic table and the list of every n needing >= 4 powers.
# Usage: python3 post.py X E2files... > table ; writes runs/need4.txt
import sys, gmpy2
from gmpy2 import mpz

def s2(x): return bin(x).count("1")

def bodd_exact(n, start=0, maxw=10):
    """min s_2(m) over even m <= n-3 with n-m prime (odd primes only). Returns (w, m)."""
    nb = n.bit_length()
    from itertools import combinations
    for w in range(start, maxw + 1):
        best = None
        for c in combinations(range(1, nb), w):
            m = sum(1 << i for i in c)
            if m + 3 <= n and gmpy2.is_prime(n - m):
                return w, m
    return None, None

def main():
    X = int(sys.argv[1])
    E = set()
    for f in sys.argv[2:]:
        for line in open(f):
            if line.strip() and not line.startswith('#'):
                E.add(int(line.split()[0]))
    E = sorted(n for n in E if n < X)
    rows = []
    for n in E:
        w0, _ = bodd_exact(n, 0, 2)
        assert w0 is None, ("not an exception", n)
        w, m = bodd_exact(n, 3, 10)
        bn = min(w, s2(n - 2))
        bn1 = min(1 + w, s2(n - 1))
        rows.append((n, w, m, bn, bn1))
    with open('need4.txt', 'w') as f:
        f.write("# N b(N) parity  | from odd n=N or N-1 in E_2: b°(n) witness_m p=n-m\n")
        for n, w, m, bn, bn1 in rows:
            if bn >= 4 and n < X:
                f.write(f"{n} {bn} odd | {n} {w} {m} {n-m}\n")
            if bn1 >= 4 and n + 1 <= X:
                f.write(f"{n+1} {bn1} even | {n} {w} {m} {n-m}\n")
    # dyadic table
    print("k  #E2(odd b°>=3)  #b°>=4  #need4(b=4)  #need>=5  in [2^k,2^(k+1))")
    import math
    kmax = X.bit_length()
    for k in range(1, kmax):
        lo, hi = 1 << k, 1 << (k + 1)
        if lo >= X: break
        e2 = [r for r in rows if lo <= r[0] < hi]
        e3 = [r for r in e2 if r[1] >= 4]
        need = [r[0] for r in rows if r[3] >= 4 and lo <= r[0] < hi] + [r[0] + 1 for r in rows if r[4] >= 4 and lo <= r[0] + 1 < hi and r[0] + 1 <= X]
        need4 = len([1 for r in rows if (r[3] == 4 and lo <= r[0] < hi)]) + len([1 for r in rows if r[4] == 4 and lo <= r[0] + 1 < hi and r[0] + 1 <= X])
        need5 = len(need) - need4
        if e2 or need:
            print(f"{k} {len(e2)} {len(e3)} {need4} {need5}")
    print(f"# total E2={len(rows)}  b°>=4: {sum(r[1]>=4 for r in rows)}  b°-distribution: " + str({w: sum(r[1]==w for r in rows) for w in set(r[1] for r in rows)}))
    print(f"# even N needing 4 lost because s_2(N-2) <= 3: {sum(1 for r in rows if r[4] < 4)}; odd n in E2 with b(n) < b°(n): {sum(1 for r in rows if r[3] < r[1])}")

if __name__ == "__main__":
    main()

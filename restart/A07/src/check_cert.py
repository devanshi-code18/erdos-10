# Independent checker for cert.py output.  Pure Python integers, no external libraries.
# For each line "n w m p f_1 ... f_r" verifies:
#  (1) n odd; the f_i are in bijection with the sorted list of even m_i <= n-3 with s_2(m_i) <= 2,
#      and 1 < f_i < n - m_i, f_i | n - m_i   (so b°(n) >= 3: no odd prime n - p of weight <= 2);
#  (2) s_2(m) = w, m even, p = n - m, and p is prime (trial division by 2,3,5,... up to isqrt(p),
#      or with --mr the deterministic Miller-Rabin set {2,3,5,7,11,13,17}, valid for p < 341550071728321);
#  (3) consequences via Lemma 0: b°(n) = w if w = 3 (checked by (1),(2)); b(n+1) = min(1+w, s_2(n-1)),
#      b(n) = min(w, s_2(n-2)).  Prints the N with b(N) >= 4.
import sys
from math import isqrt
from itertools import combinations

def s2(x): return bin(x).count("1")

def prime_td(p):
    if p < 2: return False
    if p % 2 == 0: return p == 2
    r = isqrt(p)
    q = 3
    while q <= r:
        if p % q == 0: return False
        q += 2
    return True

def prime_mr(p):
    assert p < 341550071728321
    if p < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17):
        if p % q == 0: return p == q
    d, s = p - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        x = pow(a, d, p)
        if x in (1, p - 1): continue
        for _ in range(s - 1):
            x = x * x % p
            if x == p - 1: break
        else:
            return False
    return True

def main():
    use_mr = "--mr" in sys.argv
    files = [a for a in sys.argv[1:] if not a.startswith("--")]
    ok = 0
    for fn in files:
        for line in open(fn):
            t = list(map(int, line.split()))
            n, w, m, p, fs = t[0], t[1], t[2], t[3], t[4:]
            assert n % 2 == 1 and n >= 3
            L = n.bit_length()
            ms = sorted(x for x in {0} | {1 << a for a in range(1, L)} | {(1 << a) + (1 << b) for a in range(2, L) for b in range(1, a)} if x + 3 <= n)
            assert len(ms) == len(fs), (n, len(ms), len(fs))
            for mi, f in zip(ms, fs):
                r = n - mi
                assert 1 < f < r and r % f == 0, (n, mi, f)
            assert m % 2 == 0 and s2(m) == w and p == n - m and p >= 3
            assert (prime_mr(p) if use_mr else prime_td(p)), (n, p)
            assert w == 3, (n, w)   # otherwise b° is only bounded, not determined
            bn, bn1 = min(w, s2(n - 2)), min(1 + w, s2(n - 1))
            if bn >= 4: print(n, bn)
            if bn1 >= 4: print(n + 1, bn1)
            ok += 1
    sys.stderr.write(f"checked {ok} certificates\n")

if __name__ == "__main__":
    main()

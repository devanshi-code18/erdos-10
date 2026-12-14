# Certificates for the E_2 list.  For every odd n in E_2 (no odd prime n - m with even m, s_2(m) <= 2):
#   line "n w m p f_1 f_2 ... f_r"
# where (m, p = n - m) is a weight-w representation (w = b°(n), p proved prime by trial division up to
# sqrt(p)), and f_i is the least prime factor of n - m_i for the i-th even m_i <= n - 3 with s_2(m_i) <= 2,
# the m_i listed in increasing order.  Checked by check_cert.py (pure Python).
# Usage: python3 cert.py E2file(s) > cert.txt
import sys, math, numpy as np, numba as nb

@nb.njit(cache=True)
def primes_upto(N):
    s = np.ones(N + 1, dtype=np.uint8); s[0] = 0; s[1] = 0
    i = 2
    while i * i <= N:
        if s[i]:
            s[i * i::i] = 0
        i += 1
    return np.nonzero(s)[0].astype(np.int64)

@nb.njit(cache=True)
def lpf(x, P):
    for q in P:
        if q * q > x:
            return x
        if x % q == 0:
            return q
    return -1  # table too short

@nb.njit(cache=True)
def factors_for(n, ms, P):
    out = np.empty(ms.shape[0], dtype=np.int64)
    for i in range(ms.shape[0]):
        out[i] = lpf(n - ms[i], P)
    return out

def cands(n, wmax):
    from itertools import combinations
    nb_ = n.bit_length()
    res = []
    for w in range(0, wmax + 1):
        for c in combinations(range(1, nb_), w):
            m = sum(1 << i for i in c)
            if m + 3 <= n:
                res.append(m)
    return sorted(res)

def main():
    E = set()
    for f in sys.argv[1:]:
        for line in open(f):
            if line.strip() and not line.startswith('#'):
                E.add(int(line.split()[0]))
    E = sorted(E)
    P = primes_upto(1 << 24)
    for n in E:
        ms = np.array(cands(n, 2), dtype=np.int64)
        fs = factors_for(n, ms, P)
        assert (fs > 0).all()
        bad = [int(m) for m, f in zip(ms, fs) if f == n - m]
        assert not bad, ("prime found, n not in E_2", n, bad)
        # witness of least weight >= 3 (smallest m within that weight)
        found = None
        for w in range(3, 12):
            for m in [x for x in cands_w(n, w)]:
                if lpf(n - m, P) == n - m:
                    found = (w, m); break
            if found: break
        w, m = found
        print(n, w, m, n - m, " ".join(map(str, fs.tolist())))

def cands_w(n, w):
    from itertools import combinations
    nb_ = n.bit_length()
    return sorted(m for m in (sum(1 << i for i in c) for c in combinations(range(1, nb_), w)) if m + 3 <= n)

if __name__ == "__main__":
    main()

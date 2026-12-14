"""Search an R-fold covering of Z/M by classes c_p mod t_p, t_p = ord_p(2), distinct odd primes p.
If found: every n with n = 2^{c_p} mod p (all p), n = 1 mod 2^{R+1} (handles a = 0), n odd, has
R distinct covering primes dividing n - 2^a for every a >= 1, hence Omega(n - 2^a) >= R+1 unless
n - 2^a equals a product of R covering primes (excluded for n - 2^a > (max p)^R).
Usage: python3 cover.py M R PMAX SEEDS
"""
import sys, random, math, json

def primes_upto(N):
    s = bytearray([1]) * (N + 1); s[0] = s[1] = 0
    for i in range(2, int(N ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(N + 1) if s[i]]

def order2(p, M, Mdivs):
    for d in Mdivs:
        if pow(2, d, p) == 1: return d
    return None

def main():
    M = int(sys.argv[1]); R = int(sys.argv[2]); PMAX = int(sys.argv[3]); SEEDS = int(sys.argv[4])
    Mdivs = sorted(d for d in range(1, M + 1) if M % d == 0)
    cands = []
    for p in primes_upto(PMAX)[1:]:
        if pow(2, M, p) != 1: continue
        t = order2(p, M, Mdivs)
        cands.append((t, p))
    have = set(t for t, p in cands)
    for d in Mdivs:
        if d not in (1, 6) and d not in have:
            cands.append((d, -d))   # abstract Zsigmondy primitive prime of order d (p < 0 marks it)
    cands.sort()
    dens = sum(1.0 / t for t, p in cands)
    print(f"(abstract Zsigmondy primes allowed for orders with no prime <= PMAX)")
    print(f"M={M} R={R}: {len(cands)} primes with ord | M, p <= {PMAX}; total density {dens:.4f}", flush=True)
    best = None
    for seed in range(SEEDS):
        rnd = random.Random(seed)
        order = cands[:]
        # small orders first, random tie-break / mild shuffle
        order.sort(key=lambda tp: (tp[0] * (1 + 0.3 * rnd.random()), tp[1]))
        cov = [0] * M
        choice = []
        for t, p in order:
            # gain of class r mod t
            bestr, bestg = None, 0
            gains = [0] * t
            for a in range(M):
                if cov[a] < R: gains[a % t] += 1
            mx = max(gains)
            if mx == 0: continue
            rs = [r for r in range(t) if gains[r] == mx]
            r = rnd.choice(rs)
            for a in range(r, M, t): cov[a] += 1
            choice.append((p, t, r))
            if min(cov) >= R: break
        deficit = sum(max(0, R - c) for c in cov)
        if best is None or deficit < best[0]: best = (deficit, choice)
        if deficit == 0:
            break
    deficit, choice = best
    print(f"best deficit {deficit}, primes used {len(choice)}")
    if deficit == 0:
        # verify exactly
        cov = [0] * M
        for p, t, r in choice:
            if p < 0:
                for a in range(r, M, t): cov[a] += 1
                continue
            assert pow(2, t, p) == 1 and all(pow(2, t // q, p) != 1 for q in set(f for f in range(2, t + 1) if t % f == 0 and all(f % g for g in range(2, int(f**0.5)+1))))
            for a in range(r, M, t): cov[a] += 1
        assert min(cov) >= R and len(set(p for p, _, _ in choice)) == len(choice)
        print("VERIFIED R-fold covering")
        json.dump({"M": M, "R": R, "classes": choice}, open(f"cover_M{M}_R{R}.json", "w"))

main()

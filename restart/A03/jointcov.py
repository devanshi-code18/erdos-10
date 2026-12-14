"""Joint covering for the k = 2, r = 2 obstruction.
Want n = 0 mod 4 with: (A) N = n-1: two distinct primes divide N - 2^b for every b >= 1;
(B) m = n/2 - 1 = (N-1)/2: some prime divides m - 2^c for every c >= 1.
A prime p with residue N_p = N mod p is credited on A at b = log2(N_p) mod t_p (if N_p in <2>) and on B at c with
2^{c+1} = N_p - 1 (if N_p - 1 in <2>). Greedy over primes with ord | M. Usage: python3 jointcov.py M PMAX SEEDS
"""
import sys, random, json

def primes_upto(N):
    s = bytearray([1]) * (N + 1); s[0] = s[1] = 0
    for i in range(2, int(N ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(3, N + 1) if s[i]]

def main():
    M = int(sys.argv[1]); PMAX = int(sys.argv[2]); SEEDS = int(sys.argv[3])
    divs = [d for d in range(1, M + 1) if M % d == 0]
    cands = []
    for p in primes_upto(PMAX):
        if pow(2, M, p) != 1: continue
        t = next(d for d in divs if pow(2, d, p) == 1)
        cands.append((t, p))
    cands.sort()
    print(f"M={M}: {len(cands)} primes, density {sum(1/t for t,p in cands):.3f}", flush=True)
    best = None
    for seed in range(SEEDS):
        rnd = random.Random(seed)
        order = sorted(cands, key=lambda tp: tp[0] * (1 + 0.3 * rnd.random()))
        A = [0] * M; B = [0] * M; choice = []
        for t, p in order:
            lg = {}; x = 1
            for j in range(t): lg[x] = j; x = x * 2 % p
            # options: residue N_p; A-class bA (or None), B-class cB (or None)
            opts = set()
            for b in range(t):
                Np = pow(2, b, p); c = None
                if (Np - 1) % p in lg: c = (lg[(Np - 1) % p] - 1) % t
                opts.add((Np, b, c))
            for j in range(t):
                Np = (pow(2, j, p) + 1) % p
                if Np == 0: continue
                b = lg.get(Np); opts.add((Np, b, (j - 1) % t))
            gA = [0] * t; gB = [0] * t
            for a in range(M):
                if A[a] < 2: gA[a % t] += 2 - A[a]
                if B[a] < 1: gB[a % t] += 2   # weight B a bit higher (single demand)
            bestv, bestopt = -1, None
            for Np, b, c in opts:
                v = (gA[b] if b is not None else 0) + (gB[c] if c is not None else 0)
                if v > bestv or (v == bestv and rnd.random() < 0.5): bestv, bestopt = v, (Np, b, c)
            if bestv <= 0: continue
            Np, b, c = bestopt
            if b is not None:
                for a in range(b, M, t): A[a] += 1
            if c is not None:
                for a in range(c, M, t): B[a] += 1
            choice.append((p, t, Np, b, c))
            if min(A) >= 2 and min(B) >= 1: break
        deficit = sum(max(0, 2 - x) for x in A) + sum(max(0, 1 - x) for x in B)
        if best is None or deficit < best[0]: best = (deficit, choice); print(f"seed {seed} deficit {deficit}", flush=True)
        if deficit == 0: break
    deficit, choice = best
    if deficit == 0:
        A = [0] * M; B = [0] * M
        for p, t, Np, b, c in choice:
            assert pow(2, t, p) == 1
            if b is not None:
                assert pow(2, b, p) == Np % p
                for a in range(b, M, t): A[a] += 1
            if c is not None:
                assert pow(2, c + 1, p) == (Np - 1) % p
                for a in range(c, M, t): B[a] += 1
        assert min(A) >= 2 and min(B) >= 1
        print("VERIFIED joint covering:", len(choice), "primes, max", max(c[0] for c in choice))
        json.dump({"M": M, "choice": choice}, open(f"jointcov_M{M}.json", "w"))

main()

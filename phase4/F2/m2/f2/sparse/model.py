#!/usr/bin/env python3
"""Cramér model with local factors for primes with one binary zero / three binary ones.
For each L: E1(L) = sum_j 2*prod_{3<=p<=Y, p not | c_j} p/(p-1) * [no small factor] / ln c_j  over c_j = 2^L-1-2^j,
            E3(L) likewise for c_a = 2^(L-1)+2^a+1.
Predicted P(no prime of that shape) = exp(-E).  Compare with observed c1zero / c3one and z,w from run file.
Usage: model.py run.jsonl
"""
import json, math, sys
Y = 2000
P = [p for p in range(3, Y) if all(p % q for q in range(2, int(p**0.5) + 1))]
EULER = 1.0
for p in P:
    EULER *= p / (p - 1)


DLOG = {}
ORD = {}
for p in P:
    d = {}; x = 1; k = 0
    while True:
        if x in d: break
        d[x] = k; x = 2 * x % p; k += 1
    DLOG[p] = d; ORD[p] = k

def E_shape(L, kind):
    lnc = L * math.log(2)
    bad = bytearray(L)
    for p in P:
        if kind == 'zero':
            target = (pow(2, L, p) - 1) % p      # need 2^j == 2^L - 1
        else:
            target = (-(pow(2, L - 1, p) + 1)) % p  # need 2^j == -(2^(L-1)+1)
        if target in DLOG[p]:
            j0 = DLOG[p][target]; o = ORD[p]
            for j in range(j0, L, o):
                bad[j] = 1
    cnt = sum(1 for j in range(1, L - 1) if not bad[j])
    return 2 * EULER * cnt / lnc

if __name__ == '__main__':
    R = sorted((json.loads(l) for l in open(sys.argv[1])), key=lambda r: r['L'])
    out = []
    for r in R:
        L = r['L']
        e1 = E_shape(L, 'zero'); e3 = E_shape(L, 'one')
        out.append((L, e1, r['c1zero'], r['z'], e3, r['c3one'], r['w']))
    # aggregate in bins
    bins = [(3, 100), (101, 500), (501, 1000), (1001, 2000), (2001, 4000), (4001, 6000)]
    print("bin        sumE1  obs#1zero  pred#L(z>=2) obs#L(z>=2) | sumE3 obs#3one pred#L(w>=4) obs#L(w>=4)")
    for a, b in bins:
        S = [o for o in out if a <= o[0] <= b]
        if not S: continue
        print(f"{a:5d}-{b:5d} {sum(o[1] for o in S):8.1f} {sum(o[2] for o in S):8d} {sum(math.exp(-o[1]) for o in S):10.1f} {sum(1 for o in S if o[3]>=2):10d} | "
              f"{sum(o[4] for o in S):8.1f} {sum(o[5] for o in S):7d} {sum(math.exp(-o[4]) for o in S):10.1f} {sum(1 for o in S if o[6]>=4):10d}")
    json.dump(out, open('model_out.json', 'w'))

#!/usr/bin/env python3
"""Exact (integer-arithmetic) recheck of the tilt l1-rate certificate.

Claim: for q = qn/qd, the dyadic majorant matrix M (2^m intervals) and a positive integer vector h satisfy
    sum_j M_ij h_j <= LAM * h_i   for all i,
with every entry M_ij >= sup |g| over the image interval (k0 + I_i)/2, where |g(t)|^2 = 1 - 4q(1-q) sin^2(pi t).
Then sup_v B_b(v) <= (max h/min h) LAM^b, so r*(q) <= log2 LAM. We check LAM^K < 2 for the target 1/K.
|g| is decreasing in ||t|| on [0,1/2], so sup over an interval is attained at the point with least ||t||.
Rigorous lower bound for sin(pi d): d <= 1/4: Taylor x - x^3/6 + x^5/120 - x^7/5040 at x = PI_LO d; d > 1/4: cos-Taylor 1 - y^2/2 + y^4/24 - y^6/720 at y = PI_HI (1/2 - d) (alternating-series lower bounds); PI_LO < pi < PI_HI.
Entries are stored as integers E with E/SCALE >= sqrt(1 - c*s_lo^2), c = 4q(1-q), checked by E^2 >= SCALE^2 * (1 - c s_lo^2) exactly.
Monotonicity: 4q(1-q) decreases as |q - 1/2| grows, so |g_q| increases pointwise and a certificate at q covers [1-q, q].
Usage: exact_cert.py m qn qd K
"""
import sys, math
from fractions import Fraction as Fr
m, qn, qd, K = map(int, sys.argv[1:5])
PNUM, PDEN = (int(x) for x in (sys.argv[5] if len(sys.argv)>5 else "1/1").split("/"))  # exponent p = PNUM/PDEN, PNUM/PDEN in {1, 3/2}
q = Fr(qn, qd); c = 4 * q * (1 - q)
n = 1 << m
SCALE = 1 << 60
PI_LO = Fr(314159265, 10**8)
PI_HI = Fr(314159266, 10**8)
def entry_upper(lo, hi):
    # lo, hi: Fractions in [0,1); least ||t|| over [lo,hi]
    if lo <= Fr(1, 2) <= hi: d = None
    if hi <= Fr(1, 2): d = lo
    elif lo >= Fr(1, 2): d = 1 - hi
    else: d = min(lo, 1 - hi)
    if d <= Fr(1, 4):
        x = PI_LO * d                      # x <= pi d, sin increasing on [0, pi/2]
        s_lo = x - x**3 / 6 + x**5 / 120 - x**7 / 5040   # sin x >= this for x >= 0
    else:
        y = PI_HI * (Fr(1, 2) - d)         # y >= pi(1/2 - d) >= 0
        s_lo = 1 - y**2 / 2 + y**4 / 24 - y**6 / 720     # cos y >= this; sin(pi d) = cos(pi(1/2-d)) >= cos y
    if s_lo < 0: s_lo = Fr(0)
    val2 = 1 - c * s_lo * s_lo          # >= sup |g|^2
    # integer E with E^2 >= SCALE^2 * val2
    # need integer E with (E/SCALE) >= val2^(p/2), p = PNUM/PDEN; check E^(2*PDEN) * den^PNUM >= SCALE^(2*PDEN) * num^PNUM
    num, den = val2.numerator, val2.denominator
    target = (num / den) ** (PNUM / (2 * PDEN))
    E = int(target * SCALE) + 2
    while E ** (2 * PDEN) * den ** PNUM < SCALE ** (2 * PDEN) * num ** PNUM: E += 1
    return min(E, SCALE)
rows = []
for i in range(n):
    ent = []
    for k0 in (0, 1):
        lo = Fr(k0 * n + i, 2 * n); hi = Fr(k0 * n + i + 1, 2 * n)
        j = (k0 * n + i) // 2
        ent.append((j, entry_upper(lo, hi)))
    rows.append(ent)
# float power iteration for h, then round to integers
hf = [1.0] * n
for _ in range(400):
    nh = [sum(E / SCALE * hf[j] for j, E in r) for r in rows]
    s = max(nh); hf = [x / s for x in nh]
H = [max(1, int(x * (1 << 40))) for x in hf]
# exact check: LAM = max_i (sum_j E_ij H_j) / (SCALE * H_i), as a Fraction
LAM = max(Fr(sum(E * H[j] for j, E in r), SCALE * H[i]) for i, r in enumerate(rows))
ok = LAM ** K < 2
print(f"p={PNUM}/{PDEN} q={qn}/{qd} m={m}: LAM={float(LAM):.7f}  log2 LAM={math.log2(float(LAM)):.5f}  target 1/{K}: LAM^{K} < 2 is {ok};  max h/min h = {max(H)/min(H):.3f}")

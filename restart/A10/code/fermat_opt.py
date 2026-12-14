# Analytic optimisation of the Fermat-level strategy for odd budget-2 failures (model heuristic, calibrated):
#   log2 E_S(L) ≈ L - 1 - sum_{j in S} c_j - rho*(4.16*L*f_L(S) + 8.3)
# f_L(S) = share of pairs 1<=a<b<=L with v_2(b-a) not in S (exact count), c_j = log2(smallest known prime factor of F_j).
import math, itertools
c = [math.log2(x) for x in [3,5,17,257,65537,641,274177,59649589127497217,1238926361552897,2424833,45592577,
     319489,114689,2710954639361]]
c.append(math.log2(116928085873074369829035993834596371340386703423373313))  # F_14 known factor
def f(L, S):
    tot = bad = 0
    for e in range(1, L):
        w = L - e; tot += w
        v = (e & -e).bit_length() - 1
        if v not in S: bad += w
    return bad / tot
def best(L, rho):
    J = min(len(c), L.bit_length())
    bestv = None
    for mask in range(1 << J):
        S = {j for j in range(J) if mask >> j & 1}
        v = L - 1 - sum(c[j] for j in S) - rho * (4.16 * L * f(L, S) + 8.3)
        if bestv is None or v > bestv[0]: bestv = (v, sorted(S))
    return bestv
import sys
rho = float(sys.argv[1]) if len(sys.argv) > 1 else 0.8
for L in [40, 46, 60, 80, 100, 150, 200, 300, 500, 1000, 2000, 5000, 10000]:
    v, S = best(L, rho)
    print(f"L={L:6d} log2E≈{v:9.1f} deficit={L-v:7.1f} best S={S}")

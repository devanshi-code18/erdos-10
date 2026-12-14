#!/usr/bin/env python3
"""Generate E6/UncondNumerics.lean (Theorem 8.12 table). Prints the Lean file to stdout."""
from fractions import Fraction as F
rho = F(789401, 1000000)
CAPS = {2: '0.0554900000000', 3: '0.0135980000000', 4: '0.0039920000000', 5: '0.0019712870695', 6: '0.0004788575168', 7: '0.0001350735213', 8: '0.0000451381000', 9: '0.0000181427049', 10: '0.0000072522426', 11: '0.0000033588049', 12: '0.0000017704397', 13: '0.0000010415000', 14: '0.0000006711043', 15: '0.0000004663596', 16: '0.0000003451547', 17: '0.0000002716615', 18: '0.0000002213140', 19: '0.0000001871299', 20: '0.0000001632297', 21: '0.0000001461384', 22: '0.0000001337157', 23: '0.0000001245970', 24: '0.0000001178856', 25: '0.0000001129274', 26: '0.0000001091930', 27: '0.0000001063921', 28: '0.0000001043119', 29: '0.0000001027927', 30: '0.0000001017145'}
ROWS = '2 & 67.540270 & --- & 72.218968\n3 & 56.056332 & 61.798301 & 61.523021\n4 & 44.147773 & 50.102053 & 49.797042\n5 & 32.978062 & 38.562917 & 38.179985\n6 & 23.422850 & 28.200456 & 27.751394\n7 & 15.997614 & 19.710232 & 19.302527\n8 & 10.605406 & 13.301510 & 12.969086\n9 & 6.883058 & 8.744232 & 8.496180\n10 & 4.403053 & 5.643056 & 5.469187\n11 & 2.789965 & 3.596509 & 3.479759\n12 & 1.757020 & 2.273493 & 2.197208\n13 & 1.102186 & 1.429603 & 1.380625\n14 & 0.689699 & 0.895942 & 0.864844\n15 & 0.430913 & 0.560306 & 0.540698\n16 & 0.268968 & 0.349941 & 0.337632\n17 & 0.167784 & 0.218376 & 0.210670\n18 & 0.104627 & 0.136206 & 0.131390\n19 & 0.065229 & 0.084928 & 0.081922\n20 & 0.040663 & 0.052946 & 0.051070\n21 & 0.025348 & 0.033005 & 0.031835\n22 & 0.015802 & 0.020575 & 0.019845\n23 & 0.009852 & 0.012827 & 0.012372\n24 & 0.006144 & 0.007998 & 0.007714\n25 & 0.003833 & 0.004988 & 0.004811\n26 & 0.002392 & 0.003113 & 0.003002\n27 & 0.001495 & 0.001944 & 0.001875\n28 & 0.000936 & 0.001215 & 0.001172\n29 & 0.000587 & 0.000761 & 0.000735\n30 & 0.000370 & 0.000478 & 0.000462'

def Lr(x):
    x = F(x)
    if x.denominator == 1: return f"({x.numerator} : ℝ)"
    return f"({x.numerator} / {x.denominator} : ℝ)"
def f(D, c, k):
    x = D + c * rho**(2 * k - 2); return x / (1 + x)
tab = {}
for line in ROWS.split("\n"):
    p = [x.strip() for x in line.split("&")]
    tab[int(p[0])] = (F(p[1]), None if p[2] == '---' else F(p[2]), F(p[3]))
for k in range(2, 31):
    D = F(CAPS[k])
    assert f(D, F(325, 100), k) * 100 <= tab[k][0]
    assert f(D, F(40826, 10000), k) * 100 <= tab[k][2]
    if k >= 3:
        assert (f(D, F(325, 100), k) + f(F(CAPS[k - 1]), F(325, 100), k - 1)) / 2 * 100 <= tab[k][1]
HDR = open(__file__.replace("gen_uncond_table.py", "uncond_header.lean")).read()
parts = []
for k in range(2, 31):
    cap = F(CAPS[k]); v325, vall, v4 = tab[k]
    parts.append(f'''/-- `k = {k}`, odd, `c = 3.25`: `≤ {float(v325)}%`. -/
theorem odd325_k{k} {{Δ : ℝ}} (h0 : 0 ≤ Δ) (h : Δ ≤ {Lr(cap)}) :
    uncondF Δ (325 / 100) {k} ≤ {Lr(v325/100)} :=
  table_step {k} h0 h (by norm_num) (by unfold uncondF rhoU; norm_num)

/-- `k = {k}`, odd, `c = 4.0826`: `≤ {float(v4)}%`. -/
theorem odd40826_k{k} {{Δ : ℝ}} (h0 : 0 ≤ Δ) (h : Δ ≤ {Lr(cap)}) :
    uncondF Δ (40826 / 10000) {k} ≤ {Lr(v4/100)} :=
  table_step {k} h0 h (by norm_num) (by unfold uncondF rhoU; norm_num)
''')
    if k >= 3:
        capm = F(CAPS[k-1])
        parts.append(f'''/-- `k = {k}`, all integers, `c = 3.25`: `(F_{k} + F_{k-1})/2 ≤ {float(vall)}%`. -/
theorem all325_k{k} {{Δ Δ' : ℝ}} (h0 : 0 ≤ Δ) (h : Δ ≤ {Lr(cap)}) (h0' : 0 ≤ Δ') (h' : Δ' ≤ {Lr(capm)}) :
    (uncondF Δ (325 / 100) {k} + uncondF Δ' (325 / 100) {k-1}) / 2 ≤ {Lr(vall/100)} := by
  have a := table_step {k} h0 h (by norm_num) (le_refl (uncondF {Lr(cap)} (325 / 100) {k}))
  have b := table_step {k-1} h0' h' (by norm_num) (le_refl (uncondF {Lr(capm)} (325 / 100) {k-1}))
  have e : (uncondF {Lr(cap)} (325 / 100) {k} + uncondF {Lr(capm)} (325 / 100) {k-1}) / 2 ≤ {Lr(vall/100)} := by
    unfold uncondF rhoU; norm_num
  linarith
''')
FOOT = """
/-- **The headline values at `k = 10`**: `4.4031%` (`c = 3.25`) and `5.4692%` (`c = 4.0826`). -/
theorem headline_k10 {Δ : ℝ} (h0 : 0 ≤ Δ) (h : Δ ≤ CAP10) :
    uncondF Δ (325 / 100) 10 ≤ 44031 / 1000000 ∧ uncondF Δ (40826 / 10000) 10 ≤ 54692 / 1000000 := by
  constructor
  · exact (odd325_k10 h0 h).trans (by norm_num)
  · exact (odd40826_k10 h0 h).trans (by norm_num)

end Erdos10.Uncond
""".replace("CAP10", Lr(F(CAPS[10])))
import sys
sys.stdout.write(HDR + "\n".join(parts) + FOOT)

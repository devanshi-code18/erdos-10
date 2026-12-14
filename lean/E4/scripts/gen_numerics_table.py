#!/usr/bin/env python3
"""Generate E4/NumericsTable.lean: certified bounds for the e_RH(lambda) table of Theorem 6.9.

For each lambda: a lower witness theta (admissible, e(theta) >= v - 1/20000), a subdivision of
theta in (0, min(1/2, 2 lambda)] with one certified upper bound for H2 per interval, and the H2(lambda)
comparison row. All numbers are exact rationals; Lean re-checks every inequality.
"""
from fractions import Fraction as F
import math

N = 14
L2lo = F(287209, 414355) - F(1, 10**10)
L2hi = F(287209, 414355) + F(1, 10**10)

def H2f(a):
    return -(a * math.log2(a) + (1 - a) * math.log2(1 - a))

def S_of(t):
    return sum(t**(i + 1) / (i + 1) - (-t)**(i + 1) / (i + 1) for i in range(N))

def tk(q):
    k = max(0, round(-math.log2(float(q))))
    m = q * 2**k
    t = (m - 1) / (m + 1)
    assert q == (1 + t) / (1 - t) / 2**k
    return t, abs(t), k

_cache = {}
def logbounds(q):
    q = F(q)
    if q not in _cache:
        t, r, k = tk(q)
        S = S_of(t); err = 2 * r**(N + 1) / (1 - r)
        _cache[q] = (t, r, k, S - err - k * L2hi, S + err - k * L2lo)
    return _cache[q]

def ceil_grid(x, g=10**12): return F(-((-x.numerator * g) // x.denominator), g)
def aF(lam, th): return (lam - th / 2) / (1 - th)

def Hp_upper(a):
    loA = logbounds(a)[3]; loB = logbounds(1 - a)[3]
    return ceil_grid((-(a * loA) - (1 - a) * loB) / L2lo)

def c_of(lam, th):
    a = (lam - th / 2) / (1 - th)
    return (1 - th) * H2f(a) - (1 - 2 * th)

def boundary(lam):
    pts = [0.5 * i / 20000 for i in range(1, 20001)]
    prev = None
    for th in pts:
        a = (lam - th / 2) / (1 - th)
        if a <= 0 or a > 0.5: prev = None; continue
        c = c_of(lam, th)
        if prev is not None and prev[1] <= 0 < c:
            lo, hi = prev[0], th; break
        prev = (th, c)
    for _ in range(200):
        mid = (lo + hi) / 2
        if c_of(lam, mid) > 0: hi = mid
        else: lo = mid
    return hi

def subdiv_exact(lam, U):
    top = min(F(1, 2), 2 * lam)
    pts = [F(0)]; Hps = []; kinds = []
    p = F(0)
    while p < top:
        Hp = Hp_upper(aF(lam, p))
        def okq(q):
            if (1 - q) * Hp - (1 - 2 * q) < 0: return 1
            if q + (1 - q) * Hp <= U: return 2
            return 0
        if okq(top):
            q = top
        else:
            lo, hi = float(p), float(top)
            def okf(x):
                return (1 - x) * float(Hp) - (1 - 2 * x) < -1e-12 or x + (1 - x) * float(Hp) <= float(U) - 1e-12
            for _ in range(80):
                mid = (lo + hi) / 2
                if okf(mid): lo = mid
                else: hi = mid
            q = F(math.floor(lo * 1e9), 10**9)
            while q > p and not okq(q): q -= F(1, 10**9)
            assert q > p
        kinds.append(okq(q)); Hps.append(Hp); pts.append(q); p = q
    return pts, Hps, kinds

def L(x):
    x = F(x)
    if x.denominator == 1: return f"({x.numerator} : ℝ)" if x >= 0 else f"(-{-x.numerator} : ℝ)"
    if x < 0: return f"(-{-x.numerator} / {x.denominator} : ℝ)"
    return f"({x.numerator} / {x.denominator} : ℝ)"

def tag(lam): return str(lam.numerator * 1000 // lam.denominator).zfill(3)

def gen_cert(name, lam, p, Hp):
    a = aF(lam, p); b = 1 - a
    tA, rA, kA, _, _ = logbounds(a); tB, rB, kB, _, _ = logbounds(b)
    return f"""lemma {name} : binEntropy (aF {L(lam)} {L(p)}) ≤ {L(Hp)} * (287209 / 414355 - 1 / 10 ^ 10) := by
  have ha : aF {L(lam)} {L(p)} = {L(a)} := by unfold aF; norm_num
  rw [ha]
  have hA := log_lower {L(a)} {L(tA)} {L(rA)} {kA} {N} (by norm_num)
    (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  have hB := log_lower {L(b)} {L(tB)} {L(rB)} {kB} {N} (by norm_num)
    (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  have hb : (1 : ℝ) - {L(a)} = {L(b)} := by norm_num
  rw [← hb] at hB
  have key := binEntropy_le_of {L(a)} _ _ (by norm_num) (by norm_num) hA hB
  norm_num [Finset.sum_range_succ] at key ⊢
  linarith
"""

def gen_upper(lam, v, SUB):
    pts, Hps, kinds, U = SUB[lam]
    tg = tag(lam)
    out = []
    for i, (p, Hp) in enumerate(zip(pts[:-1], Hps)):
        out.append(gen_cert(f"cert_{tg}_{i}", lam, p, Hp))
    top = pts[-1]
    lines = [f"""/-- `e(ϑ) ≤ {float(U)}` for every admissible `ϑ` at `λ = {float(lam)}` ({len(Hps)} intervals) -/
theorem eRH_upper_{tg} : ∀ ϑ : ℝ, feasible {L(lam)} ϑ → eF {L(lam)} ϑ ≤ {L(U)} := by
  intro ϑ hf
  have hf' := hf
  obtain ⟨h0, h1, ha0, -, -⟩ := hf'
  have htop : ϑ ≤ {L(top)} := by"""]
    if top == F(1, 2):
        lines.append("    linarith")
    else:
        lines.append("""    unfold aF at ha0
    have : 0 < 1 - ϑ := by linarith
    have := (div_pos_iff_of_pos_right this).1 ha0
    linarith""")
    n = len(Hps)
    for i in range(n):
        p, q, Hp, kd = pts[i], pts[i + 1], Hps[i], kinds[i]
        hp = "h0.le" if i == 0 else f"hlt{i - 1}.le"
        chk = "Or.inl (by norm_num)" if kd == 1 else "Or.inr (by norm_num)"
        step = (f"interval_step {L(lam)} {L(p)} {L(q)} {L(Hp)} {L(U)} ϑ (by norm_num) (by norm_num) "
                f"{hp} HQ (by norm_num) (by norm_num) cert_{tg}_{i} ({chk}) hf")
        if i < n - 1:
            lines.append(f"  rcases le_or_gt ϑ {L(q)} with hle{i} | hlt{i}")
            lines.append(f"  · exact {step.replace('HQ', f'hle{i}')}")
        else:
            lines.append(f"  exact {step.replace('HQ', 'htop')}")
    out.append("\n".join(lines) + "\n")
    return "\n".join(out)

def gen_lower2(lam, v, th):
    a0 = aF(lam, th); b0 = 1 - a0
    tA, rA, kA, _, _ = logbounds(a0); tB, rB, kB, _, _ = logbounds(b0)
    vlo = F(v).limit_denominator(100000) - F(1, 20000)
    tg = tag(lam)
    return f"""/-- an admissible `ϑ = {float(th)}` with `e(ϑ) ≥ {float(vlo)}` at `λ = {float(lam)}` -/
theorem eRH_lower_{tg} : ∃ ϑ : ℝ, feasible {L(lam)} ϑ ∧ {L(vlo)} ≤ eF {L(lam)} ϑ := by
  have ha : aF {L(lam)} {L(th)} = {L(a0)} := by unfold aF; norm_num
  have hb : (1 : ℝ) - {L(a0)} = {L(b0)} := by norm_num
  have hA := log_upper {L(a0)} {L(tA)} {L(rA)} {kA} {N} (by norm_num)
    (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  have hB := log_upper {L(b0)} {L(tB)} {L(rB)} {kB} {N} (by norm_num)
    (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  rw [← hb] at hB
  have key := binEntropy_ge_of {L(a0)} _ _ (by norm_num) (by norm_num) hA hB
  norm_num [Finset.sum_range_succ] at key
  refine ⟨{L(th)}, ⟨by norm_num, by norm_num, by rw [ha]; norm_num, by rw [ha]; norm_num, ?_⟩, ?_⟩
  · rw [ha]; apply con_helper _ _ (by norm_num); linarith
  · unfold eF; rw [ha]; apply e_lower_helper _ _ _ (by norm_num) (by norm_num); linarith
"""

def gen_table(lam, v):
    tg = tag(lam)
    vv = F(v).limit_denominator(100000)
    return f"""/-- **table entry**: `|e_RH({float(lam)}) - {v}| ≤ 1/20000` -/
theorem eRH_table_{tg} : |eRH {L(lam)} - {L(vv)}| ≤ 1 / 20000 := by
  apply eRH_bounds _ _ _ ?_ ?_
  · obtain ⟨ϑ, hf, he⟩ := eRH_lower_{tg}; exact ⟨ϑ, hf, by norm_num at he ⊢; linarith⟩
  · intro ϑ hf; have := eRH_upper_{tg} ϑ hf; norm_num at this ⊢; linarith
"""

def gen_H2row(lam, v):
    a = lam; b = 1 - a
    tg = tag(lam)
    vv = F(v).limit_denominator(100000)
    up = vv + F(1, 20000); lo = vv - F(1, 20000)
    tA, rA, kA, loA, hiA = logbounds(a); tB, rB, kB, loB, hiB = logbounds(b)
    assert -(a * loA) - (1 - a) * loB <= up * L2lo and lo * L2hi <= -(a * hiA) - (1 - a) * hiB
    return f"""/-- **table entry**: `|H₂({float(lam)}) - {v}| ≤ 1/20000` -/
theorem H2_table_{tg} : |H2 {L(lam)} - {L(vv)}| ≤ 1 / 20000 := by
  have hb : (1 : ℝ) - {L(a)} = {L(b)} := by norm_num
  have hA1 := log_lower {L(a)} {L(tA)} {L(rA)} {kA} {N} (by norm_num)
    (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  have hB1 := log_lower {L(b)} {L(tB)} {L(rB)} {kB} {N} (by norm_num)
    (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  have hA2 := log_upper {L(a)} {L(tA)} {L(rA)} {kA} {N} (by norm_num)
    (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  have hB2 := log_upper {L(b)} {L(tB)} {L(rB)} {kB} {N} (by norm_num)
    (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  rw [← hb] at hB1 hB2
  have k1 := binEntropy_le_of {L(a)} _ _ (by norm_num) (by norm_num) hA1 hB1
  have k2 := binEntropy_ge_of {L(a)} _ _ (by norm_num) (by norm_num) hA2 hB2
  norm_num [Finset.sum_range_succ] at k1 k2
  have u := H2_le_of {L(a)} {L(up)} (by norm_num) (by norm_num; linarith)
  have l := H2_ge_of {L(a)} {L(lo)} (by norm_num) (by norm_num; linarith)
  rw [abs_le]; constructor <;> linarith
"""


LAMS = [F(237, 1000), F(1, 4), F(26, 100), F(3, 10), F(33, 100), F(4, 10), F(45, 100)]
ETAB = [0.6210, 0.7276, 0.7660, 0.8606, 0.9056, 0.9700, 0.9927]
HTAB = [0.7900, 0.8113, 0.8267, 0.8813, 0.9149, 0.9710, 0.9928]

if __name__ == "__main__":
    import sys
    SUB = {}
    parts = []
    for lam, v, hv in zip(LAMS, ETAB, HTAB):
        U = F(v).limit_denominator(100000) + F(1, 20000)
        SUB[lam] = (*subdiv_exact(lam, U), U)
        th = F(math.ceil((boundary(float(lam)) + 3e-8) * 1e8), 10**8)
        parts.append(f"/-! ### λ = {float(lam)} -/\n")
        parts.append(gen_lower2(lam, v, th))
        parts.append(gen_upper(lam, v, SUB))
        parts.append(gen_table(lam, v))
        parts.append(gen_H2row(lam, hv))
    hdr = open(sys.argv[1]).read() if len(sys.argv) > 1 else ""
    sys.stdout.write(hdr + "\n".join(parts) + "\nend E4\n")

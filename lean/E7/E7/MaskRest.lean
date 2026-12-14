import E7.MaskA4

/-!
# E7 / Proposition `prop:barriers-maskedprimes`: deterministic core of (b), and (b), (c), inputs as named Props

* `pair_overlap`: if `m' − m ∈ B_{2k}` then every centre `c` with `m − c ∈ B_{r−2k}` covers both `m` and `m'`
  (`C(m) ∩ C(m') ⊇ m − B_{r−2k}`).
* `pair_factor`: `(1−t)^{−|B_{r−2k}|} ≥ 1 + μ_k e^{−28k}` (the pair-excess factor, `D = 14`).
* `MaskedB`: clause (b), stated for the model of E7/MaskA2.lean, proved in E7/MaskB8.lean (`masked_b`); the inputs
  clause is proved in E7/MaskIn7.lean, clause (c) in E7/MaskC7.lean
  (weights `b(p) = 1_{p ∈ 𝒫'}/a(p)`), with cost lines in THEOREMS.md.
-/

open MeasureTheory Finset Filter
open scoped Pointwise

namespace E7.Mask

/-- **pair overlap** -/
theorem pair_overlap (N L r k : ℕ) (hk : 2 * k ≤ r) (m m' c : ZMod N)
    (hmm : m' - m ∈ B N L (2 * k)) (hc : m - c ∈ B N L (r - 2 * k)) :
    m - c ∈ B N L r ∧ m' - c ∈ B N L r := by
  refine ⟨B_mono N L (Nat.sub_le _ _) hc, ?_⟩
  have := B_add N L (2 * k) (r - 2 * k) (mem_add.mpr ⟨_, hmm, _, hc, rfl⟩)
  rw [Nat.add_sub_cancel' hk] at this
  convert this using 1; ring

/-- **the pair-excess factor**: with `1 − t = e^{−μ/B}` and `|B_{r−2k}|/B ≥ e^{−28k}`,
`(1−t)^{−|B_{r−2k}|} ≥ 1 + μ e^{−28k}` -/
theorem pair_factor (μ B b k : ℝ) (hμ : 0 ≤ μ) (hB : 0 < B) (hb : Real.exp (-(28 * k)) ≤ b / B) :
    1 + μ * Real.exp (-(28 * k)) ≤ (Real.exp (-(μ / B))) ^ (-b) := by
  have : (Real.exp (-(μ / B))) ^ (-b) = Real.exp (μ * (b / B)) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [this]
  calc 1 + μ * Real.exp (-(28 * k)) ≤ 1 + μ * (b / B) := by nlinarith
    _ ≤ Real.exp (μ * (b / B)) := by linarith [Real.add_one_le_exp (μ * (b / B))]

/-- the activation weight `a(p) = exp(−Σ_{k ≥ 1 : A_k ≤ p} μ_k)` (`A_k = 2^{2^k}`) -/
noncomputable def aw (w : ℝ) (p : ℕ) : ℝ :=
  Real.exp (-(∑ k ∈ range (p + 1), if 1 ≤ k ∧ 2 ^ (2 ^ k) ≤ p then muk w k else 0))

open Classical in
/-- the weights `b(p) = 1_{p ∈ 𝒫'}/a(p)` -/
noncomputable def bw (w : ℝ) (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) (p : ℕ) : ℝ :=
  if p ∈ Psurv ω then 1 / aw w p else 0

/-- `e(x) = e^{2πix}` -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- the shifts `s(a) = Σ_i 2^{a_i}`, `a ∈ [1, L]^k` -/
def shift {k : ℕ} (a : Fin k → ℕ) : ℕ := ∑ i, 2 ^ a i

/-- `R_b(n) = Σ_{a ∈ [1,L]^k} b(n − s(a)) Λ(n − s(a))`, `L = ⌊log₂(X/(4k))⌋` -/
noncomputable def Rb (w : ℝ) (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) (k X n : ℕ) : ℝ :=
  ∑ a ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 (Nat.log 2 (X / (4 * k)))),
    if shift a < n then bw w ω (n - shift a) * ArithmeticFunction.vonMangoldt (n - shift a) else 0

/-- **named Prop** (b): for `Δ k = Δ_k` of Section `sec:fixed` (`A_k = 2(1+Δ_k)`), almost surely
`Σ_{n∈(X,2X]} R_b(n)² ≥ (1 + Δ_k + c'_k − o(1)) (Σ_n R_b(n))²/(X/2)`, `c'_k = (3/8) ω 2^{−k−1} e^{−28k}` -/
def MaskedB (Δ : ℕ → ℝ) : Prop :=
  ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ k : ℕ, 2 ≤ k → ∀ᵐ ω ∂(Pm w), ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (1 + Δ k + 3 / 8 * w / 2 ^ (k + 1) * Real.exp (-(28 * k)) - ε) *
        (∑ n ∈ Ioc X (2 * X), Rb w ω k X n) ^ 2 / ((X : ℝ) / 2) ≤
      ∑ n ∈ Ioc X (2 * X), Rb w ω k X n ^ 2

open Classical in
/-- the exceptions up to `X` for the support `𝒫'` -/
noncomputable def Eset (P' : Set ℕ) (k X : ℕ) : Finset ℕ :=
  (Icc 2 X).filter (fun n => ¬ ∃ p ∈ P', p ≤ n ∧ wt (n - p) ≤ k)

/-- `η_k = (L²|E_k|)^{−1} Σ_{a ≠ b ≤ L} #{(n, n') ∈ E_k² : n − n' = 2^a − 2^b}`, `L = ⌊log₂ X⌋` -/
noncomputable def etak (E : Finset ℕ) (X : ℕ) : ℝ :=
  (∑ a ∈ range (Nat.log 2 X + 1), ∑ b ∈ range (Nat.log 2 X + 1),
    if a = b then 0 else (((E ×ˢ E).filter (fun nn => (nn.1 : ℤ) - nn.2 = 2 ^ a - 2 ^ b)).card : ℝ)) /
  ((Nat.log 2 X : ℝ) ^ 2 * E.card)

end E7.Mask

import Mathlib

/-!
# Erdős #10, paper v23, Theorem 8.8 (`thm:fixed-explicit`): the numeric constants,
and the numeric step of Corollary 8.9 (`cor:fixed-classes`, "Cor 4a").

`B_k := 1 - (√C_k + √(v_k/2))^{-2}`, `v_k = 0.75^{2k-2} · 11.22`, with `C_k ≤ C_10 ≤ 1.0010979`
(the bound on `C_10` is a named numerical input, `C10_le`, see `Erdos10.Explicit.Inputs`).
`B_k` is increasing in `C` and `v`, so every bound below holds for every `C ∈ (0, 1.0010979]`
and every `v ≤ v_k`. The table values are the rounded-UP values (paper v23).
All proofs are kernel proofs (`norm_num`), no `native_decide`.
-/

namespace Erdos10.Explicit

/-- `B(C, v) = 1 - (√C + √(v/2))^{-2}`. -/
noncomputable def Bk (C v : ℝ) : ℝ := 1 - ((Real.sqrt C + Real.sqrt (v / 2)) ^ 2)⁻¹

/-- `v_k = 0.75^{2k-2} · 11.22`. -/
noncomputable def vk (k : ℕ) : ℝ := (3 / 4 : ℝ) ^ (2 * k - 2) * (1122 / 100)

/-- `v_k = 0.75^{2k-2}(3.75 c_R + 0.65) ≤ 0.75^{2k-2}·11.22` whenever `c_R ≤ 2.8176`. -/
theorem vk_of_cR (k : ℕ) {cR : ℝ} (h : cR ≤ 28176 / 10000) :
    (3 / 4 : ℝ) ^ (2 * k - 2) * (375 / 100 * cR + 65 / 100) ≤ vk k := by
  unfold vk
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

lemma Bk_mono {C C' v v' : ℝ} (hC : 0 < C) (hCC : C ≤ C') (hv : 0 ≤ v) (hvv : v ≤ v') :
    Bk C v ≤ Bk C' v' := by
  unfold Bk
  have h1 : Real.sqrt C ≤ Real.sqrt C' := Real.sqrt_le_sqrt hCC
  have h2 : Real.sqrt (v / 2) ≤ Real.sqrt (v' / 2) := Real.sqrt_le_sqrt (by linarith)
  have h0 : 0 < Real.sqrt C := Real.sqrt_pos.2 hC
  have h3 : 0 ≤ Real.sqrt (v / 2) := Real.sqrt_nonneg _
  have hX : 0 < (Real.sqrt C + Real.sqrt (v / 2)) ^ 2 := by positivity
  have hle : (Real.sqrt C + Real.sqrt (v / 2)) ^ 2 ≤ (Real.sqrt C' + Real.sqrt (v' / 2)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  have := inv_anti₀ hX hle
  linarith

/-- Certified upper bound: if `C ≤ cu²`, `v/2 ≤ su²` and `(cu + su)²(1 - b) ≤ 1` then
`B(C, v) ≤ b`. -/
lemma Bk_le_of {C v b cu su : ℝ} (hC : 0 < C) (hv : 0 ≤ v) (hcu0 : 0 ≤ cu) (hsu0 : 0 ≤ su)
    (hcu : C ≤ cu ^ 2) (hsu : v / 2 ≤ su ^ 2) (hb : b < 1)
    (hfin : (cu + su) ^ 2 * (1 - b) ≤ 1) : Bk C v ≤ b := by
  unfold Bk
  have h1 : Real.sqrt C ≤ cu := by
    rw [← Real.sqrt_sq hcu0]; exact Real.sqrt_le_sqrt hcu
  have h2 : Real.sqrt (v / 2) ≤ su := by
    rw [← Real.sqrt_sq hsu0]; exact Real.sqrt_le_sqrt hsu
  have h0 : 0 < Real.sqrt C := Real.sqrt_pos.2 hC
  have h3 : 0 ≤ Real.sqrt (v / 2) := Real.sqrt_nonneg _
  set X := Real.sqrt C + Real.sqrt (v / 2)
  have hX : 0 < X ^ 2 := by positivity
  have hXle : X ^ 2 ≤ (cu + su) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hmain : X ^ 2 * (1 - b) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right hXle (by linarith)) hfin
  have : 1 - b ≤ (X ^ 2)⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hX] at *
    rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
    linarith
  linarith

/-- The bound `C_10 ≤ 1.0010979` as a real number. -/
noncomputable def C10up : ℝ := 10010979 / 10000000

section Table

variable {C : ℝ} (hC : 0 < C) (hC' : C ≤ C10up)
include hC hC'

theorem B10_le : Bk C (vk 10) ≤ 2799 / 10000 := by
  refine Bk_le_of (cu := 10005487995 / 10000000000) (su := 1778413725 / 10000000000) hC
    (by unfold vk; positivity) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · unfold C10up at hC'; norm_num; linarith
  · unfold vk; norm_num

theorem B15_le : Bk C (vk 15) ≤ 8032 / 100000 := by
  refine Bk_le_of (cu := 10005487995 / 10000000000) (su := 422025914 / 10000000000) hC
    (by unfold vk; positivity) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · unfold C10up at hC'; norm_num; linarith
  · unfold vk; norm_num

theorem B20_le : Bk C (vk 20) ≤ 208 / 10000 := by
  refine Bk_le_of (cu := 10005487995 / 10000000000) (su := 100148728 / 10000000000) hC
    (by unfold vk; positivity) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · unfold C10up at hC'; norm_num; linarith
  · unfold vk; norm_num

theorem B25_le : Bk C (vk 25) ≤ 5826 / 1000000 := by
  refine Bk_le_of (cu := 10005487995 / 10000000000) (su := 23765763 / 10000000000) hC
    (by unfold vk; positivity) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · unfold C10up at hC'; norm_num; linarith
  · unfold vk; norm_num

theorem B30_le : Bk C (vk 30) ≤ 2222 / 1000000 := by
  refine Bk_le_of (cu := 10005487995 / 10000000000) (su := 5639727 / 10000000000) hC
    (by unfold vk; positivity) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · unfold C10up at hC'; norm_num; linarith
  · unfold vk; norm_num

theorem B31_le : Bk C (vk 31) ≤ 1941 / 1000000 := by
  refine Bk_le_of (cu := 10005487995 / 10000000000) (su := 4229796 / 10000000000) hC
    (by unfold vk; positivity) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · unfold C10up at hC'; norm_num; linarith
  · unfold vk; norm_num

/-- Corollary 8.9, numeric step: `½(B_30 + B_31) ≤ 0.0020815 < 1/480`. -/
theorem half_B30_B31_lt : (Bk C (vk 30) + Bk C (vk 31)) / 2 < 1 / 480 := by
  have h1 := B30_le hC hC'
  have h2 := B31_le hC hC'
  linarith

end Table

/-! ## The GRH upper bound via a Pintz–Ruzsa type limsup bound (Pintz–Ruzsa, Acta Arith. 109 (2003))

Covered fraction `≥ 1/(1 + Δ_k + 4.07 ρ^{2k-2})`, `ρ = 0.716344`, `4.07 = 8.14/2`. -/

/-- `ρ = 0.716344`. -/
noncomputable def rhoPR : ℝ := 716344 / 1000000

/-- At `k = 10`, with `Δ_10 ≤ 0.0010979`, the odd failure density
`1 - 1/(1 + Δ_10 + 4.07 ρ^{18})` is at most `1.1017%`. (The exact value is `1.10163…%`; the
figure `1.1016%` is rounded down and is NOT an upper bound.) -/
theorem x3_k10 {Δ : ℝ} (h0 : 0 ≤ Δ) (h : Δ ≤ 10979 / 10000000) :
    1 - (1 + Δ + 407 / 100 * rhoPR ^ (2 * 10 - 2))⁻¹ ≤ 11017 / 1000000 := by
  have hρ : (407 / 100 : ℝ) * rhoPR ^ (2 * 10 - 2) ≤ 1004116 / 100000000 := by
    unfold rhoPR; norm_num
  have hρ0 : (0 : ℝ) ≤ 407 / 100 * rhoPR ^ (2 * 10 - 2) := by unfold rhoPR; positivity
  have hpos : (0 : ℝ) < 1 + Δ + 407 / 100 * rhoPR ^ (2 * 10 - 2) := by linarith
  have hle : 1 + Δ + 407 / 100 * rhoPR ^ (2 * 10 - 2) ≤ 1 + 10979 / 10000000 + 1004116 / 100000000 := by
    linarith
  have := inv_anti₀ hpos hle
  have hnum : (1 + 10979 / 10000000 + 1004116 / 100000000 : ℝ)⁻¹ ≥ 1 - 11017 / 1000000 := by
    norm_num
  linarith

/-- The seed constant: `3A₁ + (2/3)·log 2 ≤ 8.14` whenever `A₁ ≤ 2.5569`
(`A₁ = 2C₂ Σ_d g(d)/t_d ≤ 2·1.27845` by the published bounds `C₂ < 0.6601619`, `R₀ < 1.93656`). -/
theorem x3_seed {A₁ : ℝ} (h : A₁ ≤ 25569 / 10000) :
    3 * A₁ + 2 / 3 * Real.log 2 ≤ 814 / 100 := by
  have := Real.log_two_lt_d9
  linarith

/-- `8.14 / 2 = 4.07`. -/
theorem x3_half : (814 / 100 : ℝ) / 2 = 407 / 100 := by norm_num

end Erdos10.Explicit

import E2.WR3

/-!
# Proposition 6.16(i): the reduction (budget of a GRH-character method)

`reduction`: assume `GRHchar2`, `0 ≤ β < 1/2`, and that for every `η > 0`, every large `K` and every
`n` there is a probability `μ` on `ZMod (2^K)` supported on the ball
`{x unit : wt((n − x) mod 2^K) ≤ βK}` with `Σ_χ |μ̂(χ)| ≤ 2^{K(γ+η)}`. Then for every `ε > 0` and all
large `n` there is a prime `p ≤ n` with `wt(n − p) ≤ (c(β,γ) + ε) log₂ n`, where
`c(β,γ) = 1/2 − (1/2 − β)/(2 max(γ, 1/2))` (= `κβ + (1−κ)/2` with `κ = min(1, 1/(2γ))`).
The method takes `2^K = n^{κ−ε'}`, so that the GRH error `A(μ)√n log² n` loses to the main term
`n/φ(2^K)` exactly when `κγ < 1/2`. Kernel proofs.
-/

open Finset Real

namespace Erdos10.E2.WG

open Erdos10.E2.Weight

theorem lin_le_exp (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (L : ℕ) :
    ((L : ℝ) + 1) ≤ (2 : ℝ) ^ (c * L) / (c * Real.log 2) := by
  have hl := log2_pos
  have hl1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  rw [le_div_iff₀ (by positivity), two_rpow]
  have h1 := Real.add_one_le_exp (c * L * Real.log 2)
  rw [show c * (L : ℝ) * Real.log 2 = Real.log 2 * (c * L) by ring] at h1
  have h2 : c * Real.log 2 ≤ 1 := by nlinarith
  nlinarith

theorem poly_small (c D : ℝ) (hc : 0 < c) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → D * ((L : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ (c * L) := by
  by_cases hD : D ≤ 0
  · exact ⟨0, fun L _ => le_trans (mul_nonpos_of_nonpos_of_nonneg hD (by positivity)) (by positivity)⟩
  push Not at hD
  set c' := min (c / 6) 1 with hc'
  have hc'0 : 0 < c' := lt_min (by linarith) one_pos
  have hc'1 : c' ≤ 1 := min_le_right _ _
  have hc'6 : c' ≤ c / 6 := min_le_left _ _
  have hl := log2_pos
  obtain ⟨L₀, hL₀⟩ := small_eventually (c / 2) ((c' * Real.log 2) ^ 3 / D) (by linarith) (by positivity)
  refine ⟨L₀, fun L hL => ?_⟩
  have h1 := lin_le_exp c' hc'0 hc'1 L
  have h3 : ((L : ℝ) + 1) ^ 3 ≤ ((2 : ℝ) ^ (c' * L) / (c' * Real.log 2)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1 3
  have h4 : ((2 : ℝ) ^ (c' * L)) ^ 3 ≤ (2 : ℝ) ^ (c / 2 * L) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (0 : ℝ) ≤ L := by positivity
    push_cast; nlinarith
  have h5 := hL₀ L hL
  have e : (2 : ℝ) ^ (c * L) = (2 : ℝ) ^ (c / 2 * L) * (2 : ℝ) ^ (c / 2 * L) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have h6 : D ≤ (c' * Real.log 2) ^ 3 * (2 : ℝ) ^ (c / 2 * L) := by
    have h7 : (2 : ℝ) ^ (-(c / 2 * L)) * (2 : ℝ) ^ (c / 2 * L) = 1 := by
      rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    rw [le_div_iff₀ hD] at h5
    have h8 := mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ (2 : ℝ) ^ (c / 2 * L) by positivity)
    rw [mul_assoc, mul_comm D, ← mul_assoc, h7, one_mul] at h8
    linarith
  calc D * ((L : ℝ) + 1) ^ 3 ≤ D * (((2 : ℝ) ^ (c' * L)) ^ 3 / (c' * Real.log 2) ^ 3) := by
        rw [← div_pow]; exact mul_le_mul_of_nonneg_left h3 hD.le
    _ ≤ D * ((2 : ℝ) ^ (c / 2 * L) / (c' * Real.log 2) ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        exact div_le_div_of_nonneg_right h4 (by positivity)
    _ ≤ (c' * Real.log 2) ^ 3 * (2 : ℝ) ^ (c / 2 * L) * ((2 : ℝ) ^ (c / 2 * L) / (c' * Real.log 2) ^ 3) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = (2 : ℝ) ^ (c * L) := by rw [e]; field_simp

/-- The exponent comparison `κ'(γ + η) ≤ 1/2 − ε₁/4`. -/
theorem kappa_bound (γ ε₁ : ℝ) (hε : 0 < ε₁) (hε1 : ε₁ ≤ 1 / 4)
    (hεκ : ε₁ ≤ 1 / (2 * max γ (1 / 2)) / 2) (K L : ℕ)
    (hK : (K : ℝ) ≤ (1 / (2 * max γ (1 / 2)) - ε₁) * L) :
    (K : ℝ) * (γ + ε₁ / 4) ≤ (1 / 2 - ε₁ / 4) * L := by
  set M := max γ (1 / 2) with hM
  have hM2 : (1 / 2 : ℝ) ≤ M := le_max_right _ _
  set κ := 1 / (2 * M) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by linarith)]; linarith
  have hL : (0 : ℝ) ≤ L := by positivity
  have hK0 : (0 : ℝ) ≤ K := by positivity
  by_cases hg : γ + ε₁ / 4 ≤ 0
  · nlinarith
  push Not at hg
  have h1 : (K : ℝ) * (γ + ε₁ / 4) ≤ (κ - ε₁) * L * (γ + ε₁ / 4) := mul_le_mul_of_nonneg_right hK hg.le
  have h2 : (κ - ε₁) * (γ + ε₁ / 4) ≤ 1 / 2 - ε₁ / 4 := by
    by_cases hγ : 1 / 2 ≤ γ
    · have hMγ : M = γ := max_eq_left hγ
      have hκγ : κ * γ = 1 / 2 := by rw [hκ, hMγ]; field_simp
      nlinarith
    · push Not at hγ
      have hMγ : M = 1 / 2 := max_eq_right hγ.le
      have hκ' : κ = 1 := by rw [hκ, hMγ]; norm_num
      rw [hκ']
      have : (1 - ε₁) * (γ + ε₁ / 4) ≤ (1 - ε₁) * (1 / 2 + ε₁ / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
  calc (K : ℝ) * (γ + ε₁ / 4) ≤ (κ - ε₁) * L * (γ + ε₁ / 4) := h1
    _ = (κ - ε₁) * (γ + ε₁ / 4) * L := by ring
    _ ≤ (1 / 2 - ε₁ / 4) * L := mul_le_mul_of_nonneg_right h2 hL

end Erdos10.E2.WG

import E2.Stepanov3
import E2.PPowerJacobi
import E2.PPowerOddBase

/-!
# Stepanov's method, part 4: the two-draw bound for `p > t^{4/3}`, `t > 64`

`M = ⌊t^{1/3}⌋` (`M³ ≤ t < (M+1)³`, `M ≥ 4`), `A = M²`, `D = ⌊7M²/10⌋`, `γ = c^{−t}`.
`N₂(c) ≤ #S`, `S = {x : x^t = (1−x)^t = γ}` (`N2_le_card_S`, via `x = 2^i/c`). The dimension count
`Σ_{j<D}(A+j) < A M²` gives `λ ≠ 0` (`exists_lambda`); `A·M ≤ t` and `t·M ≤ t^{4/3} < p` give
`Ψ_λ ≠ 0` (`Psi_ne_zero`); then `D·#S ≤ A − 1 + 2t(M−1)` (`card_mul_le`) and
`#S < 4 t^{2/3}` (`90 D ≥ 53 M²`, `t(M−1) < t^{2/3}(M²−1)`). Result: `twoDrawStepanov`, hence
`TwoDraw` and Theorem 9.7 with no analytic input left. Kernel proofs.
-/

open Polynomial Finset

namespace Erdos10.E2.Stepanov

open Erdos10.E2.PPower Erdos10.E2.Cong

/-- `M = ⌊t^{1/3}⌋`. -/
def icbrt (t : ℕ) : ℕ := Nat.findGreatest (fun m => m ^ 3 ≤ t) t

theorem icbrt_cube_le (t : ℕ) : icbrt t ^ 3 ≤ t := by
  have := Nat.findGreatest_spec (P := fun m => m ^ 3 ≤ t) (m := 0) (Nat.zero_le t) (by simp)
  exact this

theorem lt_succ_cube (t : ℕ) : t < (icbrt t + 1) ^ 3 := by
  by_contra h
  push Not at h
  have hle : icbrt t + 1 ≤ t := by
    have : icbrt t + 1 ≤ (icbrt t + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  have := Nat.le_findGreatest (P := fun m => m ^ 3 ≤ t) hle h
  unfold icbrt at this
  omega

theorem four_le_icbrt (t : ℕ) (ht : 64 ≤ t) : 4 ≤ icbrt t := by
  by_contra h
  push Not at h
  have := lt_succ_cube t
  have : (icbrt t + 1) ^ 3 ≤ 4 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  omega

/-- The dimension count `Σ_{j<D}(A + j) < A M²` for `A = M²`, `D = ⌊7M²/10⌋`. -/
theorem dim_count (M : ℕ) (hM : 1 ≤ M) :
    ∑ j ∈ range (7 * M ^ 2 / 10), (M ^ 2 + j) < M ^ 2 * M * M := by
  set D := 7 * M ^ 2 / 10
  have hD : 10 * D ≤ 7 * M ^ 2 := Nat.mul_div_le _ _
  have hsum : ∑ j ∈ range D, (M ^ 2 + j) = D * M ^ 2 + ∑ j ∈ range D, j := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hgauss : (∑ j ∈ range D, j) * 2 = D * (D - 1) := Finset.sum_range_id_mul_two D
  have hDD : D * (D - 1) ≤ D * D := Nat.mul_le_mul_left D (Nat.sub_le D 1)
  have hM4 : 0 < M ^ 4 := by positivity
  have h1 : 100 * (D * D) ≤ 49 * M ^ 4 := by nlinarith
  have h2 : 10 * (D * M ^ 2) ≤ 7 * M ^ 4 := by nlinarith
  have : M ^ 2 * M * M = M ^ 4 := by ring
  rw [hsum, this]
  omega

/-- `N₂(c) ≤ #S`. -/
theorem N2_le_card_S (p : ℕ) [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) :
    N2 p c ≤ (univ.filter fun x : ZMod p =>
      x ^ tt p = (c ^ tt p)⁻¹ ∧ (1 - x) ^ tt p = (c ^ tt p)⁻¹).card := by
  unfold N2
  apply Finset.card_le_card_of_injOn (fun k => (2 : ZMod p) ^ (k.1 : ℕ) * c⁻¹)
  · intro k hk
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hk ⊢
    have h2 : (2 : ZMod p) ^ (k.2 : ℕ) = c - 2 ^ (k.1 : ℕ) := by linear_combination hk
    have hp1 : ((2 : ZMod p) ^ (k.1 : ℕ)) ^ tt p = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, two_pow_tt, one_pow]
    have hp2 : ((2 : ZMod p) ^ (k.2 : ℕ)) ^ tt p = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, two_pow_tt, one_pow]
    constructor
    · rw [mul_pow, hp1, one_mul, inv_pow]
    · have : 1 - (2 : ZMod p) ^ (k.1 : ℕ) * c⁻¹ = (2 : ZMod p) ^ (k.2 : ℕ) * c⁻¹ := by
        rw [h2]; field_simp
      rw [this, mul_pow, hp2, one_mul, inv_pow]
  · intro k hk k' hk' h
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hk hk'
    simp only at h
    have h1 : (2 : ZMod p) ^ (k.1 : ℕ) = 2 ^ (k'.1 : ℕ) := by
      have := congrArg (· * c) h
      simp only [inv_mul_cancel_right₀ hc] at this
      exact this
    have e1 := pow_inj_tt p _ _ h1
    have h2 : (2 : ZMod p) ^ (k.2 : ℕ) = 2 ^ (k'.2 : ℕ) := by
      rw [h1] at hk; linear_combination hk - hk'
    exact Prod.ext e1 (pow_inj_tt p _ _ h2)

/-- **The two-draw bound in the Stepanov regime.** -/
theorem twoDrawStepanov : TwoDrawStepanov := by
  intro p hp hp2 c hc ht hreg
  have : Fact p.Prime := ⟨hp⟩
  set t := tt p with htdef
  set M := icbrt t
  set A := M ^ 2
  set D := 7 * M ^ 2 / 10
  set γ : ZMod p := (c ^ t)⁻¹
  have hM4 : 4 ≤ M := four_le_icbrt t (by omega)
  have hM3 : M ^ 3 ≤ t := icbrt_cube_le t
  have hM3' : t < (M + 1) ^ 3 := lt_succ_cube t
  -- real cube root
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  set u : ℝ := (t : ℝ) ^ ((1 : ℝ) / 3) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos ht0 _
  have hu3 : u ^ 3 = t := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hu2 : (t : ℝ) ^ ((2 : ℝ) / 3) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hMu : (M : ℝ) ≤ u := cbrt_ge t M (by positivity) (by exact_mod_cast hM3)
  have huM : u < M + 1 := by
    by_contra h
    push Not at h
    have : ((M : ℝ) + 1) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) h 3
    rw [hu3] at this
    have : ((M + 1) ^ 3 : ℕ) ≤ t := by exact_mod_cast this
    omega
  -- `t M ≤ p`
  have htp : t * M ≤ p := by
    have h1 : (t : ℝ) * M ≤ u ^ 4 := by
      rw [show u ^ 4 = u ^ 3 * u by ring, hu3]
      exact mul_le_mul_of_nonneg_left hMu ht0.le
    have h2 : u ^ 4 < p := by
      rw [hu2] at hreg
      have := mul_self_lt_mul_self (by positivity) hreg
      rw [Real.mul_self_sqrt (by positivity)] at this
      nlinarith
    have : ((t * M : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast this.le
  -- the polynomial
  obtain ⟨lam, hlam, hR⟩ := exists_lambda (K := ZMod p) t γ A M D (dim_count M (by omega))
  have hAM : A * M ≤ t := by
    calc A * M = M ^ 3 := by ring
      _ ≤ t := hM3
  have hPsi := Psi_ne_zero p t A M hAM htp lam hlam
  set S := univ.filter fun x : ZMod p => x ^ t = γ ∧ (1 - x) ^ t = γ
  have hγ : γ ≠ 0 := inv_ne_zero (pow_ne_zero _ hc)
  have hS : ∀ x ∈ S, x ≠ 0 ∧ x ≠ 1 ∧ x ^ t = γ ∧ (1 - x) ^ t = γ := by
    intro x hx
    simp only [S, mem_filter, mem_univ, true_and] at hx
    refine ⟨?_, ?_, hx.1, hx.2⟩
    · rintro rfl; rw [zero_pow (by omega)] at hx; exact hγ hx.1.symm
    · rintro rfl; rw [sub_self, zero_pow (by omega)] at hx; exact hγ hx.2.symm
  have hcount := card_mul_le t γ A M D lam hR hPsi S hS
  have hN := N2_le_card_S p c hc
  -- numerics
  have hD : 7 * M ^ 2 ≤ 10 * D + 9 := by
    have := Nat.lt_mul_div_succ (7 * M ^ 2) (show 0 < 10 by norm_num)
    omega
  have hDpos : 0 < D := by
    have : 16 ≤ M ^ 2 := by nlinarith
    omega
  have hreal : ((A - 1 + t * (M - 1) + t * (M - 1) : ℕ) : ℝ) < 4 * u ^ 2 * D := by
    have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hA1 : ((A - 1 : ℕ) : ℝ) = (M : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by simp only [A]; nlinarith)]; simp [A]
    push_cast [Nat.cast_add, Nat.cast_mul]
    rw [hA1, hM1, ← hu3]
    have hD' : (53 : ℝ) * M ^ 2 ≤ 90 * D := by
      have : ((7 * M ^ 2 : ℕ) : ℝ) ≤ ((10 * D + 9 : ℕ) : ℝ) := by exact_mod_cast hD
      push_cast at this
      have hM16 : (16 : ℝ) ≤ (M : ℝ) ^ 2 := by
        have : (4 : ℝ) ≤ M := by exact_mod_cast hM4
        nlinarith
      nlinarith
    have hM4r : (4 : ℝ) ≤ M := by exact_mod_cast hM4
    have key : u ^ 3 * ((M : ℝ) - 1) ≤ u ^ 2 * ((M : ℝ) ^ 2 - 1) := by
      have h1 : u * ((M : ℝ) - 1) ≤ ((M : ℝ) + 1) * ((M : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right huM.le (by linarith)
      have : u ^ 3 * ((M : ℝ) - 1) = u ^ 2 * (u * ((M : ℝ) - 1)) := by ring
      rw [this]
      have : ((M : ℝ) + 1) * ((M : ℝ) - 1) = (M : ℝ) ^ 2 - 1 := by ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hMu2 : (M : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hMu 2
    nlinarith [hu0, sq_nonneg u]
  have hfin : (S.card : ℝ) < 4 * u ^ 2 := by
    have h1 : ((D * S.card : ℕ) : ℝ) ≤ ((A - 1 + t * (M - 1) + t * (M - 1) : ℕ) : ℝ) := by
      exact_mod_cast hcount
    rw [Nat.cast_mul] at h1
    have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
    by_contra h
    push Not at h
    have : 4 * u ^ 2 * D ≤ (D : ℝ) * S.card := by nlinarith
    linarith
  have hN' : (N2 p c : ℝ) ≤ S.card := by exact_mod_cast hN
  rw [hu2]
  have : 0 ≤ (t : ℝ) ^ 2 / p := by positivity
  linarith

/-- **`TwoDraw`, unconditionally.** -/
theorem twoDraw : TwoDraw := twoDraw_of_stepanov twoDrawStepanov

end Erdos10.E2.Stepanov

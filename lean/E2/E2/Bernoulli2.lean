import E2.Bernoulli1
import E2.Blocks

/-!
# Theorem 10.22, Bernoulli sharpness, part 2: the mean of `S` under Bernoulli bits

For the word `w` (bit `i` of `k = Σ_i w_i 2^i`) and `e = 2^T − 1`,
`e(2^a k/e) = Π_i (e(2^{(i+a) mod T}/e) if w_i)` (`ee_term`), so under `μ_p`
`E S = T Π_{j<T} ((1−p) + p e(2^j/e))` (`expect_S`). With `p = 1/2 − ε`:
`|(1−p) + p e(θ)| ≥ cos(πθ)` (`norm_factor_ge`), the last factor is `≥ 2ε − π/(2e)`, and
`|E S| ≥ T(ε − π/(4e))` for `T ≥ 4` (`norm_expect_S`).
-/

open Finset Complex

namespace Erdos10.E2.Bernoulli

open Erdos10.E2.Blocks

/-- The integer with bits `w`. -/
def kw {T : ℕ} (w : Fin T → Bool) : ℕ := ∑ i, if w i then 2 ^ (i : ℕ) else 0

theorem kw_lt {T : ℕ} (w : Fin T → Bool) : kw w < 2 ^ T := by
  unfold kw
  calc ∑ i : Fin T, (if w i then 2 ^ (i : ℕ) else 0) ≤ ∑ i : Fin T, 2 ^ (i : ℕ) :=
        Finset.sum_le_sum (fun i _ => by split_ifs <;> simp)
    _ = 2 ^ T - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i)]
        have := Nat.geomSum_eq (show 2 ≤ 2 by norm_num) T
        simpa using this
    _ < 2 ^ T := Nat.sub_lt (Nat.one_le_two_pow) one_pos

theorem e_cast (T : ℕ) : ((2 ^ T - 1 : ℕ) : ℝ) = (2 : ℝ) ^ T - 1 := by
  rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring

theorem pow_mod_ee (T j : ℕ) (hT : 0 < T) :
    ee ((2 : ℝ) ^ j / ((2 ^ T - 1 : ℕ) : ℝ)) = ee ((2 : ℝ) ^ (j % T) / ((2 ^ T - 1 : ℕ) : ℝ)) := by
  have hT2 : (2 : ℝ) ≤ 2 ^ T := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) hT
  have he : (0 : ℝ) < (2 : ℝ) ^ T - 1 := by linarith
  obtain ⟨c, hc⟩ : ((2 : ℤ) ^ T - 1) ∣ ((2 : ℤ) ^ T) ^ (j / T) - 1 := by
    have := sub_dvd_pow_sub_pow ((2 : ℤ) ^ T) 1 (j / T)
    simpa using this
  have hc' : ((2 : ℝ) ^ T) ^ (j / T) = ((2 : ℝ) ^ T - 1) * c + 1 := by
    have := congrArg (Int.cast : ℤ → ℝ) hc
    push_cast at this
    linarith
  have hj : (2 : ℝ) ^ j = 2 ^ (j % T) * ((2 : ℝ) ^ T) ^ (j / T) := by
    rw [← pow_mul, ← pow_add]; congr 1; have := Nat.div_add_mod j T; linarith
  have key : (2 : ℝ) ^ j / ((2 ^ T - 1 : ℕ) : ℝ) =
      (2 : ℝ) ^ (j % T) / ((2 ^ T - 1 : ℕ) : ℝ) + ((2 ^ (j % T) * c : ℤ) : ℝ) := by
    rw [e_cast, hj, hc']
    push_cast
    field_simp
    ring
  rw [key, ee_add_int]

theorem ee_zero : ee 0 = 1 := by simp [ee]

theorem ee_term (T : ℕ) (hT : 0 < T) (w : Fin T → Bool) (a : ℕ) :
    ee ((2 : ℝ) ^ a * ((((kw w : ℕ) : ℤ) : ℝ) / ((2 ^ T - 1 : ℕ) : ℝ))) =
      ∏ i : Fin T, (if w i then ee ((2 : ℝ) ^ (((i : ℕ) + a) % T) / ((2 ^ T - 1 : ℕ) : ℝ)) else 1) := by
  have hsum : (2 : ℝ) ^ a * ((((kw w : ℕ) : ℤ) : ℝ) / ((2 ^ T - 1 : ℕ) : ℝ)) =
      ∑ i : Fin T, (if w i then (2 : ℝ) ^ ((i : ℕ) + a) / ((2 ^ T - 1 : ℕ) : ℝ) else 0) := by
    unfold kw
    push_cast
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp [pow_add, mul_comm]
  rw [hsum, ee_sum]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs
  · exact pow_mod_ee T _ hT
  · exact ee_zero

/-- The mean of `S` under `μ_p`. -/
theorem expect_S (T : ℕ) (hT : 0 < T) (p : ℝ) :
    ∑ w : Fin T → Bool, ((mu p w : ℝ) : ℂ) * S ((kw w : ℕ) : ℤ) (2 ^ T - 1) T =
      T * ∏ j : Fin T, (((1 - p : ℝ) : ℂ) + (p : ℂ) * ee ((2 : ℝ) ^ (j : ℕ) / ((2 ^ T - 1 : ℕ) : ℝ))) := by
  unfold S
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ a ∈ range T, ∑ w : Fin T → Bool,
      ((mu p w : ℝ) : ℂ) * ee ((2 : ℝ) ^ a * ((((kw w : ℕ) : ℤ) : ℝ) / ((2 ^ T - 1 : ℕ) : ℝ))) =
      ∏ j : Fin T, (((1 - p : ℝ) : ℂ) + (p : ℂ) * ee ((2 : ℝ) ^ (j : ℕ) / ((2 ^ T - 1 : ℕ) : ℝ))) := by
    intro a _
    simp_rw [ee_term T hT]
    have := expect_prod p Complex.ofRealHom (T := T)
      (fun i b => if b then ee ((2 : ℝ) ^ (((i : ℕ) + a) % T) / ((2 ^ T - 1 : ℕ) : ℝ)) else 1)
    simp only [Complex.ofRealHom_eq_coe] at this
    rw [this]
    simp only [Bool.false_eq_true, if_false, if_true, mul_one]
    -- reindex `i ↦ (i + a) mod T`
    let σ : Fin T → Fin T := fun i => ⟨((i : ℕ) + a) % T, Nat.mod_lt _ hT⟩
    have hσ : Function.Bijective σ := by
      rw [← Finite.injective_iff_bijective]
      intro x y hxy
      simp only [σ, Fin.mk.injEq] at hxy
      apply Fin.ext
      have := Nat.ModEq.add_right_cancel' a hxy
      exact Nat.ModEq.eq_of_lt_of_lt this x.isLt y.isLt
    exact Fintype.prod_bijective σ hσ _ _ (fun i => rfl)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_range, nsmul_eq_mul]

/-- `|(1−p) + p e(θ)| ≥ cos(πθ)`. -/
theorem norm_factor_ge (p θ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.cos (Real.pi * θ) ≤ ‖(((1 - p : ℝ) : ℂ) + (p : ℂ) * ee θ)‖ := by
  have hre : (ee θ).re = Real.cos (2 * Real.pi * θ) := by
    rw [ee, show (2 : ℂ) * (Real.pi : ℂ) * I * θ = ((2 * Real.pi * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have him : (ee θ).im = Real.sin (2 * Real.pi * θ) := by
    rw [ee, show (2 : ℂ) * (Real.pi : ℂ) * I * θ = ((2 * Real.pi * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  set z : ℂ := ((1 - p : ℝ) : ℂ) + (p : ℂ) * ee θ
  have hz2 : ‖z‖ ^ 2 = (1 - p + p * Real.cos (2 * Real.pi * θ)) ^ 2 + (p * Real.sin (2 * Real.pi * θ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, hre, him]
    ring
  have hc2 : Real.cos (Real.pi * θ) ^ 2 = 1 / 2 + Real.cos (2 * Real.pi * θ) / 2 := by
    rw [Real.cos_sq]; ring_nf
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
  have hcle := Real.cos_le_one (2 * Real.pi * θ)
  have hge : Real.cos (Real.pi * θ) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [hz2, hc2]
    nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hp1), sq_nonneg (p - 1 / 2)]
  by_contra h
  push Not at h
  have := norm_nonneg z
  nlinarith

end Erdos10.E2.Bernoulli

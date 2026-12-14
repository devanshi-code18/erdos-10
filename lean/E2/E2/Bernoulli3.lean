import E2.Bernoulli2

/-!
# Theorem 10.22, Bernoulli sharpness, part 3: the mean is of size `ε T`

For `p = 1/2 − ε`, `T ≥ 4`: `|Π_{j<T}((1−p) + p e(2^j/e))| ≥ ε − π/(4e)` (`norm_prod_ge`):
the factor `j = T−1` has `2^{T−1}/e = 1/2 + 1/(2e)` and modulus `≥ 2ε − π/(2e)`; the others are
`≥ cos(π 2^j/e) ≥ 1 − (π 2^j/e)²/2`, whose product is `≥ 1 − (π²/2)·(16/15)²/12 ≥ 1/2`.
-/

open Finset Complex

namespace Erdos10.E2.Bernoulli

open Erdos10.E2.Blocks

theorem weierstrass {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hS : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun i hi => (h i (Finset.mem_insert_of_mem hi)).1)
    have hP : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      Finset.prod_nonneg (fun i hi => by have := h i (Finset.mem_insert_of_mem hi); linarith)
    have ih' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have haj := h j (Finset.mem_insert_self j s)
    nlinarith

theorem ee_half : ee (1 / 2) = -1 := by
  rw [ee, show (2 : ℂ) * (Real.pi : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = Real.pi * I by push_cast; ring,
    Complex.exp_pi_mul_I]

theorem norm_last (p ε δ : ℝ) (hp : p = 1 / 2 - ε) (hp0 : 0 ≤ p) :
    2 * ε - 2 * Real.pi * |δ| * p ≤ ‖(((1 - p : ℝ) : ℂ) + (p : ℂ) * ee (1 / 2 + δ))‖ := by
  rw [ee_add, ee_half]
  have h1 : (((1 - p : ℝ) : ℂ) + (p : ℂ) * (-1 * ee δ)) = ((2 * ε : ℝ) : ℂ) - (p : ℂ) * (ee δ - ee 0) := by
    rw [ee_zero, hp]; push_cast; ring
  rw [h1]
  have h2 := norm_ee_sub δ 0
  rw [sub_zero] at h2
  have h3 : ‖(p : ℂ) * (ee δ - ee 0)‖ ≤ p * (2 * Real.pi * |δ|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0]
    exact mul_le_mul_of_nonneg_left h2 hp0
  have h4 := norm_sub_norm_le (((2 * ε : ℝ) : ℂ)) ((p : ℂ) * (ee δ - ee 0))
  rw [Complex.norm_real, Real.norm_eq_abs] at h4
  have h5 : 2 * ε ≤ |2 * ε| := le_abs_self _
  nlinarith

/-- **The mean factor is `≥ ε − π/(4e)` in modulus.** -/
theorem norm_prod_ge (T : ℕ) (hT : 4 ≤ T) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ε - Real.pi / (4 * ((2 ^ T - 1 : ℕ) : ℝ)) ≤
      ‖∏ j : Fin T, (((1 - (1 / 2 - ε) : ℝ) : ℂ) + ((1 / 2 - ε : ℝ) : ℂ) *
        ee ((2 : ℝ) ^ (j : ℕ) / ((2 ^ T - 1 : ℕ) : ℝ)))‖ := by
  set p : ℝ := 1 / 2 - ε with hpdef
  have hp0 : 0 ≤ p := by linarith
  have hp1 : p ≤ 1 := by linarith
  set e : ℝ := ((2 ^ T - 1 : ℕ) : ℝ) with hedef
  have he' : e = (2 : ℝ) ^ T - 1 := e_cast T
  have h16 : (16 : ℝ) ≤ 2 ^ T := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) hT
  have he0 : 0 < e := by linarith
  have hepos : (15 / 16 : ℝ) * 2 ^ T ≤ e := by linarith
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [Fin.prod_univ_castSucc, norm_mul, norm_prod]
  -- the last factor
  have hlast : (2 : ℝ) ^ ((Fin.last T' : Fin (T' + 1)) : ℕ) / e = 1 / 2 + 1 / (2 * e) := by
    rw [Fin.val_last, he', pow_succ]
    have h8 : (8 : ℝ) ≤ 2 ^ T' := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ T' := pow_le_pow_right₀ (by norm_num) (by omega)
    have hne : (2 : ℝ) ^ T' * 2 - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hL := norm_last p ε (1 / (2 * e)) hpdef hp0
  rw [← hlast, abs_of_pos (by positivity)] at hL
  have hL' : 2 * ε - Real.pi / (2 * e) ≤ ‖(((1 - p : ℝ) : ℂ) + (p : ℂ) *
      ee ((2 : ℝ) ^ ((Fin.last T' : Fin (T' + 1)) : ℕ) / e))‖ := by
    have : 2 * Real.pi * (1 / (2 * e)) * p ≤ Real.pi / (2 * e) := by
      rw [show 2 * Real.pi * (1 / (2 * e)) * p = Real.pi / e * p by field_simp]
      rw [show Real.pi / (2 * e) = Real.pi / e * (1 / 2) by field_simp]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  -- the other factors
  set θ : Fin T' → ℝ := fun j => (2 : ℝ) ^ (j : ℕ) / e
  have hθ0 : ∀ j, 0 ≤ θ j := fun j => by positivity
  have hθ3 : ∀ j : Fin T', θ j ≤ 3 / 10 := by
    intro j
    simp only [θ]
    rw [div_le_iff₀ he0]
    have : (2 : ℝ) ^ (j : ℕ) * 4 ≤ 2 ^ (T' + 1) := by
      have hj := j.isLt
      calc (2 : ℝ) ^ (j : ℕ) * 4 = 2 ^ ((j : ℕ) + 2) := by rw [pow_add]; norm_num
        _ ≤ 2 ^ (T' + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hfac : ∀ j : Fin T', 1 - (Real.pi * θ j) ^ 2 / 2 ≤
      ‖(((1 - p : ℝ) : ℂ) + (p : ℂ) * ee ((2 : ℝ) ^ ((Fin.castSucc j : Fin (T' + 1)) : ℕ) / e))‖ := by
    intro j
    have := norm_factor_ge p (θ j) hp0 hp1
    rw [Fin.coe_castSucc]
    exact le_trans Real.one_sub_sq_div_two_le_cos this
  have hnn : ∀ j : Fin T', 0 ≤ 1 - (Real.pi * θ j) ^ 2 / 2 := by
    intro j
    have h1 : Real.pi * θ j ≤ 3.15 * (3 / 10) := mul_le_mul hpi.le (hθ3 j) (hθ0 j) (by norm_num)
    have h2 : 0 ≤ Real.pi * θ j := mul_nonneg hpi0.le (hθ0 j)
    nlinarith
  have hsumθ : ∑ j : Fin T', θ j ^ 2 ≤ (16 / 15) ^ 2 / 12 := by
    have hs : ∑ j : Fin T', θ j ^ 2 = (∑ j ∈ range T', (4 : ℝ) ^ j) / e ^ 2 := by
      rw [Finset.sum_div, ← Fin.sum_univ_eq_sum_range (fun j => (4 : ℝ) ^ j / e ^ 2)]
      apply Finset.sum_congr rfl
      intro j _
      simp only [θ, div_pow, ← pow_mul]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
    rw [hs]
    have hg : ∑ j ∈ range T', (4 : ℝ) ^ j ≤ 4 ^ T' / 3 := by
      have := geom_sum_eq (show (4 : ℝ) ≠ 1 by norm_num) T'
      rw [this]
      have : (0 : ℝ) < 4 ^ T' := by positivity
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
    have h4 : (4 : ℝ) ^ T' = (2 ^ (T' + 1)) ^ 2 / 4 := by
      rw [pow_succ, show (4 : ℝ) ^ T' = ((2 : ℝ) ^ T') ^ 2 by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring
    rw [div_le_iff₀ (by positivity)]
    calc ∑ j ∈ range T', (4 : ℝ) ^ j ≤ 4 ^ T' / 3 := hg
      _ = (2 ^ (T' + 1)) ^ 2 / 12 := by rw [h4]; ring
      _ ≤ (16 / 15) ^ 2 / 12 * e ^ 2 := by
          have : (2 : ℝ) ^ (T' + 1) ≤ 16 / 15 * e := by linarith
          have h2 := pow_le_pow_left₀ (by positivity) this 2
          nlinarith
  have hrest : (1 / 2 : ℝ) ≤ ∏ j : Fin T', ‖(((1 - p : ℝ) : ℂ) + (p : ℂ) *
      ee ((2 : ℝ) ^ ((Fin.castSucc j : Fin (T' + 1)) : ℕ) / e))‖ := by
    have hW := weierstrass (univ : Finset (Fin T')) (fun j => (Real.pi * θ j) ^ 2 / 2)
      (fun j _ => ⟨by positivity, by have := hnn j; linarith⟩)
    have hprod : ∏ j : Fin T', (1 - (Real.pi * θ j) ^ 2 / 2) ≤ ∏ j : Fin T', ‖(((1 - p : ℝ) : ℂ) + (p : ℂ) *
        ee ((2 : ℝ) ^ ((Fin.castSucc j : Fin (T' + 1)) : ℕ) / e))‖ :=
      Finset.prod_le_prod₀ (fun j _ => hnn j) (fun j _ => hfac j)
    have hsum : ∑ j : Fin T', (Real.pi * θ j) ^ 2 / 2 ≤ 1 / 2 := by
      have : ∑ j : Fin T', (Real.pi * θ j) ^ 2 / 2 = Real.pi ^ 2 / 2 * ∑ j : Fin T', θ j ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [this]
      have hpi2 : Real.pi ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ hpi0.le hpi.le 2
      nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ (univ : Finset (Fin T'))) => sq_nonneg (θ j))]
    linarith
  have hLnn := norm_nonneg (((1 - p : ℝ) : ℂ) + (p : ℂ) *
      ee ((2 : ℝ) ^ ((Fin.last T' : Fin (T' + 1)) : ℕ) / e))
  have : (1 / 2 : ℝ) * (2 * ε - Real.pi / (2 * e)) = ε - Real.pi / (4 * e) := by field_simp; ring
  nlinarith

end Erdos10.E2.Bernoulli

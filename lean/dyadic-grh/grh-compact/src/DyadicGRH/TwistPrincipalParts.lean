import DyadicGRH.TwistExplicitRange

/-!
# The principal character: `PrincipalTwistBound` from RH

`principalTwistBound_of_RH : RiemannHypothesis → PrincipalTwistBound`.

Route, for `Y ≥ Y₀` (smaller `Y` by the trivial bound):
* `(m, q) > 1` terms: `twisted_one_sub`, `nonunitLambda_le_env`.
* Abel summation (`sum_mul_eq_sub_integral_mul`) for `Σ_{m ≤ Y} (Λ(m) − 1) e(mβ)` with
  `A(t) = ψ(t) − ⌊t⌋`.
* On `[2, Y]`, `A = W − Z`, `Z(t) = Σ_{|γ| ≤ T} m_ρ t^ρ/ρ` (one height `T ∈ [Y³, Y³+1]`,
  `explicit_range`), `‖W‖ ≤ C Y^{1/10} log² Y + 1`.
* Integration by parts moves the derivative onto `Z`: `Σ_ρ m_ρ ∫_2^Y t^{ρ−1} e(tβ) dt`,
  each bounded by `zeroIntegral_bound` (van der Corput) as `C √Y √(1+4π|β|Y)/(1+|γ|)`,
  summed with the local zero count (`E4RH.zero_sum_bound`).
-/

namespace DyadicGRH.TwistP

noncomputable section

open Finset MeasureTheory intervalIntegral

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- `Λ(k) − 1_{k ≥ 1}` -/
def ccoef (k : ℕ) : ℂ := (Λ k : ℂ) - if k = 0 then 0 else 1

lemma ccoef_zero : ccoef 0 = 0 := by simp [ccoef]

lemma sum_ite_Icc (n : ℕ) : ∑ k ∈ Icc 0 n, (if k = 0 then (0 : ℂ) else 1) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, if_neg (by omega)]
    push_cast; ring

lemma sum_ccoef (t : ℝ) :
    ∑ k ∈ Icc 0 ⌊t⌋₊, ccoef k = ((Chebyshev.psi t : ℝ) : ℂ) - (⌊t⌋₊ : ℂ) := by
  unfold ccoef
  rw [sum_sub_distrib, sum_ite_Icc, Chebyshev.psi_eq_sum_Icc]
  push_cast
  rfl

/-- the phase `t ↦ e(tβ)` -/
def phase (β : ℝ) (t : ℝ) : ℂ := signedPhase (t * β)

lemma continuous_phase (β : ℝ) : Continuous (phase β) := by
  unfold phase signedPhase
  fun_prop

lemma deriv_phase' (β : ℝ) :
    deriv (phase β) = fun t => 2 * Real.pi * Complex.I * β * phase β t :=
  funext (deriv_phase β)

lemma continuous_deriv_phase (β : ℝ) : Continuous (deriv (phase β)) := by
  rw [deriv_phase']
  exact continuous_const.mul (continuous_phase β)

/-- **Abel summation** for `Σ_{m ≤ Y} (Λ(m) − 1) e(mβ)`. -/
lemma abel_prefix (Y β : ℝ) (hY : 0 ≤ Y) :
    signedPrefixLambda Y β - signedPrefixV Y β =
      phase β Y * ∑ k ∈ Icc 0 ⌊Y⌋₊, ccoef k -
        ∫ t in (0 : ℝ)..Y, deriv (phase β) t * ∑ k ∈ Icc 0 ⌊t⌋₊, ccoef k := by
  have h := sum_mul_eq_sub_integral_mul ccoef (f := phase β) hY
    (fun t _ => (hasDerivAt_phase β t).differentiableAt)
    ((continuous_deriv_phase β).integrableOn_Icc)
  rw [intervalIntegral.integral_of_le hY, ← h]
  unfold signedPrefixLambda signedPrefixV
  rw [Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons, ccoef_zero, mul_zero, zero_add,
    ← Icc_add_one_left_eq_Ioc, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  have hk0 : k ≠ 0 := by simp at hk; omega
  simp only [ccoef, if_neg hk0, phase]
  ring

/-! ### The zero sum -/

/-- `Z(t) = Σ_{ρ ∈ Z(−T, T)} m_ρ t^ρ/ρ` -/
def zsum (T t : ℝ) : ℂ :=
  ∑ ρ ∈ E4RH.Z (-T) T, (t : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ)

/-- `Z'(t) = Σ m_ρ t^{ρ−1}` -/
def zsum' (T t : ℝ) : ℂ :=
  ∑ ρ ∈ E4RH.Z (-T) T, (t : ℂ) ^ (ρ - 1) * (riemannZeta.order ρ : ℂ)

lemma ne_zero_of_mem_Z {a b : ℝ} {ρ : ℂ} (h : ρ ∈ E4RH.Z a b) : ρ ≠ 0 := by
  rw [E4RH.mem_Z] at h
  intro h0; rw [h0] at h; simp at h

lemma hasDerivAt_zsum (T t : ℝ) (ht : 0 < t) : HasDerivAt (zsum T) (zsum' T t) t := by
  unfold zsum zsum'
  apply HasDerivAt.fun_sum
  intro ρ hρ
  have hρ0 := ne_zero_of_mem_Z hρ
  have h := hasDerivAt_ofReal_cpow_const' (x := t) ht.ne' (r := ρ - 1)
    (by intro h; apply hρ0; linear_combination h)
  simp only [sub_add_cancel] at h
  exact h.mul_const _

lemma continuousOn_zsum' (T : ℝ) : ContinuousOn (zsum' T) (Set.Ioi 0) := by
  unfold zsum'
  apply continuousOn_finsetSum
  intro ρ _
  apply ContinuousOn.mul _ continuousOn_const
  intro t ht
  exact ((Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
    (Complex.ofReal_mem_slitPlane.2 ht)).continuousWithinAt

lemma continuousOn_zsum (T : ℝ) : ContinuousOn (zsum T) (Set.Ioi 0) :=
  fun t ht => (hasDerivAt_zsum T t ht).continuousAt.continuousWithinAt

lemma uIcc_two_sub {Y : ℝ} (hY : 2 ≤ Y) : Set.uIcc 2 Y ⊆ Set.Ioi 0 := by
  intro t ht
  rw [Set.uIcc_of_le hY] at ht
  exact lt_of_lt_of_le (by norm_num) ht.1

/-- **Integration by parts** against `Z`. -/
lemma ibp_zsum (T Y β : ℝ) (hY : 2 ≤ Y) :
    ∫ t in (2 : ℝ)..Y, deriv (phase β) t * zsum T t =
      zsum T Y * phase β Y - zsum T 2 * phase β 2 - ∫ t in (2 : ℝ)..Y, zsum' T t * phase β t := by
  have hsub := uIcc_two_sub hY
  rw [← integral_mul_deriv_eq_deriv_mul (u := zsum T) (u' := zsum' T) (v := phase β)
    (v' := fun t => 2 * Real.pi * Complex.I * β * phase β t)
    (fun x hx => hasDerivAt_zsum T x (hsub hx)) (fun x _ => hasDerivAt_phase β x)
    ((continuousOn_zsum' T).mono hsub).intervalIntegrable
    ((continuous_const.mul (continuous_phase β)).intervalIntegrable _ _)]
  apply integral_congr
  intro t _
  simp only [deriv_phase']
  ring

lemma re_eq_half (hRH : RiemannHypothesis) {a b : ℝ} {ρ : ℂ} (h : ρ ∈ E4RH.Z a b) :
    ρ - 1 = (ρ.im : ℂ) * Complex.I - 1 / 2 := by
  have hre := E4RH.re_of_RH hRH h
  apply Complex.ext <;> simp [hre] <;> norm_num

lemma integral_zsum' (hRH : RiemannHypothesis) (T Y β : ℝ) (hY : 2 ≤ Y) :
    ∫ t in (2 : ℝ)..Y, zsum' T t * phase β t =
      ∑ ρ ∈ E4RH.Z (-T) T, (riemannZeta.order ρ : ℂ) * zeroIntegral Y β ρ.im := by
  have hsub := uIcc_two_sub hY
  unfold zsum'
  simp_rw [sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro ρ hρ
    unfold zeroIntegral
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro t _
    simp only [phase, re_eq_half hRH hρ]
    ring
  · intro ρ _
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul _ (continuous_phase β).continuousOn
    apply ContinuousOn.mul _ continuousOn_const
    intro t ht
    exact ((Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
      (Complex.ofReal_mem_slitPlane.2 (hsub ht))).continuousWithinAt

lemma norm_order {a b : ℝ} {ρ : ℂ} (h : ρ ∈ E4RH.Z a b) :
    ‖(riemannZeta.order ρ : ℂ)‖ = E4RH.mult ρ := by
  have h0 := E4RH.order_nonneg ρ (E4RH.ne_one_of_mem_Z h)
  rw [Complex.norm_intCast, E4RH.mult]
  exact_mod_cast abs_of_nonneg h0

/-- one zero integral, in the uniform form `C √Y √(1 + 4π|β|Y) / (1 + |γ|)` -/
lemma zeroIntegral_uniform {C : ℝ} (hC : 0 < C)
    (hI : ∀ Y β γ : ℝ, 2 ≤ Y →
      ‖zeroIntegral Y β γ‖ ≤ C * Real.sqrt Y / Real.sqrt (1 + |γ|) ∧
      (4 * Real.pi * |β| * Y ≤ |γ| → ‖zeroIntegral Y β γ‖ ≤ C * Real.sqrt Y / (1 + |γ|)))
    (Y β γ : ℝ) (hY : 2 ≤ Y) :
    ‖zeroIntegral Y β γ‖ ≤
      C * Real.sqrt Y * Real.sqrt (1 + 4 * Real.pi * |β| * Y) * (1 / (1 + |γ|)) := by
  obtain ⟨h1, h2⟩ := hI Y β γ hY
  have hG : 0 ≤ 4 * Real.pi * |β| * Y := by
    have := Real.pi_pos; positivity
  have hsY : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg _
  have hg0 : 0 < 1 + |γ| := by positivity
  have hsG1 : 1 ≤ Real.sqrt (1 + 4 * Real.pi * |β| * Y) := Real.one_le_sqrt.2 (by linarith)
  by_cases hc : 4 * Real.pi * |β| * Y ≤ |γ|
  · refine (h2 hc).trans ?_
    rw [div_eq_mul_one_div]
    have : C * Real.sqrt Y ≤ C * Real.sqrt Y * Real.sqrt (1 + 4 * Real.pi * |β| * Y) :=
      le_mul_of_one_le_right (by positivity) hsG1
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · push_neg at hc
    refine h1.trans ?_
    have hsg : 0 < Real.sqrt (1 + |γ|) := Real.sqrt_pos.2 hg0
    have hsq : Real.sqrt (1 + |γ|) * Real.sqrt (1 + |γ|) = 1 + |γ| := Real.mul_self_sqrt hg0.le
    have hle : Real.sqrt (1 + |γ|) ≤ Real.sqrt (1 + 4 * Real.pi * |β| * Y) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [div_le_iff₀ hsg]
    have e : C * Real.sqrt Y * Real.sqrt (1 + 4 * Real.pi * |β| * Y) * (1 / (1 + |γ|)) *
        Real.sqrt (1 + |γ|) = C * Real.sqrt Y * (Real.sqrt (1 + 4 * Real.pi * |β| * Y) *
          Real.sqrt (1 + |γ|) / (1 + |γ|)) := by ring
    rw [e]
    have : 1 ≤ Real.sqrt (1 + 4 * Real.pi * |β| * Y) * Real.sqrt (1 + |γ|) / (1 + |γ|) := by
      rw [le_div_iff₀ hg0]
      nlinarith
    exact le_mul_of_one_le_right (by positivity) this

/-- `Σ_ρ m_ρ/(1+|γ|) ≤ 2A log(T+4)(1 + log(⌊T⌋+1))` -/
lemma zero_harmonic {A : ℝ} (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (T : ℝ) (hT : 0 ≤ T) :
    ∑ ρ ∈ E4RH.Z (-T) T, E4RH.mult ρ * (1 / (1 + |ρ.im|)) ≤
      2 * A * Real.log (T + 4) * (1 + Real.log (⌊T⌋₊ + 1 : ℕ)) := by
  have hA0 := E4RH.A_nonneg hA
  have h := E4RH.zero_sum_bound hA T 0 hT (fun ρ => 1 / (1 + |ρ.im|))
    (fun ρ => by positivity) (fun ρ k hk1 _ => by
      simp only [sub_zero] at hk1 ⊢
      exact one_div_le_one_div_of_le (by positivity) (by linarith))
  simp only [abs_zero, mul_zero, zero_add] at h
  refine h.trans ?_
  have hl : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  exact mul_le_mul_of_nonneg_left (E4RH.sum_inv_le_log _) (by positivity)

lemma norm_zero_terms (hRH : RiemannHypothesis) {A : ℝ} (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) {C : ℝ} (hC : 0 < C)
    (hI : ∀ Y β γ : ℝ, 2 ≤ Y →
      ‖zeroIntegral Y β γ‖ ≤ C * Real.sqrt Y / Real.sqrt (1 + |γ|) ∧
      (4 * Real.pi * |β| * Y ≤ |γ| → ‖zeroIntegral Y β γ‖ ≤ C * Real.sqrt Y / (1 + |γ|)))
    (T Y β : ℝ) (hT : 0 ≤ T) (hY : 2 ≤ Y) :
    ‖∑ ρ ∈ E4RH.Z (-T) T, (riemannZeta.order ρ : ℂ) * zeroIntegral Y β ρ.im‖ ≤
      C * Real.sqrt Y * Real.sqrt (1 + 4 * Real.pi * |β| * Y) *
        (2 * A * Real.log (T + 4) * (1 + Real.log (⌊T⌋₊ + 1 : ℕ))) := by
  refine (norm_sum_le _ _).trans ?_
  have hK : 0 ≤ C * Real.sqrt Y * Real.sqrt (1 + 4 * Real.pi * |β| * Y) := by positivity
  calc ∑ ρ ∈ E4RH.Z (-T) T, ‖(riemannZeta.order ρ : ℂ) * zeroIntegral Y β ρ.im‖
      ≤ ∑ ρ ∈ E4RH.Z (-T) T, C * Real.sqrt Y * Real.sqrt (1 + 4 * Real.pi * |β| * Y) *
          (E4RH.mult ρ * (1 / (1 + |ρ.im|))) := by
        apply sum_le_sum
        intro ρ hρ
        rw [norm_mul, norm_order hρ]
        have := zeroIntegral_uniform hC hI Y β ρ.im hY
        have hm := E4RH.mult_nonneg_of_mem hρ
        calc E4RH.mult ρ * ‖zeroIntegral Y β ρ.im‖
            ≤ E4RH.mult ρ * (C * Real.sqrt Y * Real.sqrt (1 + 4 * Real.pi * |β| * Y) *
              (1 / (1 + |ρ.im|))) := mul_le_mul_of_nonneg_left this hm
          _ = _ := by ring
    _ = C * Real.sqrt Y * Real.sqrt (1 + 4 * Real.pi * |β| * Y) *
          ∑ ρ ∈ E4RH.Z (-T) T, E4RH.mult ρ * (1 / (1 + |ρ.im|)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (zero_harmonic hA T hT) hK

lemma norm_zsum_two (hRH : RiemannHypothesis) {A : ℝ} (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (T : ℝ) (hT : 0 ≤ T) :
    ‖zsum T 2‖ ≤ 6 * (2 * A * Real.log (T + 4) * (1 + Real.log (⌊T⌋₊ + 1 : ℕ))) := by
  unfold zsum
  refine (norm_sum_le _ _).trans ?_
  calc ∑ ρ ∈ E4RH.Z (-T) T, ‖((2 : ℝ) : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ)‖
      ≤ ∑ ρ ∈ E4RH.Z (-T) T, 6 * (E4RH.mult ρ * (1 / (1 + |ρ.im|))) := by
        apply sum_le_sum
        intro ρ hρ
        have hre := E4RH.re_of_RH hRH hρ
        have hρ0 := ne_zero_of_mem_Z hρ
        rw [norm_mul, norm_order hρ, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), hre]
        have hm := E4RH.mult_nonneg_of_mem hρ
        have hn : 0 < ‖ρ‖ := norm_pos_iff.2 hρ0
        have hn1 : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
        have hn2 : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
          have := Complex.abs_re_le_norm ρ; rw [hre] at this; norm_num at this; linarith
        have hs : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
        have hs0 : 0 ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
        have hg0 : 0 < 1 + |ρ.im| := by positivity
        have key : (2 : ℝ) ^ (1 / 2 : ℝ) / ‖ρ‖ ≤ 6 * (1 / (1 + |ρ.im|)) := by
          rw [div_le_iff₀ hn, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hg0]
          nlinarith
        calc (2 : ℝ) ^ (1 / 2 : ℝ) / ‖ρ‖ * E4RH.mult ρ ≤ 6 * (1 / (1 + |ρ.im|)) * E4RH.mult ρ :=
              mul_le_mul_of_nonneg_right key hm
          _ = _ := by ring
    _ = 6 * ∑ ρ ∈ E4RH.Z (-T) T, E4RH.mult ρ * (1 / (1 + |ρ.im|)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (zero_harmonic hA T hT) (by norm_num)

end

end DyadicGRH.TwistP

import E4RH.Explicit
import E4RH.Assembly

/-!
# Theorem 6.6 under RH alone

`selbergR_of_RH : RiemannHypothesis → SelbergMeanValueR 4 (1/5)`: the mean value
`∫_X^{2X} (ψ(x+h) - ψ(x) - h)² ≪ h X (log X)^4` for `X^{1/5} ≤ h ≤ X`, from the explicit formula on
windows (`explicit_window`, proved under RH) and the zero-sum mean square (`mean_square_SS`).
Since `1/5 < ϑ* = 0.38…`, Theorem 6.6 follows (`E4.growing_rhR`).
-/

namespace E4RH

open Real Complex Finset MeasureTheory intervalIntegral

noncomputable section

theorem selbergR_of_RH (hRH : RiemannHypothesis) : E4.SelbergMeanValueR 4 (1 / 5) := by
  obtain ⟨A, hA⟩ := localZeroCount_of_RH hRH
  obtain ⟨C, X₁, hC⟩ := explicit_window hRH
  have hA0 := A_nonneg hA
  refine ⟨2 * (14 * 24 * (40 * A) ^ 2) + 8 * |C| ^ 2, max X₁ 5, fun X h hX hXh hh hhX => ?_⟩
  have hX5 : 5 ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := by linarith
  obtain ⟨hl1, -, -, -, -, -⟩ := log_bounds X (by linarith)
  obtain ⟨T, hT1', hT2', hwin⟩ := hC X (le_trans (le_max_left _ _) hX)
  have hx3 : (125 : ℝ) ≤ X ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hX5 3; norm_num at this; linarith
  have hT1 : 1 ≤ T := by linarith
  set L := Real.log X with hLdef
  have h4 : 5 * X ^ 3 ≤ X ^ 4 := by
    have e : X ^ 4 = X * X ^ 3 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hX5 (by positivity)
  have hl2 : Real.log (3 * T + 4) ≤ 4 * L := by
    have := Real.log_le_log (show (0 : ℝ) < 3 * T + 4 by linarith) (show 3 * T + 4 ≤ X ^ 4 by linarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hl3 : 1 + Real.log (2 * T + 1) ≤ 5 * L := by
    have := Real.log_le_log (show (0 : ℝ) < 2 * T + 1 by linarith) (show 2 * T + 1 ≤ X ^ 4 by linarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  -- zero-sum part
  have hS := mean_square_SS hRH hA X h T (by linarith) (by linarith) hhX hT1
  have hB : 2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1)) ≤ 40 * A * L ^ 2 := by
    have h1 : 0 ≤ Real.log (3 * T + 4) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ 1 + Real.log (2 * T + 1) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * T + 1 by linarith); linarith
    calc 2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1))
        ≤ 2 * A * (4 * L) * (5 * L) := by
          gcongr <;> assumption
      _ = 40 * A * L ^ 2 := by ring
  have hB0 : 0 ≤ 2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1)) := by
    have h1 : 0 ≤ Real.log (3 * T + 4) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ 1 + Real.log (2 * T + 1) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * T + 1 by linarith); linarith
    positivity
  have hS' : ∫ x in X..2 * X, ‖SS h T x‖ ^ 2 ≤ 14 * 24 * (40 * A) ^ 2 * h * X * L ^ 4 := by
    refine hS.trans ?_
    have := pow_le_pow_left₀ hB0 hB 2
    calc 14 * h * X * (24 * (2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1))) ^ 2)
        ≤ 14 * h * X * (24 * (40 * A * L ^ 2) ^ 2) := by gcongr
      _ = 14 * 24 * (40 * A) ^ 2 * h * X * L ^ 4 := by ring
  -- explicit-formula part
  set D : ℝ → ℂ := fun y => ((Chebyshev.psi y : ℝ) : ℂ) - y +
    ∑ ρ ∈ Z (-T) T, (y : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ) with hD
  set E := |C| * X ^ (1 / 10 : ℝ) * L ^ 2 with hEdef
  have hDb : ∀ y ∈ Set.Icc X (3 * X), ‖D y‖ ≤ E := by
    intro y hy
    refine (hwin y hy).trans ?_
    rw [hEdef]
    have : 0 ≤ X ^ (1 / 10 : ℝ) * L ^ 2 := by positivity
    have := le_abs_self C
    nlinarith
  -- the decomposition `ψ(x+h) - ψ(x) - h = D(x+h) - D(x) - S(x)`
  have hdec : ∀ x : ℝ, (((Chebyshev.psi (x + h) - Chebyshev.psi x - h : ℝ)) : ℂ) =
      D (x + h) - D x - SS h T x := by
    intro x
    simp only [hD, SS, cc]
    have key : ∑ ρ ∈ Z (-T) T, ((x + h : ℝ) : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ) -
        ∑ ρ ∈ Z (-T) T, (x : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ) =
        ∑ ρ ∈ Z (-T) T, (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ * (riemannZeta.order ρ : ℂ) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ρ _; ring
    have e := Complex.ofReal_add x h
    rw [Complex.ofReal_sub, Complex.ofReal_sub]
    linear_combination e - key
  -- pointwise bound
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  have hpt : ∀ x ∈ Set.Icc X (2 * X), (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2 ≤
      2 * ‖SS h T x‖ ^ 2 + 8 * E ^ 2 := by
    intro x hx
    have h1 : |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ ‖SS h T x‖ + 2 * E := by
      have hn : |Chebyshev.psi (x + h) - Chebyshev.psi x - h| =
          ‖(((Chebyshev.psi (x + h) - Chebyshev.psi x - h : ℝ)) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hn, hdec x]
      have hDa := hDb (x + h) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hDb' := hDb x ⟨hx.1, by linarith [hx.2]⟩
      calc ‖D (x + h) - D x - SS h T x‖ ≤ ‖D (x + h)‖ + ‖D x‖ + ‖SS h T x‖ := by
            refine (norm_sub_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
        _ ≤ E + E + ‖SS h T x‖ := by gcongr
        _ = ‖SS h T x‖ + 2 * E := by ring
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    nlinarith [sq_nonneg (‖SS h T x‖ - 2 * E)]
  have hXX : X ≤ 2 * X := by linarith
  have hcont : ContinuousOn (fun x => 2 * ‖SS h T x‖ ^ 2 + 8 * E ^ 2) (Set.uIcc X (2 * X)) := by
    have : ContinuousOn (SS h T) (Set.uIcc X (2 * X)) := by
      unfold SS
      apply continuousOn_finsetSum; intro ρ _
      exact (contOn_cc h X (by linarith) hX0 ρ).mul continuousOn_const
    exact (continuousOn_const.mul (this.norm.pow 2)).add continuousOn_const
  have hf : IntervalIntegrable (fun x => (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2)
      volume X (2 * X) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hXX]
    exact E4.integrableOn_sq_psi h (by linarith) X (2 * X) hX0.le
  have hg := hcont.intervalIntegrable (μ := volume)
  have hmono := intervalIntegral.integral_mono_on hXX hf hg hpt
  have hSint : IntervalIntegrable (fun x => ‖SS h T x‖ ^ 2) volume X (2 * X) := by
    apply ContinuousOn.intervalIntegrable
    have : ContinuousOn (SS h T) (Set.uIcc X (2 * X)) := by
      unfold SS
      apply continuousOn_finsetSum; intro ρ _
      exact (contOn_cc h X (by linarith) hX0 ρ).mul continuousOn_const
    exact this.norm.pow 2
  have hgint : ∫ x in X..2 * X, (2 * ‖SS h T x‖ ^ 2 + 8 * E ^ 2) =
      2 * (∫ x in X..2 * X, ‖SS h T x‖ ^ 2) + 8 * E ^ 2 * X := by
    rw [intervalIntegral.integral_add (hSint.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  rw [hgint] at hmono
  refine hmono.trans ?_
  have hL0 : 0 ≤ L := by linarith
  have hE2 : E ^ 2 = |C| ^ 2 * X ^ (1 / 5 : ℝ) * L ^ 4 := by
    have e : (X ^ (1 / 10 : ℝ)) ^ 2 = X ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_natCast (X ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul hX0.le]; norm_num
    rw [hEdef, mul_pow, mul_pow, e]; ring
  rw [hE2]
  have hK0 : 0 ≤ 14 * 24 * (40 * A) ^ 2 := by positivity
  calc 2 * (∫ x in X..2 * X, ‖SS h T x‖ ^ 2) + 8 * (|C| ^ 2 * X ^ (1 / 5 : ℝ) * L ^ 4) * X
      ≤ 2 * (14 * 24 * (40 * A) ^ 2 * h * X * L ^ 4) + 8 * (|C| ^ 2 * h * L ^ 4) * X := by
        have t1 : 2 * (∫ x in X..2 * X, ‖SS h T x‖ ^ 2) ≤
            2 * (14 * 24 * (40 * A) ^ 2 * h * X * L ^ 4) := by linarith [hS']
        have t2 : 8 * (|C| ^ 2 * X ^ (1 / 5 : ℝ) * L ^ 4) * X ≤ 8 * (|C| ^ 2 * h * L ^ 4) * X := by
          gcongr
        linarith
    _ = (2 * (14 * 24 * (40 * A) ^ 2) + 8 * |C| ^ 2) * h * X * L ^ 4 := by ring


/-- **Theorem 6.6 under RH** (Mathlib's `RiemannHypothesis`), with no other input. -/
theorem growing_rh_of_RH (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧
      (E4.wt (n - p) : ℝ) ≤ (E4.cRH + ε) * logb 2 n :=
  E4.growing_rhR 4 (1 / 5) (by norm_num) (by linarith [E4.thetaStar_bounds.1])
    (selbergR_of_RH hRH) ε hε

theorem growing_rh_of_RH_02369 (hRH : RiemannHypothesis) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧
      (E4.wt (n - p) : ℝ) ≤ 0.2369 * logb 2 n := by
  have hc := E4.cRH_bounds
  obtain ⟨n₀, h⟩ := growing_rh_of_RH hRH (0.2369 - E4.cRH) (by linarith [hc.2])
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨p, hp, h1, h2, h3⟩ := h n hn
  exact ⟨p, hp, h1, h2, by rwa [show E4.cRH + (0.2369 - E4.cRH) = 0.2369 by ring] at h3⟩

/-- the conclusion of Theorem 6.6 under RH, in the form used by the corollaries -/
theorem growing_of_RH (hRH : RiemannHypothesis) : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ p : ℕ, p.Prime ∧ (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧
      (E4.wt (n - p) : ℝ) ≤ (E4.cRH + ε) * logb 2 n :=
  fun ε hε => growing_rh_of_RH hRH ε hε

/-- **Corollary 6.7(i), many ones, under RH** -/
theorem many_ones_of_RH (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ p : ℕ, p.Prime ∧ 2 ^ (L - 1) ≤ p ∧ p < 2 ^ L ∧
      (1 / 2 + 1 / (2 * logb 2 (2 + √3)) - ε) * L ≤ (E4.wt p : ℝ) :=
  E4.many_ones_of (growing_of_RH hRH) ε hε

open Classical in
/-- **Corollary 6.7(ii) under RH**: for `c ∈ (1/10, 1/4]`, the exceptional set at budget
`c log₂ n` up to `X` is `≪ X^{1-2c+ε}` (the restriction `c > 1/10` comes from the mean value being
proved here only for `h ≥ X^{1/5}`); for `c > c_RH` it is finite. -/
theorem exceptional_of_RH (hRH : RiemannHypothesis) :
    (∀ c : ℝ, 1 / 10 < c → c ≤ 1 / 4 → ∀ ε : ℝ, 0 < ε → ∃ A X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      ((((Finset.range (⌊X⌋₊ + 1)).filter (E4.Exc c)).card : ℕ) : ℝ) ≤
        A * X ^ (1 - 2 * c + ε)) ∧
    (∀ c : ℝ, E4.cRH < c → {n : ℕ | E4.Exc c n}.Finite) :=
  ⟨fun c hc1 hc2 ε hε => E4.exceptional_cL 4 (1 / 5) (by norm_num) (selbergR_of_RH hRH) c
      (by linarith) hc2 ε hε,
    fun c hc => E4.exceptional_finite (growing_of_RH hRH) c hc⟩

/-- **Corollary 6.7(i), few ones, under RH** -/
theorem few_ones_of_RH (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ p : ℕ, p.Prime ∧ 2 ^ (L - 1) ≤ p ∧ p < 2 ^ L ∧
      (E4.wt p : ℝ) ≤ (E4.cRH + ε) * L :=
  E4.few_ones_R 4 (1 / 5) (by norm_num) (by linarith [E4.thetaStar_bounds.1]) (selbergR_of_RH hRH) ε hε

/-- **Theorem 6.9 under RH**, for window exponents `ϑ ∈ (1/5, 1/2]` -/
theorem many_primes_of_RH (hRH : RiemannHypothesis) (lam ϑ : ℝ) (hϑ : 1 / 5 < ϑ) (hϑ2 : ϑ ≤ 1 / 2)
    (ha0 : 0 < (lam - ϑ / 2) / (1 - ϑ)) (ha1 : (lam - ϑ / 2) / (1 - ϑ) ≤ 1 / 2)
    (hcon : 1 - 2 * ϑ < (1 - ϑ) * E4.H2 ((lam - ϑ / 2) / (1 - ϑ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      X ^ (ϑ + (1 - ϑ) * E4.H2 ((lam - ϑ / 2) / (1 - ϑ)) - ε) ≤
        ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧ (E4.wt p : ℝ) ≤ lam * logb 2 X)).card
          : ℕ) : ℝ) :=
  E4.many_primes_few_ones 4 (1 / 5) (by norm_num) (selbergR_of_RH hRH) lam ϑ hϑ hϑ2 ha0 ha1 hcon ε hε

end

end E4RH

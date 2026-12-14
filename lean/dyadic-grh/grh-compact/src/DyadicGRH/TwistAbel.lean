import DyadicGRH.TwistVdC
import DyadicGRH.TwistExplicit
import DyadicGRH.TwistInterface

/-!
# Abel summation against the explicit formula

`abel_twist`: for `c 0 = c 1 = 0`, `A(t) = Σ_{k ≤ t} c k`, `Z(t) = Σ_{s ∈ S} w(s) t^s/s` and `f(t) = e(tβ)`,
`Σ_{k ≤ Y} c k f(k) = f(Y)(A(Y) + Z(Y)) − f(2) Z(2) − Σ_s w(s) ∫_2^Y t^{s−1} f − 2πiβ ∫_2^Y f (A + Z)`.
The boundary terms of the zero sum at `Y` cancel exactly.
-/

namespace DyadicGRH

open Complex Finset MeasureTheory

noncomputable section

lemma signedPhase_hasDerivAt (β t : ℝ) :
    HasDerivAt (fun t : ℝ => signedPhase (t * β)) (2 * Real.pi * I * β * signedPhase (t * β)) t := by
  unfold signedPhase
  have h1 : HasDerivAt (fun t : ℝ => ((t * β : ℝ) : ℂ)) (β : ℂ) t := by
    have := ((hasDerivAt_id t).mul_const β).ofReal_comp
    simpa using this
  have h2 := (h1.const_mul (2 * Real.pi * I)).cexp
  convert h2 using 1
  ring

lemma continuous_signedPhase (β : ℝ) : Continuous (fun t : ℝ => signedPhase (t * β)) := by
  unfold signedPhase; fun_prop

lemma pk_hasDerivAt {s : ℂ} (hs : s ≠ 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => E4RH.pk t s) ((t : ℂ) ^ (s - 1)) t := by
  have h := hasDerivAt_ofReal_cpow_const' ht.ne' (r := s - 1) (by
    intro h; apply hs; linear_combination h)
  simp only [sub_add_cancel] at h
  exact h

lemma continuousOn_pk (s : ℂ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => E4RH.pk t s) (Set.Icc a b) := by
  intro t ht
  by_cases hs : s = 0
  · subst hs; unfold E4RH.pk; simp only [div_zero]; exact continuousWithinAt_const
  · exact (pk_hasDerivAt hs (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt

lemma continuousOn_cpow_sub_one (s : ℂ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Set.Icc a b) := by
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
  exact Complex.ofReal_mem_slitPlane.2 ht0

/-- integration by parts for one zero -/
lemma zero_parts (β Y : ℝ) (hY : 2 ≤ Y) {s : ℂ} (hs : s ≠ 0) :
    2 * Real.pi * I * β * ∫ t in (2 : ℝ)..Y, E4RH.pk t s * signedPhase (t * β) =
      E4RH.pk Y s * signedPhase (Y * β) - E4RH.pk 2 s * signedPhase (2 * β) -
        ∫ t in (2 : ℝ)..Y, (t : ℂ) ^ (s - 1) * signedPhase (t * β) := by
  have hu : Set.uIcc 2 Y = Set.Icc 2 Y := Set.uIcc_of_le hY
  have hud : ∀ t ∈ Set.uIcc (2 : ℝ) Y, HasDerivAt (fun t : ℝ => E4RH.pk t s) ((t : ℂ) ^ (s - 1)) t := by
    intro t ht; rw [hu] at ht; exact pk_hasDerivAt hs (by linarith [ht.1])
  have hvd : ∀ t ∈ Set.uIcc (2 : ℝ) Y, HasDerivAt (fun t : ℝ => signedPhase (t * β))
      (2 * Real.pi * I * β * signedPhase (t * β)) t := fun t _ => signedPhase_hasDerivAt β t
  have hu' : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (s - 1)) volume 2 Y := by
    apply ContinuousOn.intervalIntegrable; rw [hu]; exact continuousOn_cpow_sub_one s (by norm_num)
  have hv' : IntervalIntegrable (fun t : ℝ => 2 * Real.pi * I * β * signedPhase (t * β)) volume 2 Y :=
    (continuous_const.mul (continuous_signedPhase β)).intervalIntegrable _ _
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hud hvd hu' hv'
  rw [← intervalIntegral.integral_const_mul]
  rw [show (fun t : ℝ => 2 * Real.pi * I * β * (E4RH.pk t s * signedPhase (t * β))) =
    fun t => E4RH.pk t s * (2 * Real.pi * I * β * signedPhase (t * β)) by funext t; ring]
  exact h

/-- **Abel summation against a zero sum.** -/
theorem abel_twist (c : ℕ → ℂ) (hc0 : c 0 = 0) (hc1 : c 1 = 0) (β Y : ℝ) (hY : 2 ≤ Y)
    (S : Finset ℂ) (w : ℂ → ℂ) (hS : ∀ s ∈ S, s ≠ 0) :
    ∑ k ∈ Icc 0 ⌊Y⌋₊, signedPhase ((k : ℝ) * β) * c k =
      signedPhase (Y * β) * ((∑ k ∈ Icc 0 ⌊Y⌋₊, c k) + ∑ s ∈ S, E4RH.pk Y s * w s) -
        signedPhase (2 * β) * (∑ s ∈ S, E4RH.pk 2 s * w s) -
        ∑ s ∈ S, w s * (∫ t in (2 : ℝ)..Y, (t : ℂ) ^ (s - 1) * signedPhase (t * β)) -
        2 * Real.pi * I * β * ∫ t in (2 : ℝ)..Y, signedPhase (t * β) *
          ((∑ k ∈ Icc 0 ⌊t⌋₊, c k) + ∑ s ∈ S, E4RH.pk t s * w s) := by
  set f : ℝ → ℂ := fun t => signedPhase (t * β) with hf
  have hderiv : ∀ t, deriv f t = 2 * Real.pi * I * β * f t := fun t => (signedPhase_hasDerivAt β t).deriv
  have hfd : ∀ t ∈ Set.Icc (2 : ℝ) Y, DifferentiableAt ℝ f t :=
    fun t _ => (signedPhase_hasDerivAt β t).differentiableAt
  have hfi : IntegrableOn (deriv f) (Set.Icc 2 Y) := by
    rw [show deriv f = fun t => 2 * Real.pi * I * β * f t from funext hderiv]
    exact (continuous_const.mul (continuous_signedPhase β)).integrableOn_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 Y hfd hfi
  set A : ℝ → ℂ := fun t => ∑ k ∈ Icc 0 ⌊t⌋₊, c k with hA
  set Z : ℝ → ℂ := fun t => ∑ s ∈ S, E4RH.pk t s * w s with hZ
  have hu : Set.uIcc 2 Y = Set.Icc 2 Y := Set.uIcc_of_le hY
  -- integrability
  have hfA : IntervalIntegrable (fun t => f t * A t) volume 2 Y := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hY]
    exact integrableOn_mul_sum_Icc c (by norm_num) (continuous_signedPhase β).integrableOn_Icc
  have hZc : ContinuousOn Z (Set.Icc 2 Y) := by
    simp only [hZ]
    exact continuousOn_finset_sum _ fun s _ => (continuousOn_pk s (by norm_num)).mul continuousOn_const
  have hfZ : IntervalIntegrable (fun t => f t * Z t) volume 2 Y := by
    apply ContinuousOn.intervalIntegrable; rw [hu]
    exact (continuous_signedPhase β).continuousOn.mul hZc
  -- the Abel integral
  have h1 : ∫ t in Set.Ioc 2 Y, deriv f t * A t = 2 * Real.pi * I * β * ∫ t in (2 : ℝ)..Y, f t * A t := by
    rw [← intervalIntegral.integral_of_le hY, ← intervalIntegral.integral_const_mul]
    congr 1; funext t; rw [hderiv]; ring
  -- split `A = (A + Z) − Z`
  have h2 : ∫ t in (2 : ℝ)..Y, f t * A t =
      (∫ t in (2 : ℝ)..Y, f t * (A t + Z t)) - ∫ t in (2 : ℝ)..Y, f t * Z t := by
    rw [← intervalIntegral.integral_sub (by
      have := hfA.add hfZ; refine this.congr ?_; intro t _; simp only [Pi.add_apply]; ring) hfZ]
    congr 1; funext t; ring
  -- the zero sum
  have h3 : 2 * Real.pi * I * β * ∫ t in (2 : ℝ)..Y, f t * Z t =
      ∑ s ∈ S, w s * (E4RH.pk Y s * f Y - E4RH.pk 2 s * f 2 -
        ∫ t in (2 : ℝ)..Y, (t : ℂ) ^ (s - 1) * f t) := by
    have hsplit : ∫ t in (2 : ℝ)..Y, f t * Z t =
        ∑ s ∈ S, w s * ∫ t in (2 : ℝ)..Y, E4RH.pk t s * f t := by
      simp only [hZ, Finset.mul_sum]
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext t; ring
      · intro s _
        apply ContinuousOn.intervalIntegrable; rw [hu]
        exact (continuous_signedPhase β).continuousOn.mul ((continuousOn_pk s (by norm_num)).mul continuousOn_const)
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← zero_parts β Y hY (hS s hs)]
    ring
  have h4 : ∑ s ∈ S, w s * (E4RH.pk Y s * f Y - E4RH.pk 2 s * f 2 -
        ∫ t in (2 : ℝ)..Y, (t : ℂ) ^ (s - 1) * f t) =
      f Y * Z Y - f 2 * Z 2 - ∑ s ∈ S, w s * ∫ t in (2 : ℝ)..Y, (t : ℂ) ^ (s - 1) * f t := by
    simp only [hZ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [habel, h1, h2, mul_sub, h3, h4]
  ring

end

end DyadicGRH

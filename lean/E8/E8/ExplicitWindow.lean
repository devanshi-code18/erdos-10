import E8.Inputs
import Mathlib.NumberTheory.AbelSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Windowed explicit formula for a primitive character

The character-level partial summation in Step 3 of `sections/growing.tex`.
All nontrivial zeros up to the height cutoff enter the first expansion; the
Gauss sum over characters and the later oscillatory estimates are separate.
-/

namespace E8

open MeasureTheory Set
open scoped BigOperators Interval

/-- Weighted von Mangoldt sum over `a < n ≤ b`. -/
noncomputable def weightedCharacterMangoldt {r : ℕ+}
    (χ : DirichletCharacter ℂ (r : ℕ)) (g : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
    g n * ((ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod (r : ℕ)))

/-- The archimedean integral of a test function, on the integration interval. -/
noncomputable def testIntegral (g : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ t in a..b, g t

/-- The archimedean zero integral with the actual complex power `t^(ρ−1)`. -/
noncomputable def testZeroIntegral (g : ℝ → ℂ) (a b : ℝ) (ρ : ℂ) : ℂ :=
  ∫ t in a..b, g t * (t : ℂ) ^ (ρ - 1)

private theorem characterPsi_eq_Icc {r : ℕ+} (χ : DirichletCharacter ℂ (r : ℕ)) (t : ℝ) :
    characterPsi χ t = ∑ n ∈ Finset.Icc 0 ⌊t⌋₊,
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod (r : ℕ)) := by
  rw [characterPsi, Finset.range_eq_Ico, Finset.Ico_add_one_right_eq_Icc]

private theorem hasDerivAt_weightedZeroPrimitive (m ρ : ℂ) {t : ℝ}
    (ht : 0 < t) (hρ : ρ ≠ 0) :
    HasDerivAt (fun t : ℝ => m * (t : ℂ) ^ ρ / ρ) (m * (t : ℂ) ^ (ρ - 1)) t := by
  convert (((hasDerivAt_ofReal_cpow_const ht.ne' hρ).const_mul m).div_const ρ) using 1
  rw [mul_left_comm m, mul_div_cancel_left₀ _ hρ]

/-- Partial summation of I3 for any `C¹` test function vanishing at both endpoints.
`T ≤ a` keeps the entire integration interval in the range of I3. The same
absolute constant works for all characters, cutoffs and test functions.
The error is the endpoint majorant for I3 times the `L¹` norm of the derivative.
The constant `Bχ` cancels and is absent from the conclusion. -/
theorem explicitFormula_testFunction (hI3 : I3) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ+) (χ : DirichletCharacter ℂ (r : ℕ)), χ.IsPrimitive →
        ∀ (a b T : ℝ) (g : ℝ → ℂ), 2 ≤ T → T ≤ a → a ≤ b →
          ContDiff ℝ 1 g → g a = 0 → g b = 0 →
          ∃ hZ : (truncatedDirichletZeros χ T).Finite,
            ‖weightedCharacterMangoldt χ g a b -
              ((if (r : ℕ) = 1 then (1 : ℂ) else 0) * testIntegral g a b -
                ∑ ρ ∈ hZ.toFinset, (dirichletZeroMultiplicity χ ρ : ℂ) *
                  testZeroIntegral g a b ρ)‖ ≤
              C * (b / T) * Real.log (((r : ℕ) : ℝ) * b) ^ 2 *
                (∫ t in a..b, ‖deriv g t‖) := by
  obtain ⟨C, hC, hData⟩ := hI3
  refine ⟨C, hC, ?_⟩
  intro r χ hχ a b T g hT hTa hab hg hga hgb
  obtain ⟨B, hData⟩ := hData r χ hχ
  obtain ⟨hZ, _⟩ := hData b T hT (hTa.trans hab)
  refine ⟨hZ, ?_⟩
  classical
  let δ : ℂ := if (r : ℕ) = 1 then 1 else 0
  let m (ρ : ℂ) : ℂ := (dirichletZeroMultiplicity χ ρ : ℂ)
  let M (t : ℝ) : ℂ :=
    δ * (t : ℂ) - (∑ ρ ∈ hZ.toFinset, m ρ * Complex.cpow (t : ℂ) ρ / ρ) + B
  let D (ρ : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (ρ - 1)
  let K (t : ℝ) : ℂ := δ - ∑ ρ ∈ hZ.toFinset, m ρ * D ρ t
  let R : ℝ := ((r : ℕ) : ℝ)
  let E : ℝ := C * (b / T) * Real.log (R * b) ^ 2
  have ha : 0 < a := lt_of_lt_of_le (by linarith : 0 < T) hTa
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hpos (t : ℝ) (ht : t ∈ uIcc a b) : 0 < t :=
    ha.trans_le ((huIcc ▸ ht).1)
  have hDiffM (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt M (K t) t := by
    have hd : HasDerivAt (fun t : ℝ => δ * (t : ℂ)) δ t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul δ)
    have hsum : HasDerivAt (fun t : ℝ => ∑ ρ ∈ hZ.toFinset, m ρ * (t : ℂ) ^ ρ / ρ)
        (∑ ρ ∈ hZ.toFinset, m ρ * D ρ t) t := by
      refine HasDerivAt.fun_sum fun ρ hρ => hasDerivAt_weightedZeroPrimitive _ _ (hpos t ht) ?_
      have hr := (hZ.mem_toFinset.mp hρ).1.1
      intro heq
      simp [heq] at hr
    exact (hd.sub hsum).add_const B
  have hContM : ContinuousOn M (uIcc a b) := fun t ht =>
    (hDiffM t ht).continuousAt.continuousWithinAt
  have hD (ρ : ℂ) : ContinuousOn (D ρ) (uIcc a b) := by
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const t (ρ - 1)
      (.inr (hpos t ht).ne')).continuousWithinAt
  have hContK : ContinuousOn K (uIcc a b) := by
    exact continuousOn_const.sub (continuousOn_finsetSum _ fun ρ _ => continuousOn_const.mul (hD ρ))
  have hg' : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hparts : (∫ t in a..b, g t * K t) = -(∫ t in a..b, deriv g t * M t) := by
    simpa only [hgb, hga, zero_mul, sub_zero, zero_sub] using
      intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
        (fun t _ => (hg.differentiable (by decide) t).hasDerivAt) hDiffM
        hg'.continuousOn.intervalIntegrable hContK.intervalIntegrable
  have hmain : (∫ t in a..b, g t * K t) =
      δ * testIntegral g a b - ∑ ρ ∈ hZ.toFinset, m ρ * testZeroIntegral g a b ρ := by
    have hρint (ρ : ℂ) : IntervalIntegrable (fun t => g t * (m ρ * D ρ t)) volume a b :=
      (hg.continuous.continuousOn.mul (continuousOn_const.mul (hD ρ))).intervalIntegrable
    have hsumInt : IntervalIntegrable (fun t => ∑ ρ ∈ hZ.toFinset, g t * (m ρ * D ρ t))
        volume a b :=
      (continuousOn_finsetSum _ fun ρ _ =>
        hg.continuous.continuousOn.mul (continuousOn_const.mul (hD ρ))).intervalIntegrable
    simp_rw [K, mul_sub, Finset.mul_sum]
    have hδint : IntervalIntegrable (fun t => g t * δ) volume a b :=
      (hg.continuous.mul_const δ).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_sub hδint hsumInt,
      intervalIntegral.integral_finsetSum (fun ρ _ => hρint ρ), intervalIntegral.integral_mul_const]
    rw [mul_comm (∫ t in a..b, g t) δ]
    congr 1
    exact Finset.sum_congr rfl fun ρ _ => by
      rw [testZeroIntegral, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by dsimp [D]; ring
  have hAbel : weightedCharacterMangoldt χ g a b = -(∫ t in a..b, deriv g t * characterPsi χ t) := by
    have h := sum_mul_eq_sub_sub_integral_mul
      (fun (n : ℕ) => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod (r : ℕ)))
      ha.le hab (fun t _ => hg.differentiable (by decide) t) hg'.continuousOn.integrableOn_Icc
    simpa only [weightedCharacterMangoldt, characterPsi_eq_Icc, hga, hgb, zero_mul, sub_zero,
      zero_sub, intervalIntegral.integral_of_le hab] using h
  have hψint : IntervalIntegrable (fun t => deriv g t * characterPsi χ t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    simp only [characterPsi_eq_Icc]
    exact integrableOn_mul_sum_Icc _ ha.le hg'.continuousOn.integrableOn_Icc
  have hMint : IntervalIntegrable (fun t => deriv g t * M t) volume a b :=
    (hg'.continuousOn.mul hContM).intervalIntegrable
  have herror : weightedCharacterMangoldt χ g a b - (∫ t in a..b, g t * K t) =
      -(∫ t in a..b, deriv g t * (characterPsi χ t - M t)) := by
    rw [hAbel, hparts]
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hψint hMint]
    ring
  change ‖weightedCharacterMangoldt χ g a b -
    (δ * testIntegral g a b - ∑ ρ ∈ hZ.toFinset, m ρ * testZeroIntegral g a b ρ)‖ ≤
      E * (∫ t in a..b, ‖deriv g t‖)
  rw [← hmain, herror, norm_neg, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hab _
    (continuous_const.mul hg'.norm).continuousOn.intervalIntegrable
  filter_upwards with t ht
  have htT : T ≤ t := hTa.trans ht.1.le
  have ht0 : 0 < t := ha.trans ht.1
  have hT0 : 0 < T := by linarith
  have hb0 : 0 ≤ b := ha.le.trans hab
  obtain ⟨hZt, hI3t⟩ := hData t T hT htT
  have hr1 : 1 ≤ R := by
    change (1 : ℝ) ≤ ((r : ℕ) : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt r.pos)
  have hrt1 : 1 ≤ R * t := by
    have ht1 : 1 ≤ t := by linarith
    nlinarith
  have hlog : Real.log (R * t) ≤ Real.log (R * b) :=
    Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have hE : ‖characterPsi χ t - M t‖ ≤ E := by
    have hI3t' : ‖characterPsi χ t - M t‖ ≤ C * (t / T) * Real.log (R * t) ^ 2 := by
      have hZeq : hZt.toFinset = hZ.toFinset := rfl
      rw [hZeq] at hI3t
      simpa only [M, m, δ, R, ite_mul, one_mul, zero_mul] using hI3t
    refine hI3t'.trans (mul_le_mul ?_ ?_ (sq_nonneg _) (by positivity))
    · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht.2 hT0.le) hC.le
    · exact pow_le_pow_left₀ (Real.log_nonneg hrt1) hlog 2
  change ‖deriv g t * (characterPsi χ t - M t)‖ ≤ E * ‖deriv g t‖
  rw [norm_mul, mul_comm E]
  exact mul_le_mul_of_nonneg_left hE (norm_nonneg _)

/-- The exact paper test function `w(t/Y)e(βt)`. -/
noncomputable def archWindowKernel (w : ℝ → ℝ) (Y β t : ℝ) : ℂ :=
  (w (t / Y) : ℂ) * circleExp (β * t)

/-- The paper's `I(β)` as an integral over the real line. -/
noncomputable def archWindowI (w : ℝ → ℝ) (Y β : ℝ) : ℂ :=
  ∫ t : ℝ, archWindowKernel w Y β t

/-- The paper's `F_ρ(β)`, including `t^(ρ−1)`. -/
noncomputable def archWindowF (w : ℝ → ℝ) (Y β : ℝ) (ρ : ℂ) : ℂ :=
  ∫ t : ℝ, archWindowKernel w Y β t * (t : ℂ) ^ (ρ - 1)

private theorem window_endpoints {w : ℝ → ℝ} (hw : Continuous w)
    (hs : Function.support w ⊆ Icc (1 / 2 : ℝ) 3) : w (1 / 2) = 0 ∧ w 3 = 0 := by
  have hL : EqOn w (fun _ => 0) (Iio (1 / 2)) := fun t ht =>
    Function.notMem_support.mp (fun ht' => (not_le_of_gt ht) (hs ht').1)
  have hR : EqOn w (fun _ => 0) (Ioi 3) := fun t ht =>
    Function.notMem_support.mp (fun ht' => (not_le_of_gt ht) (hs ht').2)
  exact ⟨hL.closure hw continuous_const (by simp [closure_Iio]),
    hR.closure hw continuous_const (by simp [closure_Ioi])⟩

private theorem window_kernel_endpoints {w : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y) (β : ℝ)
    (hw : Continuous w) (hs : Function.support w ⊆ Icc (1 / 2 : ℝ) 3) :
    archWindowKernel w Y β (Y / 2) = 0 ∧ archWindowKernel w Y β (3 * Y) = 0 := by
  obtain ⟨hL, hR⟩ := window_endpoints hw hs
  have hL' : Y / 2 / Y = 1 / 2 := by field_simp
  have hR' : 3 * Y / Y = 3 := mul_div_cancel_right₀ _ hY.ne'
  constructor
  · rw [archWindowKernel, hL', hL, Complex.ofReal_zero, zero_mul]
  · rw [archWindowKernel, hR', hR, Complex.ofReal_zero, zero_mul]

private theorem window_kernel_zero_off {w : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y) (β : ℝ)
    (hw : Continuous w) (hs : Function.support w ⊆ Icc (1 / 2 : ℝ) 3) :
    ∀ t ∉ Ioc (Y / 2) (3 * Y), archWindowKernel w Y β t = 0 := by
  intro t ht
  by_cases heq : t = Y / 2
  · rw [heq]
    exact (window_kernel_endpoints hY β hw hs).1
  · have hz : w (t / Y) = 0 := Function.notMem_support.mp fun hz => by
      have hh := hs hz
      have hl : Y / 2 ≤ t := by
        have h := (le_div_iff₀ hY).mp hh.1
        linarith
      exact ht ⟨lt_of_le_of_ne hl (Ne.symm heq), (div_le_iff₀ hY).mp hh.2⟩
    simp [archWindowKernel, hz]

private theorem contDiff_window_kernel {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (Y β : ℝ) :
    ContDiff ℝ 1 (archWindowKernel w Y β) := by
  have hw' : ContDiff ℝ 1 (fun t : ℝ => (w (t / Y) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hw.comp (contDiff_id.div_const Y))
  have hArg : ContDiff ℝ 1 (fun t : ℝ => ((2 * Real.pi * (β * t) : ℝ) : ℂ) * Complex.I) := by
    have hReal : ContDiff ℝ 1 (fun t : ℝ => 2 * Real.pi * (β * t)) := by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp hReal).mul contDiff_const
  exact hw'.mul (Complex.contDiff_exp.comp hArg)

private theorem norm_circleExp_eq_one (x : ℝ) : ‖circleExp x‖ = 1 := by
  rw [circleExp, Complex.norm_exp]
  simp [Complex.mul_re]

private theorem hasDerivAt_circleExp_linear (β t : ℝ) :
    HasDerivAt (fun u : ℝ => circleExp (β * u))
      (circleExp (β * t) * (((2 * Real.pi * β : ℝ) : ℂ) * Complex.I)) t := by
  let k : ℝ := 2 * Real.pi * β
  have hlin : HasDerivAt (fun u : ℝ => k * u) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have H := (hlin.ofReal_comp.mul_const Complex.I).cexp
  have heq (u : ℝ) : (k * u) = 2 * Real.pi * (β * u) := by dsimp [k]; ring
  simpa only [circleExp, heq, k] using H

private theorem norm_deriv_window_kernel_le {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    {Y : ℝ} (hY : 0 < Y) {M β t : ℝ} (hw₀ : ‖w (t / Y)‖ ≤ 1)
    (hw₁ : ‖deriv w (t / Y)‖ ≤ M) :
    ‖deriv (archWindowKernel w Y β) t‖ ≤ M / Y + 2 * Real.pi * |β| := by
  have hlin : HasDerivAt (fun u : ℝ => u / Y) (1 / Y) t := (hasDerivAt_id t).div_const Y
  have hw' := ((hw.differentiable (by decide) (t / Y)).hasDerivAt.comp t hlin).ofReal_comp
  have hd := hw'.fun_mul (hasDerivAt_circleExp_linear β t)
  simp only [Function.comp_apply] at hd
  change ‖deriv (fun t : ℝ => (w (t / Y) : ℂ) * circleExp (β * t)) t‖ ≤ _
  rw [hd.deriv]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, norm_circleExp_eq_one, Complex.norm_I, mul_one, one_mul,
    Real.norm_eq_abs, abs_div, abs_one, abs_of_pos hY,
    abs_of_pos Real.pi_pos, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply add_le_add
  · rw [one_div, ← div_eq_mul_inv]
    simpa only [Real.norm_eq_abs] using div_le_div_of_nonneg_right hw₁ hY.le
  · simpa only [Real.norm_eq_abs, one_mul] using mul_le_mul_of_nonneg_right hw₀
      (show 0 ≤ 2 * Real.pi * |β| by positivity)

/-- Character-level expansion in Step 3 for the paper's compactly supported
window. No Gauss summation or low-zero estimate is included. The absolute
constant is uniform in `r,Y,T,β` and can depend on the fixed `w`. The condition
`r ≤ Y` is used only to replace `log(3rY)` by `3 log Y`; the generic lemma
`explicitFormula_testFunction` does not need it. Only `C¹` and the `[0,1]` size
bound are needed, not the plateau condition. -/
theorem explicitFormula_archWindow (hI3 : I3) (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w)
    (hs : Function.support w ⊆ Icc (1 / 2 : ℝ) 3) (hw₁ : ∀ t, ‖w t‖ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ+) (χ : DirichletCharacter ℂ (r : ℕ)), χ.IsPrimitive →
        ∀ (Y T β : ℝ), 2 ≤ T → T ≤ Y / 2 → ((r : ℕ) : ℝ) ≤ Y →
          ∃ hZ : (truncatedDirichletZeros χ T).Finite,
            ‖weightedCharacterMangoldt χ (archWindowKernel w Y β) (Y / 2) (3 * Y) -
              ((if (r : ℕ) = 1 then (1 : ℂ) else 0) * archWindowI w Y β -
                ∑ ρ ∈ hZ.toFinset, (dirichletZeroMultiplicity χ ρ : ℂ) *
                  archWindowF w Y β ρ)‖ ≤
              C * (Y / T) * (1 + Y * |β|) * Real.log Y ^ 2 := by
  obtain ⟨C, hC, hexpl⟩ := explicitFormula_testFunction hI3
  obtain ⟨M', hM'⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3))
    (hw.continuous_deriv le_rfl).continuousOn
  let M := max M' 0
  have hM₀ : 0 ≤ M := le_max_right _ _
  have hM (s : ℝ) (hs' : s ∈ Icc (1 / 2 : ℝ) 3) : ‖deriv w s‖ ≤ M :=
    (hM' s hs').trans (le_max_left _ _)
  refine ⟨81 * C * (M + 2 * Real.pi), by positivity, ?_⟩
  intro r χ hχ Y T β hT hTY hrY
  have hY : 0 < Y := by linarith
  have hY₃ : 3 ≤ Y := by linarith
  have hT₀ : 0 < T := by linarith
  have hab : Y / 2 ≤ 3 * Y := by linarith
  let g := archWindowKernel w Y β
  have hg : ContDiff ℝ 1 g := contDiff_window_kernel hw Y β
  obtain ⟨ha, hb⟩ := window_kernel_endpoints hY β hw.continuous hs
  obtain ⟨hZ, hbound⟩ := hexpl r χ hχ (Y / 2) (3 * Y) T g hT hTY hab hg ha hb
  refine ⟨hZ, ?_⟩
  have hzero := window_kernel_zero_off hY β hw.continuous hs
  have hIe : testIntegral g (Y / 2) (3 * Y) = archWindowI w Y β := by
    rw [testIntegral, archWindowI, intervalIntegral.integral_of_le hab]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hzero
  have hFe (ρ : ℂ) : testZeroIntegral g (Y / 2) (3 * Y) ρ = archWindowF w Y β ρ := by
    rw [testZeroIntegral, archWindowF, intervalIntegral.integral_of_le hab]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      change archWindowKernel w Y β t * (t : ℂ) ^ (ρ - 1) = 0
      rw [hzero t ht, zero_mul]
  simp only [hIe, hFe] at hbound
  have hdInt : (∫ t in Y / 2..3 * Y, ‖deriv g t‖) ≤
      3 * (M + 2 * Real.pi) * (1 + Y * |β|) := by
    have hpoint (t : ℝ) (ht : t ∈ Icc (Y / 2) (3 * Y)) :
        ‖deriv g t‖ ≤ M / Y + 2 * Real.pi * |β| := by
      apply norm_deriv_window_kernel_le hw hY (hw₁ _)
      exact hM _ ⟨(le_div_iff₀ hY).mpr (by linarith [ht.1]),
        (div_le_iff₀ hY).mpr ht.2⟩
    have hnormInt : IntervalIntegrable (fun t => ‖deriv g t‖) volume (Y / 2) (3 * Y) :=
      (hg.continuous_deriv le_rfl).norm.continuousOn.intervalIntegrable
    calc
      _ ≤ ∫ _t in Y / 2..3 * Y, M / Y + 2 * Real.pi * |β| :=
        intervalIntegral.integral_mono_on hab hnormInt intervalIntegrable_const hpoint
      _ = (5 / 2 : ℝ) * (M + (2 * Real.pi) * (Y * |β|)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp
        ring
      _ ≤ _ := by
        have hπ : 0 ≤ 2 * Real.pi := by positivity
        have hbβ : 0 ≤ Y * |β| := by positivity
        nlinarith [mul_nonneg hM₀ hbβ, mul_nonneg hπ hbβ]
  let R : ℝ := ((r : ℕ) : ℝ)
  have hr1 : 1 ≤ R := by
    change (1 : ℝ) ≤ ((r : ℕ) : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt r.pos)
  have hRarg : 1 ≤ R * (3 * Y) := by nlinarith
  have hlog : Real.log (R * (3 * Y)) ≤ 3 * Real.log Y := by
    have hl : R * (3 * Y) ≤ Y ^ (3 : ℕ) := by
      calc
        _ ≤ Y * (3 * Y) := mul_le_mul_of_nonneg_right hrY (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hY₃) (sq_nonneg Y)]
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by linarith : 0 < R * (3 * Y)) hl
  have hd₀ : 0 ≤ 3 * (M + 2 * Real.pi) * (1 + Y * |β|) := by positivity
  refine hbound.trans ?_
  change C * (3 * Y / T) * Real.log (R * (3 * Y)) ^ 2 *
      (∫ t in Y / 2..3 * Y, ‖deriv g t‖) ≤ _
  calc
    _ ≤ C * (3 * Y / T) * Real.log (R * (3 * Y)) ^ 2 *
        (3 * (M + 2 * Real.pi) * (1 + Y * |β|)) :=
      mul_le_mul_of_nonneg_left hdInt (by positivity)
    _ ≤ C * (3 * Y / T) * (3 * Real.log Y) ^ 2 *
        (3 * (M + 2 * Real.pi) * (1 + Y * |β|)) := by
      apply mul_le_mul_of_nonneg_right _ hd₀
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hRarg) hlog 2)
        (by positivity)
    _ = _ := by ring

/-- The finite window sum is exactly the full von Mangoldt sum: all terms
outside the window vanish, including its left boundary. -/
theorem weightedCharacterMangoldt_archWindow_eq_tsum {r : ℕ+}
    (χ : DirichletCharacter ℂ (r : ℕ)) {w : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y) (β : ℝ)
    (hw : Continuous w) (hs : Function.support w ⊆ Icc (1 / 2 : ℝ) 3) :
    weightedCharacterMangoldt χ (archWindowKernel w Y β) (Y / 2) (3 * Y) =
      ∑' n : ℕ, archWindowKernel w Y β n *
        ((ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod (r : ℕ))) := by
  rw [weightedCharacterMangoldt]
  symm
  apply tsum_eq_sum
  intro n hn
  have hn' : (n : ℝ) ∉ Ioc (Y / 2) (3 * Y) := by
    intro hm
    exact hn (Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hm.1,
      (Nat.le_floor_iff (by positivity)).mpr hm.2⟩)
  rw [window_kernel_zero_off hY β hw hs n hn', zero_mul]

/-- The retained and discarded zero bands split the height-truncated sum exactly.
The real-part boundary `4/5` belongs to the discarded band. This lemma does not
estimate the discarded band. -/
theorem archWindow_split_zero_sum {r : ℕ+} (χ : DirichletCharacter ℂ (r : ℕ))
    (w : ℝ → ℝ) (Y β : ℝ) (Z : Finset ℂ) :
    (∑ ρ ∈ Z, (dirichletZeroMultiplicity χ ρ : ℂ) * archWindowF w Y β ρ) =
      (∑ ρ ∈ Z with (4 / 5 : ℝ) < ρ.re,
        (dirichletZeroMultiplicity χ ρ : ℂ) * archWindowF w Y β ρ) +
      ∑ ρ ∈ Z with ρ.re ≤ (4 / 5 : ℝ),
        (dirichletZeroMultiplicity χ ρ : ℂ) * archWindowF w Y β ρ := by
  classical
  simpa only [not_lt] using (Finset.sum_filter_add_sum_filter_not Z
    (fun ρ : ℂ => (4 / 5 : ℝ) < ρ.re)
    (fun ρ : ℂ => (dirichletZeroMultiplicity χ ρ : ℂ) * archWindowF w Y β ρ)).symm

end E8

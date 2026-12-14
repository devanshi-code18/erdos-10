import E8.MinorArc
import E8.ExplicitWindow
import E8.Section6Digits

/-! # The low-value and high minor-arc energy estimates -/
namespace E8
open Finset Set MeasureTheory

lemma romanoff_average_eq_lacunary (L : ℕ) (α : ℝ) :
    Romanoff.powerAverage L α = lacunary α L := by
  unfold Romanoff.powerAverage lacunary
  apply congrArg (fun c : ℂ => c/(L:ℂ))
  apply sum_congr rfl
  intro j _
  rw [Romanoff.phase_eq_circleExp,circleExp_eq,phase]
  simp [Romanoff.phase_cast_shift]

/-- Supply the concrete bump derivative to the partial summation theorem. -/
theorem primeSum_minor_of_I1 (h₁ : I1) (w : ℝ → ℝ) (h₁w : ContDiff ℝ 1 w)
    (hSupp : Function.support w ⊆ Set.Icc (1/2:ℝ) 3) :
    ∃ C > 0, ∃ B ≥ 0,
    ∀ (Y P α : ℝ), 2 ≤ Y → 1 ≤ P → 2*P ≤ Y → P ≤ Y^(2/5:ℝ) →
      ¬ onMajorArc Y P α → ‖Romanoff.primeSum w Y α‖ ≤
        C*(Y/Real.sqrt P)*Real.log (6*Y)^4 + B*Real.sqrt Y := by
  classical
  have hdc : Continuous (deriv w) := by
    have hc : ContDiff ℝ ((0 : WithTop ℕ∞)+1) w := by simpa using h₁w
    exact (contDiff_succ_iff_deriv.mp hc).2.2.continuous
  obtain ⟨D,hD⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    ((isCompact_Icc (a := (1/2:ℝ)) (b := 3)).image hdc).isBounded
  let M := |D|+1
  have hM : 0<M := by dsimp [M]; positivity
  have hder : ∀ t ∈ Set.Icc (1/2:ℝ) 3, ‖deriv w t‖ ≤ M := by
    intro t ht
    have hh := hD (Set.mem_image_of_mem (deriv w) ht)
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hh
    dsimp [M]
    linarith [le_abs_self D]
  have hEnd (x : ℝ) (hx : x≤1/2 ∨ 3≤x) : w x=0 := by
    rcases hx with h | h
    · have hleft : EqOn w (fun _ => 0) (Iio (1/2)) := fun t ht =>
        Function.notMem_support.mp (fun ht' => (not_le_of_gt ht) (hSupp ht').1)
      exact hleft.closure h₁w.continuous continuous_const (by simpa [closure_Iio] using h)
    · have hright : EqOn w (fun _ => 0) (Ioi 3) := fun t ht =>
        Function.notMem_support.mp (fun ht' => (not_le_of_gt ht) (hSupp ht').2)
      exact hright.closure h₁w.continuous continuous_const (by simpa [closure_Ioi] using h)
  obtain ⟨C,hC,B,hB,hminor⟩ := tapered_prime_minorBound h₁
  refine ⟨(5/2)*M*C,by positivity,(5/2)*M*B,by positivity,?_⟩
  intro Y P α hY hP hPY hPow hmi
  have hY' : 0<Y := by linarith
  let g : ℝ → ℂ := fun t => (w (t/Y):ℂ)
  have hc : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp (h₁w.comp (contDiff_id.div_const Y))
  have hf (t : ℝ) : HasDerivAt g (↑(deriv w (t/Y)*(1/Y))) t := by
    exact (((h₁w.differentiable (by decide) (t/Y)).hasDerivAt).comp t ((hasDerivAt_id t).div_const Y)).ofReal_comp
  have hfC : Continuous (deriv g) := by
    have hcc : ContDiff ℝ ((0 : WithTop ℕ∞)+1) g := by simpa using hc
    exact (contDiff_succ_iff_deriv.mp hcc).2.2.continuous
  have hga : g (Y/2)=0 := by
    dsimp [g]
    rw [show Y/2/Y=1/2 by field_simp]
    exact_mod_cast hEnd (1/2) (Or.inl le_rfl)
  have hgb : g (3*Y)=0 := by
    dsimp [g]
    rw [mul_div_cancel_right₀ _ hY'.ne']
    exact_mod_cast hEnd 3 (Or.inr le_rfl)
  have hgD (t : ℝ) (ht : t∈Set.Icc (Y/2) (3*Y)) : ‖deriv g t‖ ≤ M/Y := by
    rw [(hf t).deriv,Complex.norm_real,norm_mul,
      Real.norm_of_nonneg (show 0≤(1:ℝ)/Y by positivity),mul_one_div]
    apply div_le_div_of_nonneg_right _ hY'.le
    exact hder _ ⟨(le_div_iff₀ hY').2 (by linarith [ht.1]),(div_le_iff₀ hY').2 ht.2⟩
  have hp := hminor Y P α M g hY hP hPY hPow hM.le hmi
    (fun t _ => (hf t).differentiableAt) (hfC.continuousOn.integrableOn_compact isCompact_Icc) hga hgb hgD
  have he : Romanoff.primeSum w Y α = ∑ p ∈ Ioc ⌊Y/2⌋₊ ⌊3*Y⌋₊,
        if p.Prime then g p*(Real.log p:ℂ)*circleExp (p*α) else 0 := by
    unfold Romanoff.primeSum Romanoff.polynomial Romanoff.primes
    rw [sum_filter]
    have hsub : Finset.Ioc ⌊Y/2⌋₊ ⌊3*Y⌋₊ ⊆ Finset.Ioc 0 ⌊3*Y⌋₊ := by
      intro p hp
      simp only [Finset.mem_Ioc] at hp ⊢
      omega
    rw [← sum_subset hsub]
    · apply sum_congr rfl
      intro p h
      rw [Romanoff.phase_eq_circleExp]
      push_cast
      rfl
    · intro p hp hnot
      have hsmall : p ≤ ⌊Y/2⌋₊ := by simp only [Finset.mem_Ioc] at hp hnot; omega
      have hsmallR : (p:ℝ) ≤ Y/2 := (by exact_mod_cast hsmall : (p:ℝ)≤⌊Y/2⌋₊).trans (Nat.floor_le (by positivity))
      have hzero := hEnd ((p:ℝ)/Y) (Or.inl ((div_le_iff₀ hY').2 (by linarith)))
      simp [hzero]
  rw [he]
  refine hp.trans_eq ?_
  ring

lemma kernel_sq_le_on_low {S S₀ U Q₀ Q₁ : ℂ} {h : ℕ} (hh : 0 < h)
    (hU : ‖U‖ ≤ 1-digitEta) (hQ₀ : ‖Q₀‖ ≤ 1) (hQ₁ : ‖Q₁‖ ≤ 1) :
    ‖(S-S₀)*U^h*Q₀*Q₁‖^2 ≤
      2*(‖S*U‖^2+‖S₀*U‖^2)*(1-digitEta)^(2*h-2) := by
  have hnorm : ‖(S-S₀)*U^h*Q₀*Q₁‖ ≤ (‖S*U‖+‖S₀*U‖)*(1-digitEta)^(h-1) := by
    have he : (S-S₀)*U^h*Q₀*Q₁ = (S*U-S₀*U)*U^(h-1)*Q₀*Q₁ := by
      nth_rw 1 [show h=h-1+1 by omega,pow_succ]
      ring
    rw [he,norm_mul,norm_mul,norm_mul,norm_pow]
    have hu := pow_le_pow_left₀ (norm_nonneg _) hU (h-1)
    have hη : 0 ≤ 1-digitEta := by norm_num [digitEta]
    have hsub := norm_sub_le (S*U) (S₀*U)
    calc
      _ ≤ ((‖S*U‖+‖S₀*U‖) * (1-digitEta)^(h-1) * 1 * 1) := by gcongr
      _ = _ := by ring
  have hp := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow,← pow_mul,show (h-1)*2=2*h-2 by omega] at hp
  refine hp.trans ?_
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num [digitEta]) _)
  nlinarith [sq_nonneg (‖S*U‖-‖S₀*U‖)]

/-- The complement of the high set costs exactly the first summand of the
paper's local variance bound. The only prime input is I2 via Lemma 6.2. -/
theorem offHigh_energy_of_I2 (hI : I2) : ∃ C : ℝ, ∀ (w : ℝ → ℝ) (Y : ℝ) (h : ℕ),
    (∀ t, 0≤w t ∧ w t≤1) → 3≤Y → 1≤h → (16*(h:ℝ))^2≤Y →
    ∀ (Q₀ Q₁ : ℝ→ℂ), (∀ α, ‖Q₀ α‖≤1) → (∀ α, ‖Q₁ α‖≤1) →
    let L := Romanoff.paperLength Y h
    (∫ α in {α : ℝ | α∈Set.Ioc 0 1 ∧ ¬(1-digitEta ≤ ‖lacunary α L‖)},
      ‖(Romanoff.primeSum w Y α - Romanoff.modelSum w Y α) * (lacunary α L)^h * Q₀ α * Q₁ α‖^2) ≤
      C*Y*(1-digitEta)^(2*h-2) := by
  obtain ⟨K,hK⟩ := Romanoff.lemma_6_2 hI
  refine ⟨2*(K+12),?_⟩
  intro w Y h hw hY hh hs Q₀ Q₁ hQ₀ hQ₁ L
  let s : Set ℝ := {α : ℝ | α∈Set.Ioc 0 1 ∧ ¬(1-digitEta ≤ ‖lacunary α L‖)}
  let A (α : ℝ) := ‖Romanoff.primeSum w Y α * Romanoff.powerAverage L α‖^2
  let B (α : ℝ) := ‖Romanoff.modelSum w Y α * Romanoff.powerAverage L α‖^2
  let factor := (1-digitEta)^(2*h-2)
  have hf : 0≤factor := by dsimp [factor]; exact pow_nonneg (by norm_num [digitEta]) _
  have hA : IntegrableOn A (Set.Ioc 0 1) := by
    have hc : Continuous A := ((Romanoff.polynomial_continuous _ _).mul (Romanoff.powerAverage_continuous _)).norm.pow 2
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc (a := (0:ℝ)) (b := 1))).mono_set Set.Ioc_subset_Icc_self
  have hB : IntegrableOn B (Set.Ioc 0 1) := by
    have hc : Continuous B := ((Romanoff.polynomial_continuous _ _).mul (Romanoff.powerAverage_continuous _)).norm.pow 2
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc (a := (0:ℝ)) (b := 1))).mono_set Set.Ioc_subset_Icc_self
  have hi : IntegrableOn (fun α => (2*(A α+B α))*factor) (Set.Ioc 0 1) :=
    (((hA.add hB).const_mul 2).mul_const factor)
  have hlac : Continuous (fun α : ℝ => lacunary α L) := by
    simp_rw [← romanoff_average_eq_lacunary]
    exact Romanoff.powerAverage_continuous _
  have hsm : MeasurableSet s := measurableSet_Ioc.inter (isClosed_le continuous_const hlac.norm).measurableSet.compl
  have hsI : s ⊆ Set.Ioc 0 1 := fun _ hα => hα.1
  change (∫ α in s, _) ≤ _
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) (hi.mono_set hsI) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) hsm] with α hα
    have hz := kernel_sq_le_on_low (S:=Romanoff.primeSum w Y α) (S₀:=Romanoff.modelSum w Y α)
      (U:=lacunary α L) (by omega : 0<h) (le_of_lt (lt_of_not_ge hα.2)) (hQ₀ α) (hQ₁ α)
    simpa [A,B,romanoff_average_eq_lacunary,factor] using hz
  · have hIoc : s ⊆ Set.Ioc 0 1 := fun _ h => h.1
    refine (setIntegral_mono_set hi (ae_of_all _ (fun α => mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))) hf)) (ae_of_all _ hIoc)).trans ?_
    rw [integral_mul_const,integral_const_mul,integral_add hA hB]
    obtain ⟨ha,hb,hc⟩ := hK w Y h hw hY hh hs
    have ha' : (∫ α in Set.Ioc (0:ℝ) 1,A α) ≤ K*Y := by
      simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)] using ha
    have hb' : (∫ α in Set.Ioc (0:ℝ) 1,B α) ≤ 12*Y := by
      simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)] using hb.trans hc
    calc
      _ ≤ (2*(K*Y+12*Y))*factor := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add ha' hb') (by norm_num)) hf
      _ = 2*(K+12)*Y*(1-digitEta)^(2*h-2) := by dsimp [factor]; ring

end E8

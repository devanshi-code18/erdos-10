module
public import E1.Martingale
@[expose] public section

open Finset MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal Classical
noncomputable section
namespace Erdos10.E1

private lemma cutoff_lintegral_centered_le_delta (k : ℕ) (hs : Summable (deltaFactorTerm k)) (z : ℕ) :
    (∫⁻ r,ENNReal.ofReal ((profiniteDensity k z r-1)^2) ∂residueMeasure) ≤ ENNReal.ofReal (delta k) := by
  let Q := oddPrimesLE z
  let hQ := oddPrimesLE_spec z
  let _ : Fact (∀ q∈Q,q.Prime) := ⟨fun q hq => (hQ q hq).1⟩
  let f := Erdos10.Variance.Dens Q k (Erdos10.Variance.ordTwo (Erdos10.Variance.PP Q))
  have hm : Measurable (fun r => ENNReal.ofReal ((f r-1)^2)) := Measurable.of_discrete
  change (∫⁻ r,ENNReal.ofReal ((f (finiteProjection Q hQ r)-1)^2) ∂residueMeasure) ≤ _
  rw [←lintegral_map hm (finiteProjection_measurable Q hQ),finiteProjection_measure Q hQ,
    lintegral_smul_measure,lintegral_fintype]
  simp only [Measure.count_singleton,mul_one,smul_eq_mul]
  exact finite_sample_ofReal_variance _ f _ ((finite_variance_centered k Q hQ).trans_le (finiteDelta_le_delta hs Q hQ))

/-- The probability that the true almost-sure limit vanishes is bounded
by the exact nonnegative E6 Fourier sum. -/
theorem densityLimit_zero_le_delta {k : ℕ} (hs : Summable (deltaFactorTerm k)) :
    residueMeasure.real {r | densityLimit k r=0}≤delta k := by
  let Z : Set Residues := {r | densityLimit k r=0}
  let f (z : ℕ) (r : Residues) := ENNReal.ofReal ((profiniteDensity k z r-1)^2)
  have hZ : MeasurableSet Z := densityLimit_measurable k (measurableSet_singleton (0:ℝ))
  have hF (z : ℕ) : Measurable (f z) := (((profiniteDensity_measurable k z).sub measurable_const).pow_const 2).ennreal_ofReal
  have hPoint : ∀ᵐ r ∂residueMeasure, Z.indicator (fun _ => (1:ℝ≥0∞)) r≤liminf (fun z => f z r) atTop := by
    filter_upwards [densityLimit_ae k] with r hr
    by_cases h : r∈Z
    · rw [Set.indicator_of_mem h]
      change densityLimit k r=0 at h
      rw [h] at hr
      have ht : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hr.sub ht).pow 2)
      have hL : Tendsto (fun z => f z r) atTop (𝓝 1) := by simpa [f,Function.comp_def] using hh
      rw [hL.liminf_eq]
    · rw [Set.indicator_of_notMem h]; exact bot_le
  have hB : (∫⁻ r, Z.indicator (fun _ => (1:ℝ≥0∞)) r ∂residueMeasure)≤ENNReal.ofReal (delta k) := by
    refine (lintegral_mono_ae hPoint).trans ((lintegral_liminf_le hF).trans ?_)
    apply liminf_le_of_le (hf := ⟨0,Eventually.of_forall fun _ => bot_le⟩)
    intro b hb
    exact (hb.exists.choose_spec).trans (cutoff_lintegral_centered_le_delta k hs hb.exists.choose)
  rw [lintegral_indicator hZ,lintegral_const,Measure.restrict_apply_univ,one_mul] at hB
  have h := ENNReal.toReal_mono (by simp : ENNReal.ofReal (delta k) ≠ ∞) hB
  have hδ : 0≤delta k := tsum_nonneg (deltaFactor_nonneg k)
  rw [ENNReal.toReal_ofReal hδ] at h
  exact h

/-- Theorem 8.19, including the infinite zero event. Only the two named
Rosser–Schoenfeld inequalities are imported as hypotheses. -/
theorem fixed_E (hR : RosserSchoenfeldReciprocalUpper) (hN : RosserSchoenfeldNthPrimeUpper)
    {k : ℕ} (hk : 10≤k) :
    piCov k≤residueMeasure.real {r | densityLimit k r=0} ∧
    residueMeasure.real {r | densityLimit k r=0}≤delta k ∧
    delta k≤57*Real.log k/(k:ℝ) := by
  obtain ⟨hs,hδ⟩ := delta_le_57 (explicit_order_envelope_of_log_bound (explicit_prime_log_of_rosser hR hN)) hk
  exact ⟨piCov_le_profinite_zero k (densityLimit k) (densityLimit_ae k),densityLimit_zero_le_delta hs,hδ⟩

end Erdos10.E1

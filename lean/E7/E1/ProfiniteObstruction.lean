module
public import E1.Profinite
@[expose] public section

open Finset MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal Classical
noncomputable section
namespace Erdos10.E1

/-- A head contains every odd prime whose return time divides `M_Y`. -/
def fullHead (Y : ℕ) : Finset ℕ := ((2:ℕ)^headPeriod Y-1).primeFactors.erase 2

lemma fullHead_good (Y : ℕ) (q : ℕ) (hq : q∈fullHead Y) : q.Prime ∧ 2<q := by
  obtain ⟨h₂,hp⟩ := Finset.mem_erase.mp hq
  have h := Nat.prime_of_mem_primeFactors hp
  exact ⟨h,lt_of_le_of_ne h.two_le h₂.symm⟩

/-- Finite-cutoff error in the per-head normalized density, on non-covered
classes only. This is a measurable nonnegative random variable. -/
def headRatioError (k Y z : ℕ) (r : Residues) : ℝ≥0∞ := by
  let Q := fullHead Y
  let _ : Fact (∀ p∈Q,p.Prime) := ⟨fun q hq => (fullHead_good Y q hq).1⟩
  exact if finiteDensityOn k Q (fullHead_good Y) r=0 then 0 else
    ENNReal.ofReal ((profiniteDensity k z r/finiteDensityOn k Q (fullHead_good Y) r-1)^2)

lemma finiteDensityOn_measurable (k : ℕ) (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q)
    [Fact (∀ q∈Q,q.Prime)] : Measurable (finiteDensityOn k Q hQ) :=
  (Measurable.of_discrete (f := Erdos10.Variance.Dens Q k (Erdos10.Variance.ordTwo (Erdos10.Variance.PP Q)))).comp
    (finiteProjection_measurable Q hQ)

lemma profiniteDensity_measurable (k z : ℕ) : Measurable (profiniteDensity k z) := by
  let _ : Fact (∀ p∈oddPrimesLE z,p.Prime) := ⟨fun q hq => (oddPrimesLE_spec z q hq).1⟩
  exact finiteDensityOn_measurable k (oddPrimesLE z) (oddPrimesLE_spec z)

lemma headRatioError_measurable (k Y z : ℕ) : Measurable (headRatioError k Y z) := by
  unfold headRatioError
  let Q := fullHead Y
  let _ : Fact (∀ p∈Q,p.Prime) := ⟨fun q hq => (fullHead_good Y q hq).1⟩
  have hm := finiteDensityOn_measurable k Q (fullHead_good Y)
  exact Measurable.ite (hm (measurableSet_singleton (0:ℝ))) measurable_const
    ((((profiniteDensity_measurable k z).div hm).sub measurable_const).pow_const 2).ennreal_ofReal

/-- Exact top-level finite-to-infinite argument in Theorem 8.15. For a
fixed head, the input is only the finite-cutoff second-moment bound on the
normalized positive-head classes. This statement neither assumes the zero
probability conclusion nor assumes a conditional variance of the limit. -/
def FiniteHeadMomentBound (k : ℕ) : Prop := ∀ Y : ℕ, 8≤Y →
    ∀ᶠ z in atTop, (∫⁻ r,headRatioError k Y z r ∂residueMeasure) ≤ ENNReal.ofReal (romanoff Y)

lemma cover_head_upper (k Y : ℕ) :
    let Q := fullHead Y
    let _ : Fact (∀ q∈Q,q.Prime) := ⟨fun q hq => (fullHead_good Y q hq).1⟩
    residueMeasure.real (coveringCylinder k Q (fullHead_good Y)) ≤ piCov k := by
  dsimp only
  let _ : Fact (∀ q∈fullHead Y,q.Prime) := ⟨fun q hq => (fullHead_good Y q hq).1⟩
  rw [covering_cylinder_measure]
  unfold piCov
  apply le_csSup
  · use 1
    rintro a ⟨Q,hQ,rfl⟩
    let _ : Fact (∀ q∈Q,q.Prime) := ⟨fun q hq => (hQ q hq).1⟩
    have h := measureReal_mono (μ:=residueMeasure) (Set.subset_univ (coveringCylinder k Q hQ))
    rwa [covering_cylinder_measure,measureReal_def,measure_univ,ENNReal.toReal_one] at h
  · exact ⟨fullHead Y,fullHead_good Y,rfl⟩

/-- The reverse atom inequality follows from a uniform finite-head moment
bound by Fatou; no additional convergence of moments or conditional limit
probabilities is required. -/
theorem profinite_zero_le_piCov_of_moments (hm : MertensReciprocal) (hl : MertensLogPrime) (k : ℕ)
    (D : Residues→ℝ) (hDm : Measurable D)
    (hLim : ∀ᵐ r ∂residueMeasure, Tendsto (fun z => profiniteDensity k z r) atTop (𝓝 (D r)))
    (hFM : FiniteHeadMomentBound k) : residueMeasure.real {r | D r=0} ≤ piCov k := by
  have hBound (Y : ℕ) (hY : 8≤Y) : residueMeasure.real {r | D r=0} ≤ piCov k+romanoff Y := by
    let Q := fullHead Y
    let _ : Fact (∀ q∈Q,q.Prime) := ⟨fun q hq => (fullHead_good Y q hq).1⟩
    let C := coveringCylinder k Q (fullHead_good Y)
    let S := {r | D r=0}\C
    have hC : MeasurableSet C := (finiteDensityOn_measurable k Q (fullHead_good Y)) (measurableSet_singleton (0:ℝ))
    have hS : MeasurableSet S := (hDm (measurableSet_singleton (0:ℝ))).diff hC
    have hR : 0≤romanoff Y := tsum_nonneg (romanoffTerm_nonneg Y)
    have hIntegral : (∫⁻ r, S.indicator (fun _ => (1:ℝ≥0∞)) r ∂residueMeasure) ≤ ENNReal.ofReal (romanoff Y) := by
      have hPoint : ∀ᵐ r ∂residueMeasure,
          S.indicator (fun _ => (1:ℝ≥0∞)) r ≤ liminf (fun z => headRatioError k Y z r) atTop := by
        filter_upwards [hLim] with r hr
        by_cases h : r∈S
        · rw [Set.indicator_of_mem h]
          obtain ⟨hD,hH⟩ := h
          change D r=0 at hD
          change ¬finiteDensityOn k Q (fullHead_good Y) r=0 at hH
          have hE : Tendsto (fun z => headRatioError k Y z r) atTop (𝓝 1) := by
            dsimp only [headRatioError]
            change ¬finiteDensityOn k (fullHead Y) (fullHead_good Y) r=0 at hH
            simp only [ite_eq_right hH]
            rw [hD] at hr
            have ht : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
            have hh := ((hr.div_const (finiteDensityOn k Q (fullHead_good Y) r)).sub ht).pow 2
            have hcont := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
            simpa only [Q,Function.comp_def,zero_div,zero_sub,neg_sq,one_pow,ENNReal.ofReal_one] using hcont
          rw [hE.liminf_eq]
        · rw [Set.indicator_of_notMem h]; exact bot_le
      refine (lintegral_mono_ae hPoint).trans ((lintegral_liminf_le (headRatioError_measurable k Y)).trans ?_)
      apply liminf_le_of_le (hf := ⟨0,Eventually.of_forall fun _ => bot_le⟩)
      intro b hb
      exact ((hb.and (hFM Y hY)).mono (fun _ h => h.1.trans h.2)).exists.choose_spec
    have hM : residueMeasure.real S ≤ romanoff Y := by
      rw [lintegral_indicator hS,lintegral_const,Measure.restrict_apply_univ,one_mul] at hIntegral
      have h := ENNReal.toReal_mono (by simp : ENNReal.ofReal (romanoff Y) ≠ ∞) hIntegral
      rwa [ENNReal.toReal_ofReal hR] at h
    have hC' : residueMeasure.real C ≤ piCov k := cover_head_upper k Y
    have hCover : {r | D r=0}⊆S∪C := by
      intro r hr
      by_cases h : r∈C
      · exact Or.inr h
      · exact Or.inl ⟨hr,h⟩
    have hSum : residueMeasure.real (S∪C) ≤ residueMeasure.real S+residueMeasure.real C := measureReal_union_le _ _
    exact (measureReal_mono hCover).trans (hSum.trans (by linarith only [hM,hC']))
  have hT : Tendsto (fun Y => piCov k + romanoff Y) atTop (𝓝 (piCov k)) := by
    simpa using (tendsto_const_nhds.add (fixed_SY hm hl).2 : Tendsto (fun Y => piCov k + romanoff Y) atTop (𝓝 (piCov k+0)))
  exact ge_of_tendsto hT ((eventually_ge_atTop 8).mono (fun Y hy => hBound Y hy))

/-- Conditional top-level identity using the actual product law and E6
finite-cutoff densities. The two local inputs are stated without axioms. -/
theorem fixed_romanoff_of_finite_moments (hm : MertensReciprocal) (hl : MertensLogPrime) (k : ℕ)
    (D : Residues→ℝ) (hDm : Measurable D)
    (hLim : ∀ᵐ r ∂residueMeasure, Tendsto (fun z => profiniteDensity k z r) atTop (𝓝 (D r)))
    (hFM : FiniteHeadMomentBound k) : residueMeasure.real {r | D r=0}=piCov k :=
  le_antisymm (profinite_zero_le_piCov_of_moments hm hl k D hDm hLim hFM) (piCov_le_profinite_zero k D hLim)

end Erdos10.E1

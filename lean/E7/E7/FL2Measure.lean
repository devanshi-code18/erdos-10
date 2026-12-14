import E1.FixedLocalInterface

/-!
# E7 / 8.3 conjunct 2, piece P7: the measure-theoretic limit

From E1's almost-sure convergence `profiniteDensity k z → densityLimit k`:
* `measure_small_density`: for `η > 0`, `δ > 0`, eventually in `z`,
  `μ{D_z < 3η} ≤ μ{D_∞ ≤ 4η} + δ`;
* `measure_zero_limit`: for `δ > 0` there is `η > 0` with `μ{D_∞ ≤ 4η} ≤ μ{D_∞ = 0} + δ`.
-/

open MeasureTheory Filter Topology Set

namespace E7.FL2

open Erdos10.E1

lemma densityLimit_nonneg_ae (k : ℕ) : ∀ᵐ r ∂residueMeasure, 0 ≤ densityLimit k r := by
  filter_upwards [densityLimit_ae k] with r hr
  exact ge_of_tendsto' hr (fun z => profiniteDensity_nonneg k z r)

theorem measure_small_density (k : ℕ) (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ z : ℕ in atTop, residueMeasure.real {r | profiniteDensity k z r < 3 * η} ≤
      residueMeasure.real {r | densityLimit k r ≤ 4 * η} + δ := by
  have hm : TendstoInMeasure residueMeasure (profiniteDensity k) atTop (densityLimit k) :=
    tendstoInMeasure_of_tendsto_ae (fun z => (profiniteDensity_measurable k z).aestronglyMeasurable)
      (densityLimit_ae k)
  have h1 := hm (ENNReal.ofReal η) (by simpa using hη)
  have h2 : Tendsto (fun z => residueMeasure.real {r | ENNReal.ofReal η ≤ edist (profiniteDensity k z r) (densityLimit k r)})
      atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    exact this
  filter_upwards [h2.eventually (ge_mem_nhds hδ)] with z hz
  have hsub : {r | profiniteDensity k z r < 3 * η} ⊆ {r | densityLimit k r ≤ 4 * η} ∪
      {r | ENNReal.ofReal η ≤ edist (profiniteDensity k z r) (densityLimit k r)} := by
    intro r hr
    simp only [mem_setOf_eq, mem_union] at hr ⊢
    by_cases h : densityLimit k r ≤ 4 * η
    · left; exact h
    · right
      push_neg at h
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      linarith
  calc residueMeasure.real {r | profiniteDensity k z r < 3 * η}
      ≤ residueMeasure.real ({r | densityLimit k r ≤ 4 * η} ∪
          {r | ENNReal.ofReal η ≤ edist (profiniteDensity k z r) (densityLimit k r)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := (measureReal_union_le _ _).trans (by linarith)

theorem measure_zero_limit (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ residueMeasure.real {r | densityLimit k r ≤ 4 * η} ≤
      residueMeasure.real {r | densityLimit k r = 0} + δ := by
  set A : ℕ → Set Residues := fun n => {r | densityLimit k r ≤ 1 / ((n : ℝ) + 1)}
  have hmeas : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_le (densityLimit_measurable k) measurable_const
  have hanti : Antitone A := by
    intro m n hmn r hr
    simp only [A, mem_setOf_eq] at hr ⊢
    refine hr.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hmn 1
  have hinter : (⋂ n, A n) = {r | densityLimit k r ≤ 0} := by
    ext r
    simp only [A, mem_iInter, mem_setOf_eq]
    constructor
    · intro h
      by_contra hpos
      push_neg at hpos
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      have := h n
      linarith
    · intro h n; exact h.trans (by positivity)
  have ht := tendsto_measure_iInter_atTop (μ := residueMeasure) (fun n => (hmeas n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter] at ht
  have ht' : Tendsto (fun n => residueMeasure.real (A n)) atTop (𝓝 (residueMeasure.real {r | densityLimit k r ≤ 0})) := by
    have := (ENNReal.tendsto_toReal (measure_ne_top residueMeasure _)).comp ht
    exact this
  -- `{≤ 0}` and `{= 0}` differ by a null set
  have heq : residueMeasure.real {r | densityLimit k r ≤ 0} = residueMeasure.real {r | densityLimit k r = 0} := by
    apply measureReal_congr
    filter_upwards [densityLimit_nonneg_ae k] with r hr
    constructor
    · intro h; linarith
    · intro h; rw [h]
  rw [heq] at ht'
  obtain ⟨n, hn⟩ := eventually_atTop.mp (ht'.eventually (ge_mem_nhds (show residueMeasure.real {r | densityLimit k r = 0} <
    residueMeasure.real {r | densityLimit k r = 0} + δ by linarith)))
  refine ⟨1 / (4 * ((n : ℝ) + 1)), by positivity, ?_⟩
  have : 4 * (1 / (4 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) := by field_simp
  rw [this]
  exact hn n le_rfl

/-- the profinite measure of `{D_z < c}` is the proportion of residues modulo `P_z` -/
theorem measure_cylinder (k z : ℕ) (c : ℝ) [Fact (∀ q ∈ oddPrimesLE z, q.Prime)] :
    residueMeasure.real {r | profiniteDensity k z r < c} =
      ((Finset.univ.filter (fun x => Erdos10.Variance.Dens (oddPrimesLE z) k
          (Erdos10.Variance.ordTwo (Erdos10.Variance.PP (oddPrimesLE z))) x < c)).card : ℝ) /
        (Erdos10.Variance.PP (oddPrimesLE z) : ℝ) := by
  set Q := oddPrimesLE z
  set P := Erdos10.Variance.PP Q
  let Z : Finset (ZMod P) := Finset.univ.filter
    (fun a => Erdos10.Variance.Dens Q k (Erdos10.Variance.ordTwo P) a < c)
  have he : {r | profiniteDensity k z r < c} = finiteProjection Q (oddPrimesLE_spec z) ⁻¹' (Z : Set (ZMod P)) := by
    ext r
    simp [profiniteDensity, Z, P, Q]
  have hm : MeasurableSet (Z : Set (ZMod P)) := Z.finite_toSet.measurableSet
  rw [measureReal_def, he, ← Measure.map_apply (finiteProjection_measurable Q (oddPrimesLE_spec z)) hm,
    finiteProjection_measure Q (oddPrimesLE_spec z), Measure.smul_apply, smul_eq_mul, Measure.count_apply_finset,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, mul_comm,
    ← div_eq_mul_inv]

end E7.FL2

module
public import E1.Mertens
@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal
noncomputable section
namespace Erdos10.E1

/-- Cantelli's zero-atom inequality in a probability space, stated with the
first two real moments rather than any distribution-specific premises. -/
theorem zero_atom_le_variance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f) (hI : Integrable f μ) (hI2 : Integrable (fun x => f x^2) μ)
    (hmean : ∫ x, f x ∂μ = 1) (V : ℝ) (hV : 0≤V) (hvar : ∫ x, f x^2 ∂μ ≤ 1+V) :
    μ.real {x | f x=0} ≤ V/(1+V) := by
  let S := {x | f x = 0}
  have hS : MeasurableSet S := hf (measurableSet_singleton (0:ℝ))
  let u := 1+V
  have hu : 0<u := by dsimp [u]; linarith
  have hpoly (x : Ω) : (f x-u)^2 = f x^2 + ((-2*u)*f x + u^2) := by ring
  have hInt : Integrable (fun x => (f x-u)^2) μ := by
    simp_rw [hpoly]
    exact hI2.add ((hI.const_mul _).add (integrable_const _))
  have hInd : Integrable (S.indicator (fun _ => u^2)) μ := (integrable_const _).indicator hS
  have hcmp (x : Ω) : S.indicator (fun _ => u^2) x ≤ (f x-u)^2 := by
    by_cases hx : f x=0
    · simp [S,hx]
    · simp [S,hx]
      positivity
  have h := integral_mono hInd hInt hcmp
  rw [integral_indicator hS,setIntegral_const] at h
  simp only [smul_eq_mul] at h
  have hEq : (∫ x, (f x-u)^2 ∂μ) = (∫ x, f x^2 ∂μ) + ((-2*u)*1 + u^2) := by
    simp_rw [hpoly]
    have hg : Integrable (fun x => (-2*u)*f x + u^2) μ := (hI.const_mul _).add (integrable_const _)
    rw [integral_add hI2 hg, integral_add (f := fun x => (-2*u)*f x) (g := fun _ : Ω => u^2)
      (hI.const_mul _) (integrable_const _),integral_const_mul,hmean,integral_const]
    simp
  rw [hEq] at h
  have hB : μ.real S * u^2 ≤ u*V := by
    dsimp [u] at *
    nlinarith only [h,hvar]
  apply (le_div_iff₀ hu).mpr
  exact (le_of_mul_le_mul_right (by linarith only [hB] : (μ.real S*u)*u ≤ V*u) hu)

/-- The limiting assembly in Theorem 2. Here `pCov` is the increasing limit
of finite covering probabilities and `pZero` is the zero-atom probability.
`hhead` is the per-head Cantelli bound, not a hypothesis asserting equality. -/
theorem obstruction_identity_of_head_tail
    (pCov pZero : ℝ) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0))
    (hLower : pCov≤pZero) (hhead : ∀ Y : ℕ, 8≤Y → pZero≤pCov+s Y) : pZero=pCov := by
  apply le_antisymm _ hLower
  have h := (tendsto_const_nhds (x := pCov)).add hs
  have he : ∀ᶠ Y : ℕ in atTop, pZero≤pCov+s Y := (eventually_ge_atTop 8).mono (fun Y h => hhead Y h)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using h) he

/-- OC_DENSITY packing argument: the verified numerical bound on `S(Y)`
implies its ordinary real limit, whenever the two order estimates are proved. -/
theorem romanoff_tendsto_zero (hSmall : SmallOrderEstimate) (hGlobal : GlobalOrderEnvelope) :
    Tendsto romanoff atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := romanoff_bound_from_order_estimates hSmall hGlobal
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hR := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 7 one_ne_zero).comp hNat
  have hHi : Tendsto (fun Y : ℕ => C*(Real.log Y)^7/(Y:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def,mul_div_assoc] using hR.const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hHi
  · exact Eventually.of_forall (fun Y => tsum_nonneg (romanoffTerm_nonneg Y))
  · exact (eventually_ge_atTop 8).mono (fun Y hY => (h Y hY).2)

/-- Finite Chebyshev in exactly the unnormalized form used to count integers
whose tail survival is below half its expected share. -/
theorem deficient_card_le_four_second_moment {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((s.filter (fun a => f a<1/2)).card:ℝ) ≤ 4*∑ a∈s,(f a-1)^2 := by
  classical
  let B := s.filter (fun a => f a<1/2)
  have hh (a : α) (ha : a∈B) : (1:ℝ) ≤ 4*(f a-1)^2 := by
    have h := (Finset.mem_filter.mp ha).2
    nlinarith only [h,sq_nonneg (f a-1/2)]
  calc
    _ = ∑ _a∈B,(1:ℝ) := by simp [B]
    _ ≤ ∑ a∈B,4*(f a-1)^2 := Finset.sum_le_sum hh
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)

/-- Product-factor counting assembly for part 1 of `thm:fixed-actualcov`.
The covered-head count and empirical moment bound are explicit premises. -/
theorem actual_exception_bound_of_moments {α : Type*} (s : Finset α) (covered : Finset α)
    (head tail : α → ℝ) (c X pCov ε : ℝ) (hc : 0<c)
    (hHead : ∀ a∈s, a∉covered → 2*c≤head a)
    (hCovered : (covered.card:ℝ)≤pCov*X)
    (hTail : 4*∑ a∈s,(tail a-1)^2 ≤ ε*X) :
    ((s.filter (fun a => head a*tail a<c)).card:ℝ)≤(pCov+ε)*X := by
  classical
  let B := s.filter (fun a => tail a<1/2)
  have h : s.filter (fun a => head a*tail a<c) ⊆ covered ∪ B := by
    intro a ha
    obtain ⟨hs,hf⟩ := Finset.mem_filter.mp ha
    by_cases hmem : a∈covered
    · exact Finset.mem_union_left _ hmem
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hs,?_⟩
      by_contra! hn
      have hg := hHead a hs hmem
      have h₁ := mul_le_mul_of_nonneg_right hg (show 0≤tail a by linarith)
      have h₂ := mul_le_mul_of_nonneg_left hn (show 0≤2*c by positivity)
      linarith only [h₁,h₂,hf]
  have hB := (deficient_card_le_four_second_moment s tail).trans hTail
  have hc' : ((s.filter (fun a => head a*tail a<c)).card:ℝ) ≤ (covered.card:ℝ)+(B.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  linarith only [hc',hCovered,hB]

end Erdos10.E1

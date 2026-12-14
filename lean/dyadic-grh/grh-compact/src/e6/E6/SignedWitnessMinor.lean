import E6.SignedExceptionScales
import E6.SignedWitnessRegion

/-! # Instantiate the joint minor region on the full and shortened scales -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Uncond
open scoped Topology Classical
noncomputable section

def uncondMajor (X : ℝ) : Set ℝ := unitInterval ∩ Maj X

lemma uncondMajor_measurable (X : ℝ) : MeasurableSet (uncondMajor X) := measurableSet_Icc.inter (measurableSet_Maj X)

lemma spectrum_PP (ε₀ X α : ℝ) : primeSpectrum (PP ε₀ X) α=SS ε₀ X α := rfl

lemma dyadic_full (X α : ℝ) : dyadic (LL X) α=GG X α/(LL X:ℂ) := by
  rw [dyadic_fin]
  rfl

lemma pureDensity_full (j : ℕ) (ε₀ X α : ℝ) :
    pureDensity (PP ε₀ X) (LL X) j α = fk j ε₀ X α/(LL X:ℝ)^(2*j) := by
  unfold pureDensity fk
  rw [spectrum_PP,dyadic_full,norm_div,Complex.norm_natCast,div_pow,mul_div_assoc]

lemma major_pure_of_uncond (j : ℕ) (ε₀ : ℝ) (h : MajorArcInput j ε₀) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop, ∫ α in uncondMajor X,pureDensity (PP ε₀ X) (LL X) j α ≤
      (2*(1+Erdos10.Variance.DeltaK j)+ε)*X := by
  intro ε he
  filter_upwards [h ε he,full_length_pos] with X h hN
  have hn : 0<(LL X:ℝ)^(2*j) := pow_pos (by exact_mod_cast hN) _
  simp_rw [pureDensity_full,div_eq_mul_inv]
  rw [integral_mul_const,← div_eq_mul_inv]
  exact (div_le_iff₀ hn).2 h

lemma radial_of_largeValues_uncond (h : LargeValuesInput) : PRRadialInput (789401/1000000) (3/5) := by
  obtain ⟨C,h⟩ := h
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [h,full_length_pos,eventually_ge_atTop (1:ℝ)] with X h hN hX
  have hx : 0<X := by linarith
  have hn : 0<(LL X:ℝ) := by exact_mod_cast hN
  have he : radialBad (789401/1000000) X=unitInterval∩Ebig X := by
    ext α
    simp only [radialBad,Set.mem_setOf_eq,Set.mem_inter_iff,Ebig,dyadic_full,norm_div,Complex.norm_natCast]
    rw [lt_div_iff₀ hn]
    norm_num [rhoU]
  rw [he]
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hx.le _)) (by positivity))

/-- Squared prime-spectrum envelope with its logarithmic factor kept explicit. -/
def SharpSpectrum (A : ℝ→Finset ℕ) (M : ℝ→Set ℝ) (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ α∈unitInterval\M X,
    ‖primeSpectrum (A X) α‖^2≤C*X^(1+δ:ℝ)*(Real.log X)^8

lemma sharp_of_uncond (ε₀ : ℝ) (h : MinorArcInput ε₀) :
    SharpSpectrum (PP ε₀) uncondMajor (3/5) := by
  obtain ⟨C,h⟩ := h
  refine ⟨C^2,sq_nonneg _,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with X h hX α hα
  have hx : 0<X := by linarith
  have hs : α∈unitInterval\Maj X := ⟨hα.1,fun hm=>hα.2 ⟨hα.1,hm⟩⟩
  have hp := pow_le_pow_left₀ (norm_nonneg _) (h α hs) 2
  have he : (X^(4/5:ℝ))^2=X^(1+3/5:ℝ) := by rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]; norm_num
  simpa only [spectrum_PP,mul_pow,he,← pow_mul] using hp

lemma sharp_of_grh_prime (w : Layout) (h : PrimeAdditiveEstimate w) :
    SharpSpectrum (inputPrimes w) major (1/2) := by
  obtain ⟨C,hC,h⟩ := sharpMinorSup_of_primeAdditive w h
  refine ⟨C^2,sq_nonneg _,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with X h hX α hα
  have hx : 0<X := by linarith
  have hp := pow_le_pow_left₀ (norm_nonneg _) (h α hα) 2
  have he : (X^(3/4:ℝ))^2=X^(1+1/2:ℝ) := by rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]; norm_num
  simpa only [S,mul_pow,he,← pow_mul] using hp

lemma exceptional_of_two_bounds (K : ℕ) (a : ℕ→ℝ) (A : ℝ→Finset ℕ) (L : ℝ→ℕ)
    (M : ℝ→Set ℝ) {lam R R₀ m δ ρ : ℝ}
    (hmj : ∀ X, MeasurableSet (M X) ∧ M X⊆unitInterval)
    (hRt : ∀ᶠ X : ℝ in atTop, ∀ α : ℝ, ‖dyadic (L X) α-dyadic (LL X) α‖≤R-R₀)
    (hL : Tendsto (fun X : ℝ => (L X:ℝ)/Real.logb 2 X) atTop (nhds 1)) (hpos : ∀ᶠ X : ℝ in atTop, 0<L X)
    (hLam : 0<lam) (hLam' : lam<1) (hδ : 0≤δ) (hρ : δ<ρ) (hRate : ρ*Real.log 2<deviationRate lam)
    (hSup : SharpSpectrum A M δ) (hLi : LiLiuProp52) (hPR : PRRadialInput R₀ δ)
    (hreg : RegionCap lam R m (polyEval K a)) :
    ∃ B : ℝ→ℝ, PolyExceptionalInput K a A L M (combinedBad L lam R₀) m B := by
  obtain ⟨C,hC,hSup⟩ := hSup
  refine ⟨fun X=>C*X^(1+δ:ℝ)*(Real.log X)^8,?_⟩
  constructor
  · exact Eventually.of_forall (fun X=>⟨(hmj X).1,(hmj X).2,
      (exceptional_measurable lam (L X)).union (radialBad_measurable R₀ X),
      Set.union_subset (fun _ h=>h.1) (fun _ h=>h.1)⟩)
  · filter_upwards [hSup,eventually_ge_atTop (0:ℝ)] with X hSup hX
    exact ⟨by positivity,hSup⟩
  · filter_upwards [hRt] with X hRt α hα
    have hI : α∈unitInterval := hα.1.1
    have h₁ : region lam (dyadic (L X) α) := by
      by_contra h
      exact hα.2 (Or.inl ⟨hI,h⟩)
    have h₂ : ‖dyadic (LL X) α‖≤R₀ := by
      by_contra h
      exact hα.2 (Or.inr ⟨hI,lt_of_not_ge h⟩)
    have h₃ : ‖dyadic (L X) α‖≤R := by
      have hb := norm_add_le (dyadic (L X) α-dyadic (LL X) α) (dyadic (LL X) α)
      rw [sub_add_cancel] at hb
      linarith only [hb,hRt α,h₂]
    exact hreg _ h₁ h₃
  · exact combinedBad_thin L hL hpos hLam hLam' hδ hρ hRate hC hLi hPR

lemma uncond_exceptional_witness (ε₀ : ℝ) (hSup : MinorArcInput ε₀) (hLi : LiLiuProp52) (hPR : LargeValuesInput) :
    ∃ B : ℝ→ℝ, PolyExceptionalInput 10 (coeffsOf uncondWitness) (PP ε₀) LL uncondMajor
      (combinedBad LL (8413/10000) (789401/1000000)) (24758401270/10^13) B := by
  apply exceptional_of_two_bounds 10 (coeffsOf uncondWitness) (PP ε₀) LL uncondMajor (R := 789401/1000000)
    (fun X=>⟨uncondMajor_measurable X,Set.inter_subset_left⟩)
    (Eventually.of_forall (fun _ _=>by simp)) LL_logb_ratio full_length_pos
    (by norm_num) (by norm_num) (by norm_num) (show (3/5:ℝ)<6001/10000 by norm_num)
    deviationRate_uncond_witness (sharp_of_uncond ε₀ hSup) hLi (radial_of_largeValues_uncond hPR)
  simpa only [funext (polyEval_eq_ratPoly uncondWitness_length)] using uncondWitness_region

lemma grh_exceptional_witness (w : Layout) (a : ℕ→ℝ) (m : ℝ) (h : PrimeAdditiveEstimate w)
    (hLi : LiLiuProp52) (hPR : PRRadialInput (716344/1000000) (1/2))
    (hreg : RegionCap (78/100) (716345/1000000) m (polyEval 10 a)) :
    ∃ B : ℝ→ℝ, PolyExceptionalInput 10 a (inputPrimes w) bitLength major
      (combinedBad bitLength (78/100) (716344/1000000)) m B :=
  exceptional_of_two_bounds 10 a (inputPrimes w) bitLength major
    (fun X=>⟨arcRange_measurable _ _,arcRange_subset _ _⟩)
    (shortened_radius_slack _ (by norm_num : (0:ℝ)<716345/1000000-716344/1000000))
    bitLength_ratio eventually_bitLength_pos (by norm_num) (by norm_num) (by norm_num)
    (show (1/2:ℝ)<10001/20000 by norm_num) deviationRate_grh_witness (sharp_of_grh_prime w h) hLi hPR hreg

end
end Erdos10.Explicit.Signed

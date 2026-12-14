import E6.SignedCompactInputs
import E6.SignedWitnessSeed
import E6.SignedMajorError

/-! # Concrete pure-major estimates and compact saturation for signed polynomials -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Uncond Erdos10.Variance
open scoped Topology Classical
noncomputable section

lemma pureMajor_of_model (w : Layout) (hE : MajorErrorBound w) (hTail : UniformRamanujanTail cutoff)
    (j : ℕ) (hj : 2≤j) :
    ∀ ε>0, ∀ᶠ X in atTop, ∫ α in major X,pureDensity (inputPrimes w X) (bitLength X) j α ≤
      (2*(1+DeltaK j)+ε)*X := by
  intro ε he
  let η := ε/2
  have hη : 0<η := by dsimp [η]; positivity
  have hP := principal_mass_of_error w hE η hη
  have hR := remote_major_of_model w j arcMomentDecomposition_checked hE (modelRemote_of_uniformTail w j hj hTail) η hη
  filter_upwards [hP,hR] with X hP hR
  let f := pureDensity (inputPrimes w X) (bitLength X) j
  have hi : IntegrableOn f unitInterval := (cont_pureDensity (inputPrimes w X) (bitLength X) j).integrableOn_Icc
  have hMaj : major X⊆unitInterval := arcRange_subset _ _
  have hP' : (∫ α in principal X,f α)≤(2+η)*X := by
    refine le_trans ?_ hP
    apply setIntegral_mono_on (hi.mono_set (principal_subset X |>.trans hMaj))
      (((cont_S w X).norm.pow 2).integrableOn_Icc.mono_set (principal_subset X |>.trans hMaj))
      (arcRange_measurable _ _)
    intro α _
    exact mul_le_of_le_one_right (sq_nonneg ‖S w X α‖)
      (pow_le_one₀ (norm_nonneg _) (norm_dyadic_le _ _))
  have hsum := integral_inter_add_sdiff (arcRange_measurable X (Icc 1 ⌊cutoff X⌋₊ ∩ Icc 1 2)) (hi.mono_set hMaj)
  change (∫ α in major X∩principal X,f α)+(∫ α in remote X,f α)=(∫ α in major X,f α) at hsum
  rw [Set.inter_eq_right.mpr (principal_subset X)] at hsum
  change (∫ α in remote X,f α)≤_ at hR
  change (∫ α in major X,f α)≤_
  dsimp [η] at hP' hR
  linarith only [hsum,hP',hR]

lemma arcCoeff_ne_zero_squarefree {q : ℕ} (h : arcCoeff q≠0) : Squarefree q := by
  by_contra hs
  unfold arcCoeff at h
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs] at h
  simp at h

/-- A single compact saturation theorem shared by the full and shortened lengths.
The only major-arc upper bounds used are for supported pure degrees. -/
theorem poly_major_from_compact (K : ℕ) (a : ℕ→ℝ) (A : ℝ→Finset ℕ) (L : ℝ→ℕ) (M : ℝ→Set ℝ)
    (w : Layout) (lim : (ℕ×ℕ)→ℂ) {D d : ℝ} (hd : D≤d)
    (hLt : Tendsto L atTop atTop) (hLf : ∀ᶠ X : ℝ in atTop, L X≤LL X)
    (hC : ∀ Q u, u∈centersAt Q → arcCoeff u.1≠0 →
      ‖lim u‖≤1 ∧ Tendsto (fun X : ℝ=>dyadic (L X) (center u)) atTop (nhds (lim u)))
    (hS : CompactPrimeInput A w)
    (hM : ∀ X, MeasurableSet (M X) ∧ M X⊆unitInterval)
    (hU : ∀ r : ℕ, ∀ᶠ X : ℝ in atTop, compactCore r ((r:ℝ)+1) X⊆M X)
    (hPure : ∀ j∈polySupport K a, ∀ ε>0, ∀ᶠ X in atTop,
      ∫ α in M X,pureDensity (A X) (L X) j α ≤ (2*(1+DeltaK j)+ε)*X)
    (hPureLim : ∀ j∈polySupport K a, Tendsto (compactTotal lim (fun z => ‖z‖^(2*j))) atTop (nhds (2*(1+DeltaK j))))
    (hSignedLim : Tendsto (compactTotal lim (fun z => ‖polyEval K a z‖^2)) atTop (nhds (2*(1+D)))) :
    PolyMajorInput K a A L M d := by
  apply polyMajor_of_exhaustion K a A L M (fun r=>compactCore r ((r:ℝ)+1)) (fun j=>2*(1+DeltaK j)) d
  constructor
  · exact Eventually.of_forall hM
  · intro r
    filter_upwards [hU r] with X hX
    exact ⟨compactCore_measurable _ _ _,hX⟩
  · exact hPure
  · intro j hj
    let g (z : ℂ) := ‖z‖^(2*j)
    have hF : CompactPhaseInput L lim g := by
      apply compactPhase_of_lipschitz L lim g (D := ((2*j:ℕ):ℝ)) (by positivity) _ hLt hLf hC
      intro u v hu hv
      exact (real_pow_diff ‖u‖ ‖v‖ (norm_nonneg _) (norm_nonneg _) hu hv (2*j)).trans
        (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity))
    exact compact_limit_lower A L w lim g (continuous_norm.pow _) (fun _ => by dsimp [g]; positivity)
      (by norm_num : (0:ℝ)≤1) (fun z hz=>by
        dsimp [g]; rw [abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (norm_nonneg _) hz)
      hS hF (hPureLim j hj)
  · intro r
    let g (z : ℂ) := ‖polyEval K a z‖^2
    have hc := compactTotal_le_limit lim g (fun _=>by dsimp [g]; positivity) hSignedLim r
    have hc' : compactTotal lim g r≤2*(1+d) := hc.trans (by linarith only [hd])
    have hP : CompactPhaseInput L lim g := compactPhase_of_lipschitz L lim g
      (show 0≤2*coeffNorm K a*coeffDerivNorm K a from
        mul_nonneg (mul_nonneg (by norm_num) (coeffNorm_nonneg _ _)) (coeffDerivNorm_nonneg _ _))
      (fun _ _ hu hv=>polyEval_sq_freeze K a hu hv) hLt hLf hC
    exact compact_limit_upper A L w lim g ((cont_polyEval K a).norm.pow _)
      (fun _=>by dsimp [g]; positivity) (show 0≤(coeffNorm K a)^2 from sq_nonneg _)
      (fun z hz=>by dsimp [g]; rw [abs_of_nonneg (by positivity)]
                    exact pow_le_pow_left₀ (norm_nonneg _) (norm_polyEval_le _ _ _ hz) 2)
      hS hP r (show 0<(r:ℝ)+1 by positivity) hc'

end
end Erdos10.Explicit.Signed

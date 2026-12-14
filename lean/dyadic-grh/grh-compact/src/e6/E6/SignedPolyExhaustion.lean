import E6.SignedPolyCircle

/-! # Exhaust a signed major moment using the pure major caps -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Uncond
open scoped Topology Classical
noncomputable section

def polySupport (K : ℕ) (a : ℕ→ℝ) : Finset ℕ := (range (K+1)).filter (fun j => a j≠0)

def coeffEnergy (K : ℕ) (a : ℕ→ℝ) : ℝ := ∑ j∈polySupport K a, (a j)^2

lemma coeffEnergy_nonneg (K : ℕ) (a : ℕ→ℝ) : 0≤coeffEnergy K a := sum_nonneg fun _ _ => sq_nonneg _

lemma polyEval_support (K : ℕ) (a : ℕ→ℝ) (z : ℂ) :
    polyEval K a z = ∑ j∈polySupport K a, (a j:ℂ)*z^j := by
  symm
  apply sum_filter_of_ne
  intro j hj hn
  by_contra h
  simp [h] at hn

lemma polyEval_sq_le_pure (K : ℕ) (a : ℕ→ℝ) (z : ℂ) :
    ‖polyEval K a z‖^2 ≤ coeffEnergy K a*(∑ j∈polySupport K a, ‖z‖^(2*j)) := by
  rw [polyEval_support]
  let T := polySupport K a
  have h := norm_sum_le T (fun j => (a j:ℂ)*z^j)
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have h' := Finset.sum_mul_sq_le_sq_mul_sq T (fun j => |a j|) (fun j => ‖z‖^j)
  have hp (j:ℕ) : (‖z‖^j)^2=‖z‖^(2*j) := by rw [← pow_mul,Nat.mul_comm j 2]
  simpa only [sq_abs,hp,coeffEnergy,T] using h'

lemma polyDensity_le_pure (K : ℕ) (a : ℕ→ℝ) (A : Finset ℕ) (L : ℕ) (α : ℝ) :
    polyDensity K a A L α ≤ coeffEnergy K a*(∑ j∈polySupport K a, pureDensity A L j α) := by
  have h := mul_le_mul_of_nonneg_left (polyEval_sq_le_pure K a (dyadic L α)) (sq_nonneg ‖primeSpectrum A α‖)
  simpa only [polyDensity,pureDensity,← Finset.mul_sum,mul_left_comm] using h

lemma poly_tail_by_pure (K : ℕ) (a : ℕ→ℝ) (A : Finset ℕ) (L : ℕ) {U : Set ℝ}
    (hU : MeasurableSet U) (hUI : U⊆unitInterval) :
    (∫ α in U, polyDensity K a A L α) ≤
      coeffEnergy K a*(∑ j∈polySupport K a, ∫ α in U, pureDensity A L j α) := by
  have hp (j : ℕ) : IntegrableOn (pureDensity A L j) U :=
    (cont_pureDensity A L j).integrableOn_Icc.mono_set hUI
  calc
    _ ≤ ∫ α in U, coeffEnergy K a*(∑ j∈polySupport K a, pureDensity A L j α) := by
      apply setIntegral_mono_on ((cont_polyDensity K a A L).integrableOn_Icc.mono_set hUI)
        ((integrable_finset_sum _ fun j _ => hp j).const_mul _) hU
      exact fun α _ => polyDensity_le_pure K a A L α
    _ = _ := by rw [integral_const_mul,integral_finsetSum _ (fun j _ => hp j)]

/-- Exhaustion data for a family of finite-denominator cores. `Amono` is the *same*
limiting value for the full pure cap and the exhausted core. Nothing about signed
prime tails is assumed. -/
structure PolyCoreData (K : ℕ) (a : ℕ→ℝ) (A : ℝ→Finset ℕ) (L : ℝ→ℕ) (M : ℝ→Set ℝ)
    (U : ℕ→ℝ→Set ℝ) (Amono : ℕ→ℝ) (d : ℝ) : Prop where
  majorGeometry : ∀ᶠ X in atTop, MeasurableSet (M X) ∧ M X⊆unitInterval
  coreGeometry : ∀ r : ℕ, ∀ᶠ X in atTop, MeasurableSet (U r X) ∧ U r X⊆M X
  pureMajor : ∀ j∈polySupport K a, ∀ ε>0, ∀ᶠ X in atTop,
    ∫ α in M X,pureDensity (A X) (L X) j α ≤ (Amono j+ε)*X
  pureCore : ∀ j∈polySupport K a, ∀ ε>0, ∀ᶠ r : ℕ in atTop, ∀ᶠ X in atTop,
    (Amono j-ε)*X ≤ ∫ α in U r X,pureDensity (A X) (L X) j α
  signedCore : ∀ r : ℕ, ∀ ε>0, ∀ᶠ X in atTop,
    ∫ α in U r X,polyDensity K a (A X) (L X) α ≤ (2*(1+d)+ε)*X

/-- Fixed-denominator saturation: subtract the measured pure cores from their
upper bounds, then use a pointwise finite Cauchy--Schwarz bound on the residual. -/
theorem polyMajor_of_exhaustion (K : ℕ) (a : ℕ→ℝ) (A : ℝ→Finset ℕ) (L : ℝ→ℕ)
    (M : ℝ→Set ℝ) (U : ℕ→ℝ→Set ℝ) (Amono : ℕ→ℝ) (d : ℝ)
    (h : PolyCoreData K a A L M U Amono d) : PolyMajorInput K a A L M d := by
  intro ε he
  let S := polySupport K a
  let E := coeffEnergy K a
  have hE : 0≤E := coeffEnergy_nonneg _ _
  let η : ℝ := ε/(2*(1+E*S.card))
  have hη : 0<η := by dsimp [η]; positivity
  have hiden : η*(2*(1+E*S.card))=ε := div_mul_cancel₀ _ (by positivity)
  have H : ∀ᶠ r : ℕ in atTop, ∀ j∈S, ∀ᶠ X in atTop,
        (Amono j-η)*X ≤ ∫ α in U r X,pureDensity (A X) (L X) j α :=
    (eventually_all_finset S).2 fun j hj => h.pureCore j hj η hη
  obtain ⟨r, hr⟩ := H.exists
  have Hp : ∀ᶠ X in atTop, ∀ j∈S,
    ∫ α in M X,pureDensity (A X) (L X) j α ≤ (Amono j+η)*X :=
    (eventually_all_finset S).2 fun j hj => h.pureMajor j hj η hη
  filter_upwards [h.majorGeometry,h.coreGeometry r,h.signedCore r η hη,Hp,(eventually_all_finset S).2 hr,
    eventually_ge_atTop (0:ℝ)] with X hM hU hB hC hD hX
  have hcast : (∑ j∈S, (∫ α in M X\U r X,pureDensity (A X) (L X) j α)) ≤ (S.card:ℝ)*(2*η*X) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    have hs := integral_inter_add_sdiff hU.1
      ((cont_pureDensity (A X) (L X) j).integrableOn_Icc (μ := volume) |>.mono_set hM.2)
    rw [Set.inter_eq_right.mpr hU.2] at hs
    linarith only [hs,hC j hj,hD j hj]
  have htail := poly_tail_by_pure K a (A X) (L X) (hM.1.diff hU.1) (Set.sdiff_subset.trans hM.2)
  have htail' := htail.trans (mul_le_mul_of_nonneg_left hcast hE)
  have hs := integral_inter_add_sdiff hU.1
    ((cont_polyDensity K a (A X) (L X)).integrableOn_Icc (μ := volume) |>.mono_set hM.2)
  rw [Set.inter_eq_right.mpr hU.2] at hs
  have hXη := congrArg (fun x : ℝ => x*X) hiden
  have hsmall : 0≤η*X := mul_nonneg hη.le hX
  change (∫ α in M X,polyDensity K a (A X) (L X) α) ≤ _
  nlinarith only [hs,htail',hB,hXη,hsmall]

end
end Erdos10.Explicit.Signed

import E6.SignedPolyCount
import E6.SignedMinor

/-! # A common signed density deduction for distinct arc layouts and lengths -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Uncond
open scoped Topology Classical
noncomputable section

def coeffNorm (K : ℕ) (a : ℕ→ℝ) : ℝ := ∑ j∈range (K+1), |a j|

lemma coeffNorm_nonneg (K : ℕ) (a : ℕ→ℝ) : 0 ≤ coeffNorm K a := sum_nonneg fun _ _ => abs_nonneg _

lemma norm_polyEval_le (K : ℕ) (a : ℕ→ℝ) (z : ℂ) (hz : ‖z‖≤1) :
    ‖polyEval K a z‖ ≤ coeffNorm K a := by
  unfold polyEval coeffNorm
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

lemma cont_primeSpectrum (A : Finset ℕ) : Continuous (primeSpectrum A) := by
  unfold primeSpectrum
  simp only [phase_eq_ex]
  exact continuous_finset_sum _ fun p _ => continuous_const.mul (continuous_ex (p:ℝ))

lemma cont_polyEval (K : ℕ) (a : ℕ→ℝ) : Continuous (polyEval K a) := by
  unfold polyEval
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_id.pow _)

lemma cont_polyDensity (K : ℕ) (a : ℕ→ℝ) (A : Finset ℕ) (L : ℕ) : Continuous (polyDensity K a A L) :=
  ((cont_primeSpectrum A).norm.pow _).mul (((cont_polyEval K a).comp (cont_dyadic L)).norm.pow _)

def pureDensity (A : Finset ℕ) (L j : ℕ) (α : ℝ) : ℝ := ‖primeSpectrum A α‖^2 * ‖dyadic L α‖^(2*j)

lemma cont_pureDensity (A : Finset ℕ) (L j : ℕ) : Continuous (pureDensity A L j) :=
  ((cont_primeSpectrum A).norm.pow _).mul ((cont_dyadic L).norm.pow _)

lemma poly_integral_split (K : ℕ) (a : ℕ→ℝ) (A : Finset ℕ) (L : ℕ) {M E : Set ℝ}
    (hM : MeasurableSet M) (hMI : M⊆unitInterval) (hE : MeasurableSet E) (hEI : E⊆unitInterval)
    {m B : ℝ} (hm : 0 ≤ m) (hB : 0≤B)
    (hgood : ∀ α∈(unitInterval\M)\E, ‖polyEval K a (dyadic L α)‖^2 ≤ m*‖dyadic L α‖^2)
    (hsup : ∀ α∈unitInterval\M, ‖primeSpectrum A α‖^2≤B) :
    (∫ α in unitInterval,polyDensity K a A L α) ≤
      (∫ α in M,polyDensity K a A L α)+m*(∫ α in unitInterval\M,pureDensity A L 1 α)+
        volume.real E*(B*(coeffNorm K a)^2) := by
  let U := unitInterval\M
  let f := polyDensity K a A L
  let g := pureDensity A L 1
  have hU : MeasurableSet U := measurableSet_Icc.diff hM
  have hUI : U⊆unitInterval := Set.sdiff_subset
  have hf (s : Set ℝ) (hs : s⊆unitInterval) : IntegrableOn f s :=
    (cont_polyDensity K a A L).integrableOn_Icc.mono_set hs
  have hg (s : Set ℝ) (hs : s⊆unitInterval) : IntegrableOn g s :=
    (cont_pureDensity A L 1).integrableOn_Icc.mono_set hs
  have hs := integral_inter_add_sdiff hM (hf _ subset_rfl)
  rw [Set.inter_eq_right.mpr hMI] at hs
  have ht := integral_inter_add_sdiff hE (hf U hUI)
  have hoff : (∫ α in U\E,f α) ≤ m*(∫ α in U,g α) := by
    have hi : U\E⊆unitInterval := Set.sdiff_subset.trans hUI
    calc
      _ ≤ ∫ α in U\E, m*g α := by
        refine setIntegral_mono_on (hf _ hi) ((hg _ hi).const_mul _) (hU.diff hE) fun α hα => ?_
        have hh := mul_le_mul_of_nonneg_left (hgood α hα) (sq_nonneg ‖primeSpectrum A α‖)
        simpa only [f, g, polyDensity, pureDensity, Nat.mul_one, mul_left_comm] using hh
      _ = m*(∫ α in U\E,g α) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set (hg U hUI) (Eventually.of_forall (fun _ => by dsimp [g,pureDensity]; positivity))
          (Eventually.of_forall Set.sdiff_subset)) hm
  have hon : (∫ α in U∩E,f α) ≤ volume.real E*(B*(coeffNorm K a)^2) := by
    have hi : U∩E⊆unitInterval := Set.inter_subset_left.trans hUI
    have hfE : volume E≠⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hEI)
    have hfU : volume (U∩E)≠⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hi)
    calc
      _ ≤ ∫ α in U∩E,(B*(coeffNorm K a)^2) := by
        apply setIntegral_mono_on (hf _ hi) (integrableOn_const hfU) (hU.inter hE)
        intro α hα
        exact mul_le_mul (hsup α hα.1)
          (pow_le_pow_left₀ (norm_nonneg _) (norm_polyEval_le K a _ (norm_dyadic_le _ _)) 2) (sq_nonneg _) hB
      _ = volume.real (U∩E)*(B*(coeffNorm K a)^2) := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (measureReal_mono Set.inter_subset_right hfE) (by positivity)
  linarith only [hs,ht,hoff,hon]

def ShiftFirstInput (K : ℕ) (a : ℕ→ℝ) (w : Layout) (A : ℝ→Finset ℕ) (L : ℝ→ℕ) : Prop :=
  ∀ j ∈ range (K+1), a j≠0 → Tendsto (fun X : ℝ => (∑ n∈outputTargets w X,count (A X) (L X) j n)/X) atTop (nhds 1)

def PolyMajorInput (K : ℕ) (a : ℕ→ℝ) (A : ℝ→Finset ℕ) (L : ℝ→ℕ) (M : ℝ→Set ℝ) (d : ℝ) : Prop :=
  ∀ ε>0, ∀ᶠ X in atTop, ∫ α in M X, polyDensity K a (A X) (L X) α ≤ (2*(1+d)+ε)*X

def PolySeedInput (A : ℝ→Finset ℕ) (L : ℝ→ℕ) (M : ℝ→Set ℝ) (c : ℝ) : Prop :=
  ∀ ε>0, ∀ᶠ X in atTop, ∫ α in unitInterval\M X, pureDensity (A X) (L X) 1 α ≤ (2*c+ε)*X

/-- Quantitative exceptional-set data. The envelope bounds the *square* of the prime sum. -/
structure PolyExceptionalInput (K : ℕ) (a : ℕ→ℝ) (A : ℝ→Finset ℕ) (L : ℝ→ℕ)
    (M E : ℝ→Set ℝ) (m : ℝ) (B : ℝ→ℝ) : Prop where
  geometry : ∀ᶠ X in atTop, MeasurableSet (M X) ∧ M X⊆unitInterval ∧ MeasurableSet (E X) ∧ E X⊆unitInterval
  minorSup : ∀ᶠ X in atTop, 0≤B X ∧ ∀ α∈unitInterval\M X, ‖primeSpectrum (A X) α‖^2≤B X
  good : ∀ᶠ X in atTop, ∀ α∈(unitInterval\M X)\E X, ‖polyEval K a (dyadic (L X) α)‖^2 ≤ m*‖dyadic (L X) α‖^2
  thin : ∀ ε>0, ∀ᶠ X in atTop, volume.real (E X)*B X≤ε*X

/-- No assumption of positivity on the signed representation function is needed. -/
theorem signed_poly_density (K : ℕ) (a : ℕ→ℝ) (w : Layout) (A : ℝ→Finset ℕ) (L : ℝ→ℕ)
    (M E : ℝ→Set ℝ) (d c m : ℝ) (B : ℝ→ℝ)
    (hm : 0 ≤ m) (hD : 0<1+d+c*m) (ha : ∑ j∈range (K+1), a j=1)
    (hP : ∀ᶠ X in atTop, ∀ p∈A X, p.Prime ∧ Odd p)
    (h₁ : ShiftFirstInput K a w A L) (hmaj : PolyMajorInput K a A L M d)
    (hseed : PolySeedInput A L M c) (hex : PolyExceptionalInput K a A L M E m B) :
    ∀ ε>0, ∀ᶠ X in atTop,
      (((outputTargets w X).filter (fun n => ¬IsRep K n)).card:ℝ) ≤
        ((d+c*m)/(1+d+c*m)+ε)*(X/2) := by
  let f : ℝ→ℕ→ℝ := fun X n => polyCount K a (A X) (L X) n
  let U : ℝ := (coeffNorm K a)^2
  have hU : 0≤U := sq_nonneg _
  have hsupp : ∀ᶠ X in atTop, ∀ n∈outputTargets w X, ¬ IsRep K n → f X n=0 := by
    filter_upwards [hP] with X hP n hn hnr
    exact polyCount_zero_of_not_rep hP a hnr
  have ht : ∀ ε>0, ∀ᶠ X in atTop, (1-ε)*X≤∑ n∈outputTargets w X,f X n := by
    intro ε he
    have hh := tendsto_order.1 (poly_first_ratio K a A (outputTargets w) L ha h₁)
    filter_upwards [hh.1 (1-ε) (by linarith),eventually_ge_atTop (1:ℝ)] with X h hX
    have hx : 0<X := by linarith
    exact ((lt_div_iff₀ hx).mp h).le
  have h₂ : ∀ ε>0, ∀ᶠ X in atTop, (∑ n∈outputTargets w X,f X n^2)≤(2*(1+d+c*m)+ε)*X := by
    intro ε he
    let η := ε/(1+m+U)
    have hη : 0<η := by dsimp [η]; positivity
    have hη' : η*(1+m+U)=ε := div_mul_cancel₀ _ (by positivity)
    filter_upwards [hmaj η hη,hseed η hη,hex.geometry,hex.minorSup,hex.good,hex.thin η hη]
      with X hM hS hGeo hB hG hE
    have h := (polyCount_sq_le_integral K a (A X) (outputTargets w X) (L X)).trans
      (poly_integral_split K a (A X) (L X) hGeo.1 hGeo.2.1 hGeo.2.2.1 hGeo.2.2.2 hm hB.1 hG hB.2)
    have hS' := mul_le_mul_of_nonneg_left hS hm
    have hE' := mul_le_mul_of_nonneg_right hE hU
    have hηX := congrArg (fun t : ℝ => t*X) hη'
    change (∑ n∈outputTargets w X,f X n^2)≤_
    nlinarith only [h,hM,hS',hE',hηX]
  have h := failures_of_supported_moments K w f (2*(1+d+c*m)) (by positivity) hsupp ht h₂
  have heq : 1-2/(2*(1+d+c*m))=(d+c*m)/(1+d+c*m) := by
    field_simp [hD.ne'] <;> ring
  rwa [heq] at h

end
end Erdos10.Explicit.Signed

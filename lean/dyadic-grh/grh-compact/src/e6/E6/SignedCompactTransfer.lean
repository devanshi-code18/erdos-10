import E6.SignedCompactEnergy
import E6.SignedCompactFreeze
import E6.SignedMinorSup

/-! # Transfer compact major cores to the finite consecutive-frequency model -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Uncond
open scoped Topology Classical
noncomputable section

def CompactPrimeInput (A : ℝ→Finset ℕ) (w : Layout) : Prop :=
  ∀ (Q : ℕ) (T : ℝ), 0<T → ∀ ε>0, ∀ᶠ X in atTop, ∀ u∈centersAt Q, ∀ β, |β|≤T/X →
    ‖primeSpectrum (A X) (center u+β)-arcCoeff u.1*V w X β‖≤ε*X

def CompactPhaseInput (L : ℝ→ℕ) (lim : (ℕ×ℕ)→ℂ) (g : ℂ→ℝ) : Prop :=
  ∀ (Q : ℕ) (T : ℝ), 0<T → ∀ ε>0, ∀ᶠ X in atTop, ∀ u∈centersAt Q, ∀ β, |β|≤T/X →
    arcCoeff u.1≠0 → |g (dyadic (L X) (center u+β))-g (lim u)|≤ε

def compactActual (A : ℝ→Finset ℕ) (L : ℝ→ℕ) (g : ℂ→ℝ) (Q : ℕ) (T X : ℝ) : ℝ :=
  ∫ α in compactCore Q T X, ‖primeSpectrum (A X) α‖^2*g (dyadic (L X) α)

def compactModel (w : Layout) (lim : (ℕ×ℕ)→ℂ) (g : ℂ→ℝ) (Q : ℕ) (T X : ℝ) : ℝ :=
  ∑ u∈centersAt Q, (cellWeight u*g (lim u))*(∫ β in compactBeta X T u,‖V w X β‖^2)

lemma abs_norm_sq_sub (x y : ℂ) : |‖x‖^2-‖y‖^2|≤‖x-y‖*(‖x‖+‖y‖) := by
  rw [show ‖x‖^2-‖y‖^2=(‖x‖-‖y‖)*(‖x‖+‖y‖) by ring,
    abs_mul,abs_of_nonneg (show 0≤‖x‖+‖y‖ by positivity)]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)

lemma norm_model_core_le (w : Layout) {X : ℝ} (hX : 1≤X) {u : ℕ×ℕ} (hq : 0<u.1) (β : ℝ) :
    ‖arcCoeff u.1*V w X β‖≤3*X := by
  have hφ : (1:ℝ)≤Nat.totient u.1 := by exact_mod_cast Nat.totient_pos.mpr hq
  have hC : ‖arcCoeff u.1‖≤1 := (norm_arcCoeff_le _).trans (by
    apply (div_le_iff₀ (by linarith)).2
    simpa using hφ)
  rw [norm_mul]
  calc
    _ ≤ 1*(2*X+1) := mul_le_mul hC (norm_V_le_card w (by linarith) β) (norm_nonneg _) zero_le_one
    _ ≤ _ := by linarith

lemma weight_product_error (w : Layout) (A : Finset ℕ) (L : ℕ) (g : ℂ→ℝ) (z₀ : ℂ) {X B d : ℝ}
    (hX : 1≤X) (hB : 0≤B) (hd : 0≤d) (hd' : d≤1) (u : ℕ×ℕ) (hq : 0<u.1) (β : ℝ)
    (hf : |g (dyadic L (center u+β))|≤B)
    (hS : ‖primeSpectrum A (center u+β)-arcCoeff u.1*V w X β‖≤d*X)
    (hg : arcCoeff u.1≠0 → |g (dyadic L (center u+β))-g z₀|≤d) :
    |‖primeSpectrum A (center u+β)‖^2*g (dyadic L (center u+β))-
      (cellWeight u*g z₀)*‖V w X β‖^2|≤(7*B+9)*d*X^2 := by
  let s := primeSpectrum A (center u+β)
  let v := arcCoeff u.1*V w X β
  let f := g (dyadic L (center u+β))
  let f₀ := g z₀
  have hv : ‖v‖≤3*X := norm_model_core_le w hX hq β
  have hs : ‖s‖≤4*X := by
    have hh := norm_add_le (s-v) v
    rw [sub_add_cancel] at hh
    have hh' : ‖s-v‖≤d*X := hS
    linarith only [hh,hh',hv,mul_le_mul_of_nonneg_right hd' (show 0≤X by linarith)]
  have H₁ : |‖s‖^2-‖v‖^2| * |f|≤7*B*d*X^2 := by
    have hh := (abs_norm_sq_sub s v).trans (mul_le_mul (show ‖s-v‖≤d*X from hS)
      (show ‖s‖+‖v‖≤7*X by linarith only [hv,hs]) (by positivity) (by positivity))
    have hh' := mul_le_mul hh (show |f|≤B from hf) (abs_nonneg _) (by positivity)
    nlinarith only [hh']
  have H₂ : ‖v‖^2*|f-f₀|≤9*d*X^2 := by
    by_cases hq0 : arcCoeff u.1=0
    · simp [v,hq0]; positivity
    · have hh := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv 2) (hg hq0) (abs_nonneg _) (by positivity)
      change ‖v‖^2*|f-f₀|≤_
      nlinarith only [hh]
  have hvw : ‖v‖^2 = cellWeight u*‖V w X β‖^2 := by unfold v cellWeight; rw [norm_mul,mul_pow]
  have he : ‖s‖^2*f-(cellWeight u*f₀)*‖V w X β‖^2=(‖s‖^2-‖v‖^2)*f+‖v‖^2*(f-f₀) := by rw [hvw]; ring
  change |‖s‖^2*f-(cellWeight u*f₀)*‖V w X β‖^2|≤_
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖v‖)]
  nlinarith only [H₁,H₂]

lemma compactActual_close_model (A : ℝ→Finset ℕ) (L : ℝ→ℕ) (w : Layout)
    (lim : (ℕ×ℕ)→ℂ) (g : ℂ→ℝ) (hg : Continuous g) (B : ℝ) (hB : 0≤B)
    (hbound : ∀ z : ℂ, ‖z‖≤1 → |g z|≤B) (hS : CompactPrimeInput A w) (hF : CompactPhaseInput L lim g)
    (Q : ℕ) (T : ℝ) (hT : 0<T) :
    ∀ ε>0, ∀ᶠ X in atTop, |compactActual A L g Q T X-compactModel w lim g Q T X|≤ε*X := by
  intro ε he
  let D := 7*B+9
  let M : ℝ := (centersAt Q).card
  let d := min 1 (ε/(1+2*T*D*M))
  have hD : 0<D := by dsimp [D]; positivity
  have hM : 0≤M := Nat.cast_nonneg _
  have hd : 0<d := lt_min one_pos (by positivity)
  have hd' : d≤1 := min_le_left _ _
  have hde : d*(2*T*D*M)≤ε := by
    have hh := (le_div_iff₀ (show 0<1+2*T*D*M by positivity)).mp (min_le_right 1 (ε/(1+2*T*D*M)))
    linarith only [hh,hd.le]
  filter_upwards [hS Q T hT d hd,hF Q T hT d hd,compact_core_grh Q T hT.le,
    eventually_ge_atTop (max 1 (2*T))] with X hS hF hU hX
  have hx : 0<X := by linarith [(le_max_left (1:ℝ) (2*T)).trans hX]
  have hX' : 1≤X := (le_max_left _ _).trans hX
  have hX'' : 2*T≤X := (le_max_right _ _).trans hX
  have ht : T/X≤1/2 := by apply (div_le_iff₀ hx).2; linarith
  have hf : Continuous (fun α => ‖primeSpectrum (A X) α‖^2*g (dyadic (L X) α)) :=
    ((cont_primeSpectrum _).norm.pow _).mul (hg.comp (cont_dyadic _))
  have htrans := compact_sum_integral Q T X hf (hU.1.trans (arcRange_subset _ _)) hU.2
  let F (u : ℕ×ℕ) (β : ℝ) : ℝ := ‖primeSpectrum (A X) (center u+β)‖^2*g (dyadic (L X) (center u+β))
  let G (u : ℕ×ℕ) (β : ℝ) : ℝ := (cellWeight u*g (lim u))*‖V w X β‖^2
  have hdiff (u : ℕ×ℕ) (hu : u∈centersAt Q) :
      |(∫ β in compactBeta X T u,F u β)-(∫ β in compactBeta X T u,G u β)|≤D*d*X^2*(2*(T/X)) := by
    have hq := (mem_centersAt.mp hu).1
    let s := compactBeta X T u
    have hme : MeasurableSet s := compactBeta_measurable _ _ _
    have hf' : Continuous (F u) := hf.comp (continuous_const.add continuous_id)
    have hg' : Continuous (G u) := continuous_const.mul ((cont_V w X).norm.pow 2)
    have hs : s⊆Set.Icc (-(T/X)) (T/X) := compactBeta_subset (by positivity) u
    have hfin : volume s≠⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hs)
    have hI := hf'.integrableOn_Icc (μ := volume) |>.mono_set hs
    have hJ := hg'.integrableOn_Icc (μ := volume) |>.mono_set hs
    rw [← integral_sub hI hJ]
    calc
      _ ≤ ∫ β in s, |F u β-G u β| := abs_integral_le_integral_abs
      _ ≤ ∫ β in s, D*d*X^2 := by
        apply setIntegral_mono_on (hI.sub hJ).abs (integrableOn_const hfin) hme
        intro β hb
        have hb' := abs_le.mpr (hs hb)
        exact weight_product_error w (A X) (L X) g (lim u) hX' hB hd.le hd' u (by omega) β
          (hbound _ (norm_dyadic_le _ _)) (hS u hu β hb') (hF u hu β hb')
      _ = volume.real s*(D*d*X^2) := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ (2*(T/X))*(D*d*X^2) := mul_le_mul_of_nonneg_right (compactBeta_volume_le (by positivity) _) (by positivity)
      _ = _ := by ring
  unfold compactActual compactModel
  rw [htrans]
  have hG (u : ℕ×ℕ) : (cellWeight u*g (lim u))*(∫ β in compactBeta X T u,‖V w X β‖^2)=
      ∫ β in compactBeta X T u,G u β := (integral_const_mul _ _).symm
  simp_rw [hG,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ u∈centersAt Q, |(∫ β in compactBeta X T u,F u β)-(∫ β in compactBeta X T u,G u β)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _∈centersAt Q, D*d*X^2*(2*(T/X)) := sum_le_sum hdiff
    _ = (d*(2*T*D*M))*X := by rw [sum_const,nsmul_eq_mul]; dsimp [M]; field_simp [hx.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hde hx.le

end
end Erdos10.Explicit.Signed

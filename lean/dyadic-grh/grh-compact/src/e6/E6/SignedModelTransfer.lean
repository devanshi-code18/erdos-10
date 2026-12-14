import E6.SignedPrimeModel
import E6.SignedMinor

/-! # Transfer from the explicit major-arc model to prime moments

The analytic estimate supplies just the summed quadratic model error. The harmonic
analysis of the explicit model (a sum over integer intervals) is kept separate.
-/

namespace Erdos10.Explicit.Signed

open Finset Filter MeasureTheory Erdos10.Variance Erdos10.Uncond
open scoped Classical Topology

noncomputable section

def remoteCenters (X : ℝ) : Finset (ℕ×ℕ) := (arcCenters X).filter (fun u => 2 < u.1)

def actualArcMoment (w : Layout) (X : ℝ) (j : ℕ) (U : Finset (ℕ×ℕ)) : ℝ :=
  ∑ u∈U, ∫ β in arcBeta X u, monomialDensity w X j (center u+β)

def modelArcMoment (w : Layout) (X : ℝ) (j : ℕ) (U : Finset (ℕ×ℕ)) : ℝ :=
  ∑ u∈U, ∫ β in arcBeta X u,
    ‖arcCoeff u.1*V w X β‖^2*‖z X (center u+β)‖^(2*j)

/-- The explicit model remote cap, containing no prime exponential sums. -/
def ModelRemoteInput (w : Layout) (j : ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
    modelArcMoment w X j (remoteCenters X)≤(2*DeltaK j+ε)*X

/-- The one-power lower bound for the explicit model, including its diagonal. -/
def ModelSeedInput (w : Layout) (A₁ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
    (A₁+Real.log 2/3-ε)*X ≤ modelArcMoment w X 1 (arcCenters X)

/-- Decomposition into translated arcs. This is geometric and independent of the model
and the additive theorem. The two half-arcs at the endpoints are both included. -/
def ArcMomentDecomposition : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ (w : Layout) (j : ℕ),
    (∫ α in major X, monomialDensity w X j α)=actualArcMoment w X j (arcCenters X) ∧
    (∫ α in remote X, monomialDensity w X j α)=actualArcMoment w X j (remoteCenters X)

lemma arcBeta_subset_shifted_unit (X : ℝ) (u : ℕ×ℕ) : arcBeta X u ⊆ Set.Icc (-center u) (1-center u) := by
  intro β h
  have hh : center u+β ∈ (Set.Icc (0:ℝ) 1) := h.1
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

lemma arcBeta_measurable (X : ℝ) (u : ℕ×ℕ) : MeasurableSet (arcBeta X u) := by
  change MeasurableSet ((fun β : ℝ => center u+β) ⁻¹' arcCell X u)
  apply (measurableSet_Icc.inter measurableSet_Icc).preimage
  exact measurable_const.add measurable_id

lemma cont_V (w : Layout) (X : ℝ) : Continuous (V w X) := by
  unfold V
  simp only [phase_eq_ex']
  exact continuous_finsetSum _ (fun _ _ => continuous_ex _)

lemma integrable_arcBeta {f : ℝ→ℝ} (hf : Continuous f) (X : ℝ) (u : ℕ×ℕ) :
    IntegrableOn f (arcBeta X u) := hf.integrableOn_Icc.mono_set (arcBeta_subset_shifted_unit _ _)

lemma quadratic_comparison (g h : ℂ) {t : ℝ} (ht : 0<t) :
    ‖g‖^2≤(1+t)*‖h‖^2+(1+1/t)*‖g-h‖^2 := by
  have htri : ‖g‖≤‖h‖+‖g-h‖ := by
    have h' := norm_add_le h (g-h)
    rw [show h+(g-h)=g by ring] at h'
    exact h'
  have hu := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq := sq_nonneg (t*‖h‖-‖g-h‖)
  apply hu.trans
  apply (le_of_mul_le_mul_right ?_ ht)
  have hfrac : (1+1/t)*t=1+t := by field_simp [ht.ne']; ring
  calc
    _ ≤ (1+t)*‖h‖^2*t+(1+t)*‖g-h‖^2 := by nlinarith only [hsq]
    _ = _ := by
      conv_rhs => rw [add_mul, mul_right_comm (1+1/t) (‖g-h‖^2) t, hfrac]

lemma single_arc_compare (w : Layout) (X : ℝ) (j : ℕ) (u : ℕ×ℕ) (t : ℝ) (ht : 0<t) :
    let A := (∫ β in arcBeta X u,monomialDensity w X j (center u+β))
    let B := (∫ β in arcBeta X u,‖arcCoeff u.1*V w X β‖^2*‖z X (center u+β)‖^(2*j))
    let E := (∫ β in arcBeta X u,‖S w X (center u+β)-arcCoeff u.1*V w X β‖^2)
    A≤(1+t)*B+(1+1/t)*E ∧ B≤(1+t)*A+(1+1/t)*E := by
  let s (β : ℝ) := S w X (center u+β)
  let m (β : ℝ) := arcCoeff u.1*V w X β
  let p (β : ℝ) := ‖z X (center u+β)‖^(2*j)
  let a (β : ℝ) := ‖s β‖^2*p β
  let b (β : ℝ) := ‖m β‖^2*p β
  let e (β : ℝ) := ‖s β-m β‖^2
  have hs : Continuous s := (cont_S w X).comp (continuous_const.add continuous_id)
  have hm : Continuous m := continuous_const.mul (cont_V w X)
  have hp : Continuous p := ((cont_z X).comp (continuous_const.add continuous_id)).norm.pow _
  have ha : IntegrableOn a (arcBeta X u) := integrable_arcBeta ((hs.norm.pow 2).mul hp) X u
  have hb : IntegrableOn b (arcBeta X u) := integrable_arcBeta ((hm.norm.pow 2).mul hp) X u
  have he : IntegrableOn e (arcBeta X u) := integrable_arcBeta ((hs.sub hm).norm.pow 2) X u
  have hp0 (β) : 0≤p β := by dsimp [p]; positivity
  have hp1 (β) : p β≤1 := pow_le_one₀ (norm_nonneg _) (norm_dyadic_le _ _)
  have ht' : 0≤1+1/t := by positivity
  change (∫ β in arcBeta X u,a β)≤(1+t)*(∫ β in arcBeta X u,b β)+(1+1/t)*(∫ β in arcBeta X u,e β) ∧
    (∫ β in arcBeta X u,b β)≤(1+t)*(∫ β in arcBeta X u,a β)+(1+1/t)*(∫ β in arcBeta X u,e β)
  constructor
  · calc
      _ ≤ ∫ β in arcBeta X u,(1+t)*b β+(1+1/t)*e β := by
        apply setIntegral_mono_on ha ((hb.const_mul _).add (he.const_mul _)) (arcBeta_measurable _ _)
        intro β _
        have h₁ := mul_le_mul_of_nonneg_right (quadratic_comparison (s β) (m β) ht) (hp0 β)
        have h₂ := mul_le_mul_of_nonneg_left (hp1 β) (show 0≤(1+1/t)*e β by dsimp [e]; positivity)
        dsimp [a,b,e] at h₁ h₂ ⊢
        nlinarith only [h₁,h₂]
      _ = _ := by rw [integral_add (hb.const_mul _) (he.const_mul _),integral_const_mul,integral_const_mul]
  · calc
      _ ≤ ∫ β in arcBeta X u,(1+t)*a β+(1+1/t)*e β := by
        apply setIntegral_mono_on hb ((ha.const_mul _).add (he.const_mul _)) (arcBeta_measurable _ _)
        intro β _
        have hcmp := quadratic_comparison (m β) (s β) ht
        rw [norm_sub_rev] at hcmp
        have h₁ := mul_le_mul_of_nonneg_right hcmp (hp0 β)
        have h₂ := mul_le_mul_of_nonneg_left (hp1 β) (show 0≤(1+1/t)*e β by dsimp [e]; positivity)
        dsimp [a,b,e] at h₁ h₂ ⊢
        nlinarith only [h₁,h₂]
      _ = _ := by rw [integral_add (ha.const_mul _) (he.const_mul _),integral_const_mul,integral_const_mul]

lemma arc_moments_compare (w : Layout) (X : ℝ) (j : ℕ) {U : Finset (ℕ×ℕ)}
    (hU : U ⊆ arcCenters X) (t : ℝ) (ht : 0<t) :
    actualArcMoment w X j U ≤ (1+t)*modelArcMoment w X j U+(1+1/t)*modelError w X ∧
    modelArcMoment w X j U ≤ (1+t)*actualArcMoment w X j U+(1+1/t)*modelError w X := by
  let e (u : ℕ×ℕ) := ∫ β in arcBeta X u, ‖S w X (center u+β)-arcCoeff u.1*V w X β‖^2
  have herr : ∑ u∈U,e u ≤ modelError w X := by
    apply sum_le_sum_of_subset_of_nonneg hU
    intro u _ _
    exact integral_nonneg (fun β => sq_nonneg _)
  have hc : 0≤1+1/t := by positivity
  constructor
  · calc
      _ ≤ ∑ u∈U, ((1+t)*(∫ β in arcBeta X u,‖arcCoeff u.1*V w X β‖^2*‖z X (center u+β)‖^(2*j))+
          (1+1/t)*e u) := sum_le_sum (fun u _ => (single_arc_compare w X j u t ht).1)
      _ = (1+t)*modelArcMoment w X j U+(1+1/t)*(∑ u∈U,e u) := by
        simp [modelArcMoment,Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left herr hc) _
  · calc
      _ ≤ ∑ u∈U, ((1+t)*(∫ β in arcBeta X u, monomialDensity w X j (center u+β))+
          (1+1/t)*e u) := sum_le_sum (fun u _ => (single_arc_compare w X j u t ht).2)
      _ = (1+t)*actualArcMoment w X j U+(1+1/t)*(∑ u∈U,e u) := by
        simp [actualArcMoment,Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left herr hc) _

/-- Remote prime moments follow from the explicit model and the square-mean error. -/
theorem remote_major_of_model (w : Layout) (j : ℕ) (hgeom : ArcMomentDecomposition)
    (herror : MajorErrorBound w) (hmodel : ModelRemoteInput w j) : RemoteMajorInput w j := by
  intro ε hε
  let t := min 1 (ε/(8*(1+DeltaK j)))
  have h0 := DeltaK_nonneg j
  have ht : 0<t := lt_min (by norm_num) (div_pos hε (by linarith))
  have ht₁ : t≤1 := min_le_left _ _
  have htlim : t*(8*(1+DeltaK j)) ≤ ε := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  have hc : 0<1+1/t := by positivity
  have hele : (1+t)*(2*DeltaK j+ε/4)+ε/4≤2*DeltaK j+ε := by
    nlinarith only [htlim,mul_nonneg ht.le h0,mul_nonneg ht.le (show 0≤(1:ℝ) by norm_num),
      mul_nonneg hε.le (sub_nonneg.mpr ht₁)]
  filter_upwards [hgeom,herror (ε/(4*(1+1/t))) (by positivity),hmodel (ε/4) (by positivity),
    eventually_ge_atTop (0:ℝ)] with X hG hE hM hX
  rw [(hG w j).2]
  have hsub : remoteCenters X ⊆ arcCenters X := filter_subset _ _
  have hh := (arc_moments_compare w X j hsub t ht).1
  have he : (1+1/t)*modelError w X ≤ (ε/4)*X := by
    have h := mul_le_mul_of_nonneg_left hE hc.le
    convert h using 1
    field_simp [hc.ne'] <;> ring
  have hMa := mul_le_mul_of_nonneg_left hM (show 0≤1+t by positivity)
  have hb := mul_le_mul_of_nonneg_right hele hX
  nlinarith only [hh,he,hMa,hb]

/-- The lower prime seed follows from the model lower bound, with the same error. -/
theorem seed_major_of_model (w : Layout) (A₁ : ℝ) (hA : 0≤A₁) (hgeom : ArcMomentDecomposition)
    (herror : MajorErrorBound w) (hmodel : ModelSeedInput w A₁) : OnePowerMajorInput w A₁ := by
  intro ε hε
  let D := A₁+Real.log 2/3
  have hD : 0≤D := by dsimp [D]; positivity
  let t := min 1 (ε/(4*(1+D)))
  have ht : 0<t := lt_min (by norm_num) (div_pos hε (by linarith))
  have htlim : t*(4*(1+D)) ≤ ε := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  have hc : 0<1+1/t := by positivity
  have hb : (1+t)*(D-ε)≤D-ε/2 := by
    have h' : t*(4*(1+D))=4*t+4*(t*D) := by ring
    rw [h'] at htlim
    have h'' : t*D≤ε/4 := by linarith only [htlim,ht.le]
    rw [show (1+t)*(D-ε)=D-ε+t*D-t*ε by ring]
    linarith only [h'',mul_nonneg ht.le hε.le,hε]
  filter_upwards [hgeom,herror (ε/(4*(1+1/t))) (by positivity),hmodel (ε/4) (by positivity),
    eventually_ge_atTop (0:ℝ)] with X hG hE hM hX
  rw [(hG w 1).1]
  have hh := (arc_moments_compare w X 1 (show arcCenters X⊆arcCenters X from le_rfl) t ht).2
  have he : (1+1/t)*modelError w X ≤ (ε/4)*X := by
    have h := mul_le_mul_of_nonneg_left hE hc.le
    convert h using 1
    field_simp [hc.ne'] <;> ring
  have hM' : (D-ε/4)*X ≤ modelArcMoment w X 1 (arcCenters X) := hM
  change (D-ε)*X≤_
  apply (le_of_mul_le_mul_left ?_ (show 0<1+t by positivity))
  have hBb := mul_le_mul_of_nonneg_right hb hX
  nlinarith only [hh,he,hM',hBb]

end
end Erdos10.Explicit.Signed

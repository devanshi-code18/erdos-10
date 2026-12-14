import E6.SignedPrincipalGRH
import E6.SignedModelTail

/-! # Principal arc tightness derived from the additive model error -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory
open scoped Classical Topology
noncomputable section

lemma arcBeta_in_half {X : ℝ} (hX : 9≤X) {u : ℕ×ℕ} (hu : u∈arcCenters X) :
    arcBeta X u ⊆ Set.Icc (-(1/2):ℝ) (1/2) := by
  intro β hβ
  have hq := (mem_arcCenters.mp hu).1
  have hqr : (1:ℝ)≤u.1 := by exact_mod_cast hq
  have hx : 0<X := by linarith
  have hp := cutoff_le_sqrt (by linarith : 3≤X)
  have hh : cutoff X≤X/2 := by
    apply hp.trans
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (X-4)]
  have hr : cutoff X/((u.1:ℝ)*X)≤1/2 := by
    exact (div_le_iff₀ (by positivity)).2 (hh.trans (by nlinarith [mul_le_mul_of_nonneg_right hqr hx.le]))
  have h := arcBeta_subset hβ
  constructor <;> linarith [h.1,h.2]

lemma principal_center_near {X T : ℝ} {u : ℕ×ℕ}
    (hu : u∈(arcCenters X).filter (fun u => u.1≤2)) {β : ℝ} (hβ : |β|≤T/X) :
    center u+β∈nearPrincipal X T := by
  have h := principalCells_subset_three X hu
  simp only [mem_insert,mem_singleton] at h
  change min |center u+β| (min |center u+β-1/2| |center u+β-1|)≤T/X
  rcases h with rfl|rfl|rfl
  · refine (min_le_left _ _).trans ?_
    simpa [center] using hβ
  · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    have h : center (1,1)+β-1=β := by norm_num [center]
    rwa [h]
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    have h : center (2,1)+β-1/2=β := by norm_num [center]
    rwa [h]

lemma norm_arcCoeff_principal {X : ℝ} {u : ℕ×ℕ} (hu : u∈(arcCenters X).filter (fun u => u.1≤2)) :
    ‖arcCoeff u.1‖=1 := by
  have h := principalCells_subset_three X hu
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · simp [arcCoeff_one]
  · simp [arcCoeff_one]
  · exact norm_arcCoeff_two

lemma principal_tail_bound (w : Layout) {X T : ℝ} (hX : 9≤X) (hT : 0<T)
    (hd : (↑(arcCenters X):Set (ℕ×ℕ)).PairwiseDisjoint (arcCell X)) :
    (∫ α in principal X \ nearPrincipal X T,‖S w X α‖^2) ≤
      3*X/T+2*modelError w X := by
  let U := (arcCenters X).filter (fun u => u.1≤2)
  let B (u : ℕ×ℕ) := arcCell X u \ nearPrincipal X T
  let C (u : ℕ×ℕ) := {β : ℝ | center u+β∈B u}
  let s (α : ℝ) := ‖S w X α‖^2
  let e (u : ℕ×ℕ) (β : ℝ) := ‖S w X (center u+β)-arcCoeff u.1*V w X β‖^2
  let v (β : ℝ) := ‖V w X β‖^2
  have hL : U⊆arcCenters X := filter_subset _ _
  have hC (u) : C u⊆arcBeta X u := fun _ h => h.1
  have hC₀ (u) : MeasurableSet (C u) :=
    ((arcCell_measurable X u).diff (nearPrincipal_measurable X T)).preimage (measurable_const.add measurable_id)
  have hB : principal X\nearPrincipal X T = ⋃ u∈U,B u := by
    rw [principal_eq_iUnion]
    ext α; simp only [B,U,Set.mem_sdiff,Set.mem_iUnion,exists_prop]; tauto
  have hdis : (U:Set (ℕ×ℕ)).PairwiseDisjoint B := by
    intro a ha b hb hn
    exact (hd (hL ha) (hL hb) hn).mono Set.sdiff_subset Set.sdiff_subset
  have hsum : (∫ α in principal X\nearPrincipal X T,s α) =
      ∑ u∈U, ∫ β in C u,s (center u+β) := by
    rw [hB,integral_biUnion_finset U (fun u _ => (arcCell_measurable X u).diff (nearPrincipal_measurable X T)) hdis]
    · refine sum_congr rfl fun u _ => ?_
      let a := center u
      have hp := measurePreserving_add_left (volume : Measure ℝ) a
      exact (hp.setIntegral_preimage_emb (MeasurableEquiv.addLeft a).measurableEmbedding s (B u)).symm
    · intro u _
      exact ((cont_S w X).norm.pow 2).integrableOn_Icc.mono_set
        (Set.sdiff_subset.trans (Set.inter_subset_left : arcCell X u⊆unitInterval))
  have hcell (u) (hu : u∈U) : (∫ β in C u,s (center u+β)) ≤ X/T+2*(∫ β in arcBeta X u,e u β) := by
    have hv : IntegrableOn v (arcBeta X u) := integrable_arcBeta ((cont_V w X).norm.pow 2) X u
    have he : IntegrableOn (e u) (arcBeta X u) :=
      integrable_arcBeta ((((cont_S w X).comp (continuous_const.add continuous_id)).sub
        (continuous_const.mul (cont_V w X))).norm.pow 2) X u
    have hs : IntegrableOn (fun β => s (center u+β)) (arcBeta X u) :=
      integrable_arcBeta (((cont_S w X).comp (continuous_const.add continuous_id)).norm.pow 2) X u
    have htail := model_energy_upper_tail w X (T/X) (by positivity) (C u) (hC₀ u)
      ((hC u).trans (arcBeta_in_half hX (hL hu))) (fun β hb =>
        lt_of_not_ge (fun h => hb.2 (principal_center_near hu h)))
    calc
      _ ≤ ∫ β in C u,2*v β+2*e u β := by
        apply setIntegral_mono_on (hs.mono_set (hC u))
          (((hv.mono_set (hC u)).const_mul _).add ((he.mono_set (hC u)).const_mul _)) (hC₀ u)
        intro β _
        have hh := quadratic_comparison (S w X (center u+β)) (arcCoeff u.1*V w X β) (show (0:ℝ)<1 by norm_num)
        norm_num [norm_mul,norm_arcCoeff_principal hu] at hh
        exact hh
      _ = 2*(∫ β in C u,v β)+2*(∫ β in C u,e u β) := by
        rw [integral_add ((hv.mono_set (hC u)).const_mul _) ((he.mono_set (hC u)).const_mul _),
          integral_const_mul,integral_const_mul]
      _ ≤ _ := by
        have hz := setIntegral_mono_set (f := e u) he (Eventually.of_forall (fun _ => sq_nonneg _))
          (Eventually.of_forall (hC u))
        have ht : 2*(1/(2*(T/X)))=X/T := by field_simp [show X≠0 by linarith,hT.ne'] <;> ring
        dsimp [v]
        rw [← ht]
        linarith only [htail,hz]
  have hnum : (U.card:ℝ)≤3 := by
    exact_mod_cast (show U.card≤3 from (card_le_card (principalCells_subset_three X)).trans (by decide))
  have herror : (∑ u∈U,∫ β in arcBeta X u,e u β) ≤ modelError w X :=
    sum_le_sum_of_subset_of_nonneg hL (fun u _ _ => integral_nonneg (fun _ => sq_nonneg _))
  rw [hsum]
  refine (sum_le_sum hcell).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
  have hnum' : (U.card:ℝ)*(X/T)≤3*(X/T) := mul_le_mul_of_nonneg_right hnum (by positivity)
  calc
    _ ≤ 3*(X/T)+2*modelError w X := add_le_add hnum' (mul_le_mul_of_nonneg_left herror (by norm_num))
    _ = _ := by ring

theorem principal_of_modelError (w : Layout) (h : MajorErrorBound w) : PrincipalRawInput w where
  mass := principal_mass_of_error w h
  tight := by
    intro ε hε
    let T : ℝ := 6/ε
    have hT : 0<T := by dsimp [T]; positivity
    refine ⟨T,hT.le,?_⟩
    filter_upwards [h (ε/4) (by positivity),arcCell_pairwiseDisjoint,eventually_ge_atTop (9:ℝ)] with X hE hD hX
    have he : 3*X/T=(ε/2)*X := by dsimp [T]; field_simp [hε.ne']; ring
    have hb := principal_tail_bound w hX hT hD
    rw [he] at hb
    linarith only [hb,hE]

end
end Erdos10.Explicit.Signed

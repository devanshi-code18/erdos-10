import E6.SignedModelTransfer
import E6.SignedArcGeometry

/-! # Integrating over translated, disjoint major arcs -/

namespace Erdos10.Explicit.Signed

open Finset Filter MeasureTheory Function
open scoped Classical Topology

noncomputable section

lemma arcCell_measurable (X : ℝ) (u : ℕ×ℕ) : MeasurableSet (arcCell X u) :=
  measurableSet_Icc.inter measurableSet_Icc

lemma integral_arc_translate (X : ℝ) (u : ℕ×ℕ) (f : ℝ→ℝ) :
    (∫ α in arcCell X u,f α) = ∫ β in arcBeta X u,f (center u+β) := by
  let a := center u
  have hp := measurePreserving_add_left (volume : Measure ℝ) a
  have he : MeasurableEmbedding (fun β : ℝ => a+β) :=
    (MeasurableEquiv.addLeft a).measurableEmbedding
  exact (hp.setIntegral_preimage_emb he f (arcCell X u)).symm

lemma integral_translate_arcs (w : Layout) (X : ℝ) (j : ℕ) (U : Finset (ℕ×ℕ))
    (hU : Set.Pairwise (U : Set (ℕ×ℕ)) (Disjoint on arcCell X)) :
    (∫ α in ⋃ u∈U, arcCell X u,monomialDensity w X j α) = actualArcMoment w X j U := by
  rw [integral_biUnion_finset U (fun u _ => arcCell_measurable X u) hU
    (fun u _ => mono_integrable w X j (Set.inter_subset_left : arcCell X u⊆unitInterval))]
  exact sum_congr rfl fun u _ => integral_arc_translate X u (monomialDensity w X j)

/-- Once the rational arcs have been shown disjoint and identified, Bochner integration
commutes with their actual finite union, including the two endpoint pieces. -/
theorem arcMomentDecomposition_of_cells
    (h : ∀ᶠ X : ℝ in atTop,
      (Set.Pairwise ((arcCenters X : Finset (ℕ×ℕ)) : Set (ℕ×ℕ)) (Disjoint on arcCell X)) ∧
      (major X = ⋃ u∈arcCenters X,arcCell X u) ∧
      (remote X = ⋃ u∈remoteCenters X,arcCell X u)) : ArcMomentDecomposition := by
  filter_upwards [h] with X hX
  intro w j
  have hsub : remoteCenters X⊆arcCenters X := filter_subset _ _
  have hr : Set.Pairwise (↑(remoteCenters X) : Set (ℕ×ℕ)) (Disjoint on arcCell X) :=
    fun _ hu _ hv hne => hX.1 (hsub hu) (hsub hv) hne
  constructor
  · rw [hX.2.1]
    exact integral_translate_arcs w X j _ hX.1
  · rw [hX.2.2]
    exact integral_translate_arcs w X j _ hr

theorem arcMomentDecomposition_checked : ArcMomentDecomposition := by
  apply arcMomentDecomposition_of_cells
  filter_upwards [arcCell_pairwiseDisjoint,remote_eq_iUnion] with X hd hr
  exact ⟨hd,major_eq_iUnion X,hr⟩

end
end Erdos10.Explicit.Signed

import E5.WeightedMomentBarrierCompensation
import E5.WeightedMomentBarrierCellCount
import E5.WeightedMomentBarrierPointwise
import E5.WeightedMomentBarrierSelberg
import E5.WeightedMomentBarrierUpper
import E5.WeightedMomentBarrierConsequences

/-! # Assembly of the bounded-weight actual-prime moment barrier

Only the independent digital perturbation theorem is supplied at the last
import boundary. All moment estimates here are the prime-only log-squared
ones, with real endpoints and lengths. No pointwise or mean-square estimate
for a von Mangoldt sum is substituted.
-/

namespace Erdos10.WeightedBarrier
open Filter Finset
open scoped Classical Topology
noncomputable section

/-- Compensation, scale count, exclusion, and the two preserved prime moments. -/
theorem exists_moment_compensation (hp : PointwiseInput unitWeights) (hs : Selberg2Input unitWeights)
    {c : ℝ} (hc₀ : 0<c) (hc : c<E4.cRH) :
    ∃ (S : ℕ→Finset Cell) (w : Weights), Compensation c S w ∧ CellCount S ∧ PointwiseInput w ∧ Selberg2Input w := by
  obtain ⟨S,w,hw⟩ := exists_compensation hp hc₀ hc
  have hct := cellCount_of_badChildren hc₀ hc hs S hw.valid
  exact ⟨S,w,hw,hct,pointwise_of_compensation hw hct hp,selberg_of_compensation hw hct hs⟩

lemma weightedMomentBarrier_of_digits
    (hDigits : ∀ {c : ℝ}, c<E4.cRH → ∀ {S : ℕ→Finset Cell} {w : Weights},
      Compensation c S w → CellCount S → TiltPerturbation w ∧ CylinderPerturbation w) :
    WeightedMomentBarrierStatement := by
  intro hp hs c hc
  obtain ⟨d,hcd,hd,hdr⟩ := positive_between_c_and_cRH hc
  obtain ⟨S,w,hw,hcount,hp',hs'⟩ := exists_moment_compensation hp hs hd hdr
  obtain ⟨ht,hCy⟩ := hDigits hdr hw hcount
  exact ⟨w,hw.bounded,mersenneExcluded_mono hcd hw.excludes,hp',hs',ht,hCy⟩

lemma sharpness_of_barrier (h : WeightedMomentBarrierStatement) : SharpnessStatement :=
  sharpness_of_lower_and_upper (noBlackBoxBelow_of_barrier h)
    (fun _ hw hs ε hε=>budget_eventually_of_selberg hw hs ε hε)

end
end Erdos10.WeightedBarrier

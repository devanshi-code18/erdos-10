import E6.SignedWitnessGramDensity
import E6.SignedWitnessSupport
import E6.Delta10.Cap
import E6.Delta10.K9.Cap
import E6.Delta10.K7.Cap

/-! # Witnesses with the available variance certificates supplied -/

namespace Erdos10.Explicit.Signed
open Filter Finset Erdos10.Uncond Erdos10.Variance
open scoped Topology Classical

/-- The shared Khalfalah--Pintz variance caps; degree three is needed only for the unconditional row. -/
structure WitnessLowCaps : Prop where
  two : DeltaK 2 ≤ momentCap 2
  four : DeltaK 4 ≤ momentCap 4

lemma witness_delta7_cert : DeltaK 7 ≤ momentCap 7 := by
  have h := Erdos10.Delta10.DeltaK7_le
  norm_num [momentCap,momentCapQ] at h ⊢
  linarith

lemma witness_delta9_cert : DeltaK 9 ≤ momentCap 9 := by
  have h := Erdos10.Delta10.DeltaK9_le
  norm_num [momentCap,momentCapQ] at h ⊢
  exact h

lemma witness_delta10_cert : DeltaK 10 ≤ momentCap 10 := by
  have h := Erdos10.Delta10.DeltaK10_le
  norm_num [momentCap,momentCapQ] at h ⊢
  exact h

lemma witnessCaps_uncond (h : WitnessLowCaps) (h3 : DeltaK 3 ≤ momentCap 3) : WitnessMomentCaps aU := by
  intro j hj hn
  have hJ := mem_range.mp hj
  interval_cases j <;>
    first | exact h.two | exact h3 | exact h.four | exact witness_delta7_cert | exact witness_delta9_cert | exact witness_delta10_cert |
      (exfalso; apply hn; norm_num [aU,coeffsOf,uncondWitness,List.getD])

lemma witnessCaps_grhPrefix (h : WitnessLowCaps) : WitnessMomentCaps aGP := by
  intro j hj hn
  have hJ := mem_range.mp hj
  interval_cases j <;>
    first | exact h.two | exact h.four | exact witness_delta7_cert | exact witness_delta9_cert | exact witness_delta10_cert |
      (exfalso; apply hn; norm_num [aGP,coeffsOf,grhPrefixWitness,List.getD])

lemma witnessCaps_grhWindow (h : WitnessLowCaps) : WitnessMomentCaps aGW := by
  intro j hj hn
  have hJ := mem_range.mp hj
  interval_cases j <;>
    first | exact h.two | exact h.four | exact witness_delta7_cert | exact witness_delta9_cert | exact witness_delta10_cert |
      (exfalso; apply hn; norm_num [aGW,coeffsOf,grhWindowWitness,List.getD])

end Erdos10.Explicit.Signed

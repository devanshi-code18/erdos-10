import E3.MSPFive
import E3.Final
import E3.AtomE0
import E3.HeadBT

/-!
# Theorem 10.31 (MS♮), piece P_c: `CompleteMoments`

`completeMoments_of_inputs : BGKPrime → BourgainArbitrary → AtomLemma → TouchWeight → CompleteMoments`
assembles equation (5) (`part_five`), equation (4) (`part_head`), the correction supports
(`part_corr`) and the bad singletons (`part_single`); `completeMoments_lit` takes the literature
inputs in the form used by `msnatBox_of`.
-/

namespace E3

namespace MSP

open Finset Real E3.MS

/-- **Theorem 10.31, piece P_c (`CompleteMoments`).** -/
theorem completeMoments_of_inputs (hBGK : BGKPrime) (hB : BourgainArbitrary) (hA : AtomLemma)
    (hTW : TouchWeight) : CompleteMoments := by
  intro c' a b hc' hc'3 ha ha2 hb
  have hb0 : 0 < b := by linarith
  obtain ⟨K₅, C₅, hC₅, h5⟩ := part_five hBGK hB hA hTW c' a b hc' hc'3 ha ha2 hb
  obtain ⟨K₄, C₄, hC₄, h4⟩ := part_head hBGK hB hA c' a b hc' hc'3 ha ha2 hb
  obtain ⟨K₃, h3⟩ := part_corr hBGK hB c' a b hc' hc'3 ha ha2 hb
  obtain ⟨K₁, h1⟩ := part_single hB b hb0
  refine ⟨K₅ + K₄ + K₃ + K₁, fun K hK hKe => ⟨C₅ + C₄ + 10, by positivity, fun η hη hη1 => ?_⟩⟩
  obtain ⟨H₅, hH₅⟩ := h5 K (by omega) hKe η hη hη1
  obtain ⟨H₄, hH₄⟩ := h4 K (by omega) hKe η hη hη1
  obtain ⟨H₃, hH₃⟩ := h3 K (by omega) η hη hη1
  obtain ⟨H₀, hH₀⟩ := Z1_inv_le_Delta c' hc'
  refine ⟨max (max H₅ H₄) (max H₃ H₀), fun H hH P₀ Q t hP₀ hQ => ?_⟩
  have hH5 : H₅ ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hH4 : H₄ ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hH3 : H₃ ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
  have hH0 : H₀ ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
  have hZ0 : 0 < Z1 c' H := lt_of_lt_of_le one_pos (Z1_ge_one c' hc' H)
  have hΔ : 0 ≤ Delta H := le_trans (by positivity) (hH₀ H hH0)
  refine ⟨fun S hS hprod => ?_, fun S hS hprod p hp => ?_, fun S hS hprod => ?_, fun q hq => ?_⟩
  · refine (hH₅ H hH5 P₀ Q t hP₀ hQ S hS hprod).trans ?_
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pS_nonneg S))
    positivity
  · refine (hH₄ H hH4 P₀ Q t hP₀ hQ S hS hprod p hp).trans ?_
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pS_nonneg S))
    split_ifs
    · positivity
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · refine (hH₃ H hH3 Q t hQ S hS hprod).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (pS_nonneg S)
  · have hm := hQ q hq
    refine (h1 K (by omega) q t hm.1 hm.2.1 hm.2.2.2.2).trans ?_
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hm.1.pos
    exact div_le_div_of_nonneg_right (by linarith) hq0.le

/-- `CompleteMoments` from the literature inputs (in the form used by `msnatBox_of`). -/
theorem completeMoments_lit (hBGK : Erdos10.E0.BGK) (hB : BourgainArbitrary) (hBSG : Erdos10.E0.PolyBSG)
    (hBT : Erdos10.BrunTitchmarsh) : CompleteMoments :=
  completeMoments_of_inputs (bgkPrime_of_E0 hBGK) hB (atomLemma_of_E0 hBGK hBSG) (touchWeight_of_shared hBT)

end MSP

end E3

import E3.RoughUnionAtom
import E3.RoughUnionDensity
import E3.AtomE0

/-! # The averaged atom input for Theorem R -/

namespace E3.R

open Finset HeadSandwich RoughUnion

open Classical in
lemma probJ_hitR_eq_progressionHit {K M : ℕ} (J p n : ℕ) (β : Starts K M) :
    probJ J (fun j => hitR p n M (fun i => (β i).val) j) = progressionHit J 1 p (fun _ => n) β := by
  unfold probJ progressionHit
  rw [← boxMean_eq_cplxMean K J]
  unfold boxMean
  congr 1
  rw [Finset.card_filter]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  unfold hitI hit hitR onProgression
  simp only [add_comm 1]

/-- The exact shared upper bound follows from the subgroup atom lemma. In fact, uniform
averaging over one relative period gives precisely the complete atom, so the stated inner
finite-box error may be omitted. -/
theorem ubAtomR_of_atom (hAtom : AtomLemma) : UBAtomR := by
  classical
  obtain ⟨K₀,C,hC,h⟩ := averaged_progression_atom hAtom 6 (by norm_num)
  refine ⟨K₀,C,hC,fun K hK hKe Q ρ M J n ν hρ hM hJ hν hν₁ hdom p hp hp₂ _ => ?_⟩
  let d := ord2 p
  let g := Nat.gcd d M
  let D := 2/ρ*thetaR Q g
  have hD0 : 0 ≤ D := mul_nonneg (by positivity) (zero_le_one.trans (thetaR_one_le Q g))
  have hD : DensityOn ν g D := by
    intro f hf hgf
    rw [mul_div_assoc]
    exact hdom g (Nat.gcd_dvd_right _ _) f hf hgf
  have hd : 2 ≤ d := HU.ord2_ge_two hp hp₂
  have h' := h K hK hKe M J 1 p (fun _ => n) hM hJ hp hp₂ hd ν D hν hν₁ hD0 hD
  simp_rw [probJ_hitR_eq_progressionHit]
  apply h'.trans
  have ht : (relPeriod d M:ℝ) ≤ d := by exact_mod_cast Nat.div_le_self d (Nat.gcd d M)
  refine add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hD0) ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)

/-- Averaged atom bound with the existing published-input route to the subgroup atom lemma. -/
theorem ubAtomR_of_inputs (hBGK : Erdos10.E0.BGK) (hBSG : Erdos10.E0.PolyBSG) : UBAtomR :=
  ubAtomR_of_atom (atomLemma_of_E0 hBGK hBSG)

end E3.R

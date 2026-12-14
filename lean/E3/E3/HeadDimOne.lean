import E3.HeadLowerFinal
import E3.HUMain
import E3.HUMertens

/-!
# Theorem 10.20 (complete model): the head has dimension one

`headDimOne_thm`: from BGK, Bourgain's arbitrary-modulus bound, the atom lemma, Mertens, (5), and
the shared lemmas `TouchWeight` (Brun–Titchmarsh) and `NewPrimeExclusion` (Rankin + atom lemma).
-/

namespace E3

theorem headDimOne_thm (hBGK : BGKPrime) (hB : BourgainArbitrary) (hA : AtomLemma) (hM : Mertens2)
    (hTW : TouchWeight) (hNPE : NewPrimeExclusion) (K_univ : ℕ) (C₀ : ℝ) (hC₀ : 0 < C₀)
    (h5 : Bound5 K_univ C₀) : HeadDimOne := by
  obtain ⟨K₁L, hL⟩ := oneStepLower K_univ C₀ hC₀ h5 hA hBGK hM hTW hNPE
  obtain ⟨K₁U, hU⟩ := HU.oneStepUpper_of_inputs_noMertens_BGK hB hBGK hA K_univ C₀ h5 hTW hNPE
  exact headDimOne_of_steps (max K₁L K₁U) K_univ C₀ h5 (fun K hK hKe =>
    ⟨hL K (le_trans (le_max_left _ _) hK) hKe, hU K (le_trans (le_max_right _ _) hK) hKe⟩)

end E3

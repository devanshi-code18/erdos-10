import E3.TheoremS
import E3.TheoremNC
import E3.HeadDimOne
import E3.HeadBT
import ErdosE0.Mertens2Proof
import E3.HeadNPE

/-!
# Main theorems with Mertens' second theorem discharged

`Mertens2` is proved from Mathlib in `ErdosE0/Mertens2Proof.lean` (vendored verbatim). The
corollaries below drop it from the hypotheses of Theorem S, NC_K and Theorem 10.20; Theorem 10.20 also
takes the shared Brun–Titchmarsh statement in place of `TouchWeight`.
-/

namespace E3

theorem mertens2 : Mertens2 := Erdos10.mertens2_proof

theorem thmS' (K_univ : ℕ) (C₀ : ℝ) (hC₀ : 0 < C₀) (h5 : Bound5 K_univ C₀) (hAtom : AtomLemma)
    (hBC : BourgainChangCor45) : TheoremS C₀ :=
  thmS K_univ C₀ hC₀ h5 hAtom hBC mertens2

theorem thmNC' (hMS : MSnatBox) (hAtom : AtomLemma) (hBC : BourgainChangCor45)
    (hR : RudnevPointPlane) : NCK :=
  thmNC hMS hAtom hBC hR mertens2

/-- **Theorem 10.20 (complete model)**, with Mertens discharged and `TouchWeight` derived from the
shared Brun–Titchmarsh statement. -/
theorem headDimOne' (hBGK : BGKPrime) (hB : BourgainArbitrary) (hA : AtomLemma)
    (hBT : Erdos10.BrunTitchmarsh) (hNPE : NewPrimeExclusion) (K_univ : ℕ) (C₀ : ℝ) (hC₀ : 0 < C₀)
    (h5 : Bound5 K_univ C₀) : HeadDimOne :=
  headDimOne_thm hBGK hB hA mertens2 (touchWeight_of_shared hBT) hNPE K_univ C₀ hC₀ h5

/-- **Theorem 10.20 (complete model)** with Mertens, `TouchWeight` and `NewPrimeExclusion` discharged. -/
theorem headDimOne'' (hBGK : BGKPrime) (hB : BourgainArbitrary) (hA : AtomLemma)
    (hBT : Erdos10.BrunTitchmarsh) (K_univ : ℕ) (C₀ : ℝ) (hC₀ : 0 < C₀) (h5 : Bound5 K_univ C₀) :
    HeadDimOne :=
  headDimOne' hBGK hB hA hBT (newPrimeExclusion hA) K_univ C₀ hC₀ h5

end E3

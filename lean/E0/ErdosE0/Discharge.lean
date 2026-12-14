import ErdosE0.Final
import ErdosE0.MertensProof

/-!
# Mertens discharged

`Erdos10.mertensReciprocal_proof` (Mathlib-only, `ErdosE0/MertensProof.lean`) proves E1's
`MertensReciprocal`, so it drops out of every statement.
-/

namespace Erdos10.E0

theorem mertensReciprocal : Erdos10.E1.MertensReciprocal := Erdos10.mertensReciprocal_proof

/-- **Theorem 9.4 and the survival bound (5)**, modulo BGK, Bourgain–Chang (two-prime), polynomial
BSG and Brun–Titchmarsh only. -/
theorem uniform_avoidance_survival' (hBGK : BGK) (hBC : BourgainChangTwoPrime) (hBSG : PolyBSG)
    (hBT : BrunTitchmarsh) :
    ∃ K : ℕ, Even K ∧
      (∀ (P : Finset ℕ) (r : ℕ → ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
        ∃ a : Fin K → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧
          ∀ p ∈ P, ¬ (∑ i, 2 ^ a i ≡ r p [MOD p])) ∧
      ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ Z : ℕ, 3 ≤ Z → ∀ (P : Finset ℕ) (r : ℕ → ℕ),
        (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ ordTwo p ≤ Z) →
        Real.log (3 * Z) ^ (-C0) ≤
          ((Finset.univ.filter (fun a : Fin K → Fin (P.lcm ordTwo) =>
            ∀ p ∈ P, ¬ (∑ k, 2 ^ (a k).val ≡ r p [MOD p]))).card : ℝ) /
            ((P.lcm ordTwo : ℕ) : ℝ) ^ K :=
  Avoid.uniform_avoidance_survival hBGK hBC hBSG mertensReciprocal hBT

/-- **Theorem 9.4**, modulo BGK, Bourgain–Chang (two-prime) and polynomial BSG only. -/
theorem uniform_avoidance' (hBGK : BGK) (hBC : BourgainChangTwoPrime) (hBSG : PolyBSG) :
    ∃ K : ℕ, Even K ∧ ∀ (P : Finset ℕ) (r : ℕ → ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      ∃ a : Fin K → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧
        ∀ p ∈ P, ¬ (∑ i, 2 ^ a i ≡ r p [MOD p]) :=
  Avoid.uniform_avoidance hBGK hBC hBSG mertensReciprocal

end Erdos10.E0

import E5.Fourier

/-! # The character twist estimate on the offsets used by the digit argument -/

namespace E5
open Finset ArithmeticFunction
open scoped Classical

/-- For the dilated square-root arcs used by the Gallagher intervals and
all the shorter partial sums. No assertion for arbitrary real offsets. -/
def TiltGBoundRestricted (C : ℝ) : Prop :=
  ∀ x : ℕ, 2 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ x →
    ∀ χ : DirichletCharacter ℂ q, ∀ β : ℝ, |β| * Real.sqrt (x : ℝ) ≤ 16 →
      ‖(∑ n ∈ Icc 1 x, (vonMangoldt n : ℂ) * χ (n : ZMod q) * ee ((n : ℝ) * β)) -
        (if χ = 1 then ∑ n ∈ Icc 1 x, ee ((n : ℝ) * β) else 0)‖ ≤
        C * Real.sqrt (x : ℝ) * Real.sqrt (1 + |β| * (x : ℝ)) * Real.log ((q : ℝ) * (x : ℝ)) ^ 2

/-- Restricted form of the character estimate in Lemma 6.17. -/
def LemmaGcharRestricted : Prop := ∃ C : ℝ, TiltGBoundRestricted C

end E5

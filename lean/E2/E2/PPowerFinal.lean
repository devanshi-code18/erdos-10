import E2.PPowerMain
import E2.Stepanov4

/-!
# Theorem 9.7 `thm:cong-ppower`, unconditional

Every finite set `P` of odd primes whose orders `ord_p 2` are prime powers, and every choice of
residues `r_p`, admits exponents `0 < a < b < c` with `2^a + 2^b + 2^c ≢ r_p (mod p)` for all
`p ∈ P`. The two-draw bound is `Stepanov.twoDraw` (Jacobi regime, `t ≤ 64`, Stepanov regime).
-/

namespace Erdos10.E2.PPower

theorem cong_ppower (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ IsPrimePow (tt p))
    (r : ℕ → ℕ) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ ∀ p ∈ P, 2 ^ a + 2 ^ b + 2 ^ c ≠ (r p : ZMod p) :=
  cong_ppower_of Stepanov.twoDraw P hP r

end Erdos10.E2.PPower

import Mathlib

/-!
# Brun–Titchmarsh inequality (named input)

Self-contained so that other clusters can vendor this file verbatim.
-/

namespace Erdos10

/-- **Brun–Titchmarsh inequality** in the Montgomery–Vaughan form (H. L. Montgomery and
R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), 119–134, Theorem 2): for `q ≥ 1`,
`gcd(a, q) = 1`, `x ≥ 0` and `y > q`, the number of primes `p ≡ a (mod q)` with `x < p ≤ x + y` is
at most `2y / (φ(q) log(y/q))`, i.e. `π(x + y; q, a) − π(x; q, a) ≤ 2y/(φ(q) log(y/q))`. -/
def BrunTitchmarsh : Prop :=
  ∀ (x y : ℝ) (q a : ℕ), 1 ≤ q → Nat.Coprime a q → 0 ≤ x → (q : ℝ) < y →
    (((Finset.range (⌊x + y⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ x < (p : ℝ) ∧ p ≡ a [MOD q])).card : ℝ) ≤
      2 * y / ((Nat.totient q : ℝ) * Real.log (y / q))

end Erdos10

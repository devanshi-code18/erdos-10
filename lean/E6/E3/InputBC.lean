import E3.Basic

/-!
# Named input: Bourgain–Chang, Corollary 4.5

J. Bourgain, M.-C. Chang, *Exponential sum estimates over subgroups and almost subgroups of
`ℤ_Q^*`, where `Q` is composite with few prime factors*, GAFA 16 (2006); Corollary 4.5 in the
preprint numbering (math.ucr.edu/~mcc/paper/122 NewExp.pdf, (4.17)–(4.20)); CRAS 339 (2004),
Theorem 2.5.

Source statement. Let `q = ∏ p_α^{ν_α}` have few prime factors (`∑ ν_α < C₀`), and `θ ∈ ℤ_q^*`
with `ord_p(θ) > q^δ` for all `p ∣ q`. Then, for `t > q^δ`,
`max_{ξ ∈ ℤ_q^*} |∑_{s=1}^{t} e_q(ξθ^s)| < t^{1-ε}`, `ε = ε(δ, C₀) > 0`.

Range of `t`. The source proves the corollary by applying its Theorem 4.1 to the *set*
`A = {θ^s : s = 1, …, t}`, so the sum is a sum over `t` distinct elements, i.e. `t ≤ ord_q(θ)`.
Without this restriction the statement is false (e.g. `q = 7`, `θ = 2`, `δ = 1/2`, `C₀ = 2`:
`∑_{s ≤ 3m} e_7(2^s) = m·η` with `|η| = √2`, which exceeds `t^{1-ε}` for large `t`).
`BourgainChangCor45` therefore carries the hypothesis `t ≤ ord_q(θ)`; lengths beyond the order
are handled by the period reduction `bc_period_reduction` (proved in `E3.BCReduction`).

Conventions: `θ, ξ` are natural numbers coprime to `q` (representatives of units); `∑ ν_α` is
`Ω(q) = (Nat.primeFactorsList q).length`; `ord_p(θ) = orderOf (θ : ZMod p)`.
-/

namespace E3

/-- **Bourgain–Chang, GAFA 2006, Corollary 4.5** (named input; see the module docstring for the
source and for the range `q^δ < t ≤ ord_q(θ)`). For every `δ > 0` and `C₀` there is `ε > 0`
such that: if `Ω(q) < C₀`, `θ` is a unit mod `q` with `ord_p(θ) > q^δ` for every prime `p ∣ q`,
`q^δ < t ≤ ord_q(θ)` and `ξ` is a unit mod `q`, then `|∑_{s=1}^t e_q(ξ θ^s)| < t^{1-ε}`. -/
def BourgainChangCor45 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C₀ : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ (q θ : ℕ), (Nat.primeFactorsList q).length < C₀ → Nat.Coprime θ q →
      (∀ p ∈ q.primeFactors, (q : ℝ) ^ δ < (orderOf (θ : ZMod p) : ℝ)) →
      ∀ t : ℕ, (q : ℝ) ^ δ < t → t ≤ orderOf (θ : ZMod q) →
      ∀ ξ : ℕ, Nat.Coprime ξ q →
        ‖∑ s ∈ Finset.Icc 1 t, eN q ((ξ * θ ^ s : ℕ) : ℤ)‖ < (t : ℝ) ^ (1 - ε)

end E3

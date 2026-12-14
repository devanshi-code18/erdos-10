import E4RH.Assembly
import E4RH.ZeroCount

/-!
# Theorem 6.6 modulo RH and two classical unconditional inputs

`growing_rh_classical`: assuming `RiemannHypothesis` (Mathlib's statement), the local zero count
`N(T+1) - N(T) ≪ log T` (S1) and the truncated explicit formula for `ψ` (S4), for every `ε > 0`
and every large `n` there is a prime `p ∈ (7n/8, n]` with
`wt (n - p) ≤ (c_RH + ε) log₂ n`, `c_RH = 1/2 - 1/(2 log₂(2+√3))`.
-/

namespace E4RH

open Real

theorem growing_rh_classical (hRH : RiemannHypothesis) (hZ : LocalZeroCount)
    (hE : TruncatedExplicitFormula) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧
      (E4.wt (n - p) : ℝ) ≤ (E4.cRH + ε) * logb 2 n :=
  E4.growing_rhK 4 (selberg_of_RH hRH hZ hE) ε hε

/-- the same with the numerical constant `0.2369` -/
theorem growing_rh_classical_02369 (hRH : RiemannHypothesis) (hZ : LocalZeroCount)
    (hE : TruncatedExplicitFormula) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧
      (E4.wt (n - p) : ℝ) ≤ 0.2369 * logb 2 n := by
  have hc := E4.cRH_bounds
  obtain ⟨n₀, h⟩ := growing_rh_classical hRH hZ hE (0.2369 - E4.cRH) (by linarith [hc.2])
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨p, hp, h1, h2, h3⟩ := h n hn
  exact ⟨p, hp, h1, h2, by rwa [show E4.cRH + (0.2369 - E4.cRH) = 0.2369 by ring] at h3⟩

/-- **Selberg's mean value (with `(log X)^4`) from RH and the truncated explicit formula**; the local
zero count is proved under RH (`localZeroCount_of_RH`). -/
theorem selberg_of_RH_S4 (hRH : RiemannHypothesis) (hE : TruncatedExplicitFormula) :
    E4.SelbergMeanValueK 4 :=
  selberg_of_RH hRH (localZeroCount_of_RH hRH) hE

/-- **Theorem 6.6 modulo RH and the truncated explicit formula (S4).** -/
theorem growing_rh_S4 (hRH : RiemannHypothesis) (hE : TruncatedExplicitFormula)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧
      (E4.wt (n - p) : ℝ) ≤ (E4.cRH + ε) * logb 2 n :=
  growing_rh_classical hRH (localZeroCount_of_RH hRH) hE ε hε

theorem growing_rh_S4_02369 (hRH : RiemannHypothesis) (hE : TruncatedExplicitFormula) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧
      (E4.wt (n - p) : ℝ) ≤ 0.2369 * logb 2 n :=
  growing_rh_classical_02369 hRH (localZeroCount_of_RH hRH) hE

end E4RH

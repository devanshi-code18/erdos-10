import DyadicGRH.Main
import E2.WRC

/-!
# Proposition 6.16(i) with no hypotheses (grh-lean pin)

`DyadicGRH.grhchar2_of_grhLean : E5.Cyl.GRHchar2` (the dyadic bridge from grh-lean's checked
Riemann hypotheses, `grh-compact/DYADIC_GRH.md`) discharges E2's verbatim copy
`Erdos10.E2.WG.GRHchar2` (`grhchar2_E2`). Hence:

* `reduction_grhLean`: the budget `c(β,γ)` of every method in the class (support on the ball,
  achievable at every large `K`), with no analytic hypotheses;
* `cs_budget_grhLean`: the Cauchy–Schwarz point gives `c(β, 1 − H2(β)/2)`;
* `cRH_budget_grhLean`: at `u* = (2−√3)/4` this is `c_RH = 1/2 − 1/(2 log₂(2+√3)) = 0.236837759894…`
  (`cs_min_eq_cRH`, `cRH_bounds`).
-/

open Real

namespace Erdos10.E2.WG

theorem psiChi_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) : psiChi χ x = E5.Cyl.psiChi χ x := rfl

/-- E2's copy of the dyadic GRH input, discharged by the grh-lean bridge. -/
theorem grhchar2_E2 : GRHchar2 := by
  obtain ⟨C, hC0, hC⟩ := DyadicGRH.grhchar2_of_grhLean
  exact ⟨C, hC0, fun K hK χ x hx => by rw [psiChi_eq]; exact hC K hK χ x hx⟩

/-- **Prop. 6.16(i), with no hypotheses.** -/
theorem reduction_grhLean (β γ : ℝ) (hβ0 : 0 ≤ β) (hβ : β < 1 / 2)
    (hach : ∀ η : ℝ, 0 < η → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ n : ℕ, ∃ μ : ZMod (2 ^ K) → ℝ,
      (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1 ∧ (∀ a, μ a ≠ 0 → a ∈ ballZ n β) ∧
        Amass μ ≤ (2 : ℝ) ^ ((K : ℝ) * (γ + η)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      (Erdos10.E2.Weight.wt (n - p) : ℝ) ≤ (cost β γ + ε) * Real.logb 2 n :=
  reduction grhchar2_E2 β γ hβ0 hβ hach ε hε

/-- **The Cauchy–Schwarz point, with no hypotheses.** -/
theorem cs_budget_grhLean (β : ℝ) (hβ0 : 0 < β) (hβ : β < 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      (Erdos10.E2.Weight.wt (n - p) : ℝ) ≤ (cost β (1 - H2 β / 2) + ε) * Real.logb 2 n :=
  cs_budget grhchar2_E2 β hβ0 hβ ε hε

/-- **The `c_RH` budget, with no hypotheses.** -/
theorem cRH_budget_grhLean (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      (Erdos10.E2.Weight.wt (n - p) : ℝ) ≤ (cRH + ε) * Real.logb 2 n :=
  cs_budget_cRH grhchar2_E2 ε hε

end Erdos10.E2.WG

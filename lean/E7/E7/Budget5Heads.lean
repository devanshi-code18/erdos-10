import E7.Budget5
import E7.Heads16
import E7.HeadsTail

/-!
# E7 / Corollary 10.7: no budget-five construction, every `Λ` of the table

For `Λ ∈ {16, 48, 60, 64, 72, 80, 96}`, `θ ∈ [3/4, 1]` with `log(1/θ) < u_Λ` and `C > 0`: for all
large `N` there is no budget-five construction for `N` (`BudgetFiveConstruction`: odd squarefree
`W`, `log₂ W ≤ C log₂ N`, primes = head primes or of order `≥ (log₂ N)^θ`, any residues) —
`no_construction` applied to `heads<Λ>_tail` (modulo `ShparlinskiL3`).
-/

open Filter

namespace E7.Budget

open E7.Tail

/-- **No budget-five construction, `Λ = 16`** (modulo `ShparlinskiL3`) -/
theorem no_budget_five_16 (hSV : E7.Capacity.ShparlinskiL3) (C θ : ℝ) (hC : 0 < C) (hθ : 3 / 4 ≤ θ)
    (hθ1 : θ ≤ 1) (hθu : Real.log (1 / θ) < 1680 / 4096) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      BudgetFiveConstruction ({3, 5, 17, 257} : Finset ℕ) C θ N → False :=
  no_construction (fun C' hC' => heads16_tail hSV C' θ hC' hθ hθ1 hθu) hC (by linarith)

/-- **No budget-five construction, `Λ = 48`** (modulo `ShparlinskiL3`) -/
theorem no_budget_five_48 (hSV : E7.Capacity.ShparlinskiL3) (C θ : ℝ) (hC : 0 < C) (hθ : 3 / 4 ≤ θ)
    (hθ1 : θ ≤ 1) (hθu : Real.log (1 / θ) < 30946 / 110592) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      BudgetFiveConstruction ({3, 5, 7, 13, 17, 97, 241, 257, 673} : Finset ℕ) C θ N → False :=
  no_construction (fun C' hC' => heads48_tail hSV C' θ hC' hθ hθ1 hθu) hC (by linarith)

/-- **No budget-five construction, `Λ = 60`** (modulo `ShparlinskiL3`) -/
theorem no_budget_five_60 (hSV : E7.Capacity.ShparlinskiL3) (C θ : ℝ) (hC : 0 < C) (hθ : 3 / 4 ≤ θ)
    (hθ1 : θ ≤ 1) (hθu : Real.log (1 / θ) < 56428 / 216000) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      BudgetFiveConstruction ({3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321} : Finset ℕ) C θ N → False :=
  no_construction (fun C' hC' => heads60_tail hSV C' θ hC' hθ hθ1 hθu) hC (by linarith)

/-- **No budget-five construction, `Λ = 64`** (modulo `ShparlinskiL3`) -/
theorem no_budget_five_64 (hSV : E7.Capacity.ShparlinskiL3) (C θ : ℝ) (hC : 0 < C) (hθ : 3 / 4 ≤ θ)
    (hθ1 : θ ≤ 1) (hθu : Real.log (1 / θ) < 106200 / 262144) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      BudgetFiveConstruction ({3, 5, 17, 257, 65537, 641, 6700417} : Finset ℕ) C θ N → False :=
  no_construction (fun C' hC' => heads64_tail hSV C' θ hC' hθ hθ1 hθu) hC (by linarith)

/-- **No budget-five construction, `Λ = 72`** (modulo `ShparlinskiL3`) -/
theorem no_budget_five_72 (hSV : E7.Capacity.ShparlinskiL3) (C θ : ℝ) (hC : 0 < C) (hθ : 3 / 4 ≤ θ)
    (hθ1 : θ ≤ 1) (hθu : Real.log (1 / θ) < 94946 / 373248) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      BudgetFiveConstruction ({3, 5, 7, 13, 17, 19, 37, 73, 109, 241, 433, 38737} : Finset ℕ) C θ N →
        False :=
  no_construction (fun C' hC' => heads72_tail hSV C' θ hC' hθ hθ1 hθu) hC (by linarith)

/-- **No budget-five construction, `Λ = 80`** (modulo `ShparlinskiL3`) -/
theorem no_budget_five_80 (hSV : E7.Capacity.ShparlinskiL3) (C θ : ℝ) (hC : 0 < C) (hθ : 3 / 4 ≤ θ)
    (hθ1 : θ ≤ 1) (hθu : Real.log (1 / θ) < 172694 / 512000) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      BudgetFiveConstruction ({3, 5, 11, 17, 31, 41, 257, 61681, 4278255361} : Finset ℕ) C θ N →
        False :=
  no_construction (fun C' hC' => heads80_tail hSV C' θ hC' hθ hθ1 hθu) hC (by linarith)

/-- **No budget-five construction, `Λ = 96`** (modulo `ShparlinskiL3`) -/
theorem no_budget_five_96 (hSV : E7.Capacity.ShparlinskiL3) (C θ : ℝ) (hC : 0 < C) (hθ : 3 / 4 ≤ θ)
    (hθ1 : θ ≤ 1) (hθu : Real.log (1 / θ) < 244270 / 884736) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      BudgetFiveConstruction ({3, 5, 7, 13, 17, 97, 193, 241, 257, 673, 65537, 22253377} : Finset ℕ)
        C θ N → False :=
  no_construction (fun C' hC' => heads96_tail hSV C' θ hC' hθ hθ1 hθu) hC (by linarith)

end E7.Budget

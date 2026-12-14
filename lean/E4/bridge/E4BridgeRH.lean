import E4RH
import Main

/-!
# Bridge: Theorem 6.6 with RH discharged and Selberg's mean value derived

On grh-lean's pin (Lean v4.35.0, Mathlib 56a00585, with PrimeNumberTheoremAnd at a4fb698, the
last PNT+ commit on that pin): `riemannHypothesis` (grh-lean) discharges Mathlib's
`RiemannHypothesis`; `E4RH.localZeroCount_of_RH` proves the local zero count (S1) from it, and
`E4RH.selberg_of_RH` derives the mean value from RH, S1 and the truncated explicit formula (S4).
-/

namespace E4Bridge

open Real

/-- **Theorem 6.6, modulo only S1 and S4** (both unconditional classical theorems). -/
theorem growing_rh_mod_classical (hZ : E4RH.LocalZeroCount) (hE : E4RH.TruncatedExplicitFormula)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧
      (E4.wt (n - p) : ℝ) ≤ (E4.cRH + ε) * logb 2 n :=
  E4RH.growing_rh_classical riemannHypothesis hZ hE ε hε

theorem growing_rh_mod_classical_02369 (hZ : E4RH.LocalZeroCount)
    (hE : E4RH.TruncatedExplicitFormula) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧
      (E4.wt (n - p) : ℝ) ≤ 0.2369 * logb 2 n :=
  E4RH.growing_rh_classical_02369 riemannHypothesis hZ hE

/-- **Theorem 6.6, modulo only the truncated explicit formula (S4).** -/
theorem growing_rh_mod_S4 (hE : E4RH.TruncatedExplicitFormula) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧
      (E4.wt (n - p) : ℝ) ≤ (E4.cRH + ε) * logb 2 n :=
  E4RH.growing_rh_S4 riemannHypothesis hE ε hε

theorem growing_rh_mod_S4_02369 (hE : E4RH.TruncatedExplicitFormula) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧
      (E4.wt (n - p) : ℝ) ≤ 0.2369 * logb 2 n :=
  E4RH.growing_rh_S4_02369 riemannHypothesis hE

/-- the local zero count, unconditionally (RH discharged) -/
theorem localZeroCount : E4RH.LocalZeroCount := E4RH.localZeroCount_of_RH riemannHypothesis

/-- **Theorem 6.6, unconditionally**: RH is grh-lean's `riemannHypothesis`; Selberg's mean value
(with `(log X)^4`, `X^{1/5} ≤ h ≤ X`) is derived from it (`E4RH.selbergR_of_RH`). For every
`ε > 0` and every large `n` there is a prime `p ∈ (7n/8, n]` with
`wt (n - p) ≤ (c_RH + ε) log₂ n`, `c_RH = 1/2 - 1/(2 log₂(2+√3)) = 0.23683…`. -/
theorem growing_rh_unconditional (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧
      (E4.wt (n - p) : ℝ) ≤ (E4.cRH + ε) * logb 2 n :=
  E4RH.growing_rh_of_RH riemannHypothesis ε hε

theorem growing_rh_unconditional_02369 :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧
      (E4.wt (n - p) : ℝ) ≤ 0.2369 * logb 2 n :=
  E4RH.growing_rh_of_RH_02369 riemannHypothesis

/-- Selberg's mean value (restricted form), unconditionally -/
theorem selbergR : E4.SelbergMeanValueR 4 (1 / 5) := E4RH.selbergR_of_RH riemannHypothesis

/-- **Corollary 6.7(i), many ones, unconditionally** -/
theorem many_ones_unconditional (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ p : ℕ, p.Prime ∧ 2 ^ (L - 1) ≤ p ∧ p < 2 ^ L ∧
      (1 / 2 + 1 / (2 * logb 2 (2 + √3)) - ε) * L ≤ (E4.wt p : ℝ) :=
  E4RH.many_ones_of_RH riemannHypothesis ε hε

open Classical in
/-- **Corollary 6.7(ii), unconditionally**, for `c ∈ (1/10, 1/4]` (bound `≪ X^{1-2c+ε}`) and
`c > c_RH` (finite exceptional set) -/
theorem exceptional_unconditional :
    (∀ c : ℝ, 1 / 10 < c → c ≤ 1 / 4 → ∀ ε : ℝ, 0 < ε → ∃ A X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      ((((Finset.range (⌊X⌋₊ + 1)).filter (E4.Exc c)).card : ℕ) : ℝ) ≤
        A * X ^ (1 - 2 * c + ε)) ∧
    (∀ c : ℝ, E4.cRH < c → {n : ℕ | E4.Exc c n}.Finite) :=
  E4RH.exceptional_of_RH riemannHypothesis

/-- **Corollary 6.7(i), few ones, unconditionally** -/
theorem few_ones_unconditional (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ p : ℕ, p.Prime ∧ 2 ^ (L - 1) ≤ p ∧ p < 2 ^ L ∧
      (E4.wt p : ℝ) ≤ (E4.cRH + ε) * L :=
  E4RH.few_ones_of_RH riemannHypothesis ε hε

/-- **Theorem 6.9, unconditionally**, for window exponents `ϑ ∈ (1/5, 1/2]` -/
theorem many_primes_unconditional (lam ϑ : ℝ) (hϑ : 1 / 5 < ϑ) (hϑ2 : ϑ ≤ 1 / 2)
    (ha0 : 0 < (lam - ϑ / 2) / (1 - ϑ)) (ha1 : (lam - ϑ / 2) / (1 - ϑ) ≤ 1 / 2)
    (hcon : 1 - 2 * ϑ < (1 - ϑ) * E4.H2 ((lam - ϑ / 2) / (1 - ϑ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      X ^ (ϑ + (1 - ϑ) * E4.H2 ((lam - ϑ / 2) / (1 - ϑ)) - ε) ≤
        ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧ (E4.wt p : ℝ) ≤ lam * logb 2 X)).card
          : ℕ) : ℝ) :=
  E4RH.many_primes_of_RH riemannHypothesis lam ϑ hϑ hϑ2 ha0 ha1 hcon ε hε

/-- **Selberg's mean value, unconditionally, for every `1 ≤ h ≤ X`** (with `(log X)^4`) -/
theorem selbergK : E4.SelbergMeanValueK 4 := E4RH.selbergK_of_RH riemannHypothesis

open Classical in
/-- **Corollary 6.7(ii), unconditionally, for every `c ∈ (0, 1/4]`** -/
theorem exceptional_full_unconditional (c : ℝ) (hc0 : 0 < c) (hc : c ≤ 1 / 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ A X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      ((((Finset.range (⌊X⌋₊ + 1)).filter (E4.Exc c)).card : ℕ) : ℝ) ≤ A * X ^ (1 - 2 * c + ε) :=
  E4RH.exceptional_full_of_RH riemannHypothesis c hc0 hc ε hε

/-- **Theorem 6.9, unconditionally, every window exponent `ϑ ∈ (0, 1/2]`** -/
theorem many_primes_full_unconditional (lam ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ2 : ϑ ≤ 1 / 2)
    (ha0 : 0 < (lam - ϑ / 2) / (1 - ϑ)) (ha1 : (lam - ϑ / 2) / (1 - ϑ) ≤ 1 / 2)
    (hcon : 1 - 2 * ϑ < (1 - ϑ) * E4.H2 ((lam - ϑ / 2) / (1 - ϑ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      X ^ (ϑ + (1 - ϑ) * E4.H2 ((lam - ϑ / 2) / (1 - ϑ)) - ε) ≤
        ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧ (E4.wt p : ℝ) ≤ lam * logb 2 X)).card
          : ℕ) : ℝ) :=
  E4RH.many_primes_full_of_RH riemannHypothesis lam ϑ hϑ hϑ2 ha0 ha1 hcon ε hε

/-- **Theorem 6.8, unconditionally** (with `(log X)^4`): uniformly in `k`,
`E_k(X) ≤ C X (log X)^4 2^{-k}`. -/
theorem gaps_unconditional :
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ, (E4.Ek k X : ℝ) ≤ C * X * Real.log X ^ 4 / 2 ^ k :=
  E4RH.gaps_full_of_RH riemannHypothesis

/-- **Selberg's mean value with `(log X)^3`, unconditionally, for every `1 ≤ h ≤ X`** -/
theorem selbergK3 : E4.SelbergMeanValueK 3 := E4RH.selbergK3_of_RH riemannHypothesis

/-- **Theorem 6.8, unconditionally, in the paper's form**: uniformly in `k`,
`E_k(X) ≤ C X (log X)^3 2^{-k}`. -/
theorem gaps3_unconditional :
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ, (E4.Ek k X : ℝ) ≤ C * X * Real.log X ^ 3 / 2 ^ k :=
  E4RH.gaps3_of_RH riemannHypothesis

/-- **Theorem 6.9, few zeros, unconditionally, every `ϑ ∈ (0, 1/2]`** -/
theorem many_primes_zeros_unconditional (lam ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ2 : ϑ ≤ 1 / 2)
    (ha0 : 0 < (lam - ϑ / 2) / (1 - ϑ)) (ha1 : (lam - ϑ / 2) / (1 - ϑ) ≤ 1 / 2)
    (hcon : 1 - 2 * ϑ < (1 - ϑ) * E4.H2 ((lam - ϑ / 2) / (1 - ϑ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      X ^ (ϑ + (1 - ϑ) * E4.H2 ((lam - ϑ / 2) / (1 - ϑ)) - ε) ≤
        ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧ (E4.nzeros p : ℝ) ≤ lam * logb 2 X)).card
          : ℕ) : ℝ) :=
  E4RH.many_primes_zeros_of_RH riemannHypothesis lam ϑ hϑ hϑ2 ha0 ha1 hcon ε hε

/-- table, `λ = 0.237`: `#{p < X : ones ≤ λ log₂ X} ≥ X^{0.62095 - ε}`, unconditionally -/
theorem table_ones_237 (ε : ℝ) (hε : 0 < ε) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    X ^ ((12419 / 20000 : ℝ) - ε) ≤ ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧
      (E4.wt p : ℝ) ≤ (237 / 1000 : ℝ) * logb 2 X)).card : ℕ) : ℝ) :=
  E4RH.count_of_feasible riemannHypothesis _ _ E4.eRH_lower_237 ε hε

/-- table, `λ = 0.237`: `#{p < X : zeros ≤ λ log₂ X} ≥ X^{0.62095 - ε}`, unconditionally -/
theorem table_zeros_237 (ε : ℝ) (hε : 0 < ε) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    X ^ ((12419 / 20000 : ℝ) - ε) ≤ ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧
      (E4.nzeros p : ℝ) ≤ (237 / 1000 : ℝ) * logb 2 X)).card : ℕ) : ℝ) :=
  E4RH.count_zeros_of_feasible riemannHypothesis _ _ E4.eRH_lower_237 ε hε

/-- table, `λ = 0.25`: `#{p < X : ones ≤ λ log₂ X} ≥ X^{0.72755 - ε}`, unconditionally -/
theorem table_ones_250 (ε : ℝ) (hε : 0 < ε) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    X ^ ((14551 / 20000 : ℝ) - ε) ≤ ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧
      (E4.wt p : ℝ) ≤ (1 / 4 : ℝ) * logb 2 X)).card : ℕ) : ℝ) :=
  E4RH.count_of_feasible riemannHypothesis _ _ E4.eRH_lower_250 ε hε

/-- table, `λ = 0.25`: `#{p < X : zeros ≤ λ log₂ X} ≥ X^{0.72755 - ε}`, unconditionally -/
theorem table_zeros_250 (ε : ℝ) (hε : 0 < ε) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    X ^ ((14551 / 20000 : ℝ) - ε) ≤ ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧
      (E4.nzeros p : ℝ) ≤ (1 / 4 : ℝ) * logb 2 X)).card : ℕ) : ℝ) :=
  E4RH.count_zeros_of_feasible riemannHypothesis _ _ E4.eRH_lower_250 ε hε

/-- table, `λ = 0.26`: `#{p < X : ones ≤ λ log₂ X} ≥ X^{0.76595 - ε}`, unconditionally -/
theorem table_ones_260 (ε : ℝ) (hε : 0 < ε) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    X ^ ((15319 / 20000 : ℝ) - ε) ≤ ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧
      (E4.wt p : ℝ) ≤ (13 / 50 : ℝ) * logb 2 X)).card : ℕ) : ℝ) :=
  E4RH.count_of_feasible riemannHypothesis _ _ E4.eRH_lower_260 ε hε

/-- table, `λ = 0.26`: `#{p < X : zeros ≤ λ log₂ X} ≥ X^{0.76595 - ε}`, unconditionally -/
theorem table_zeros_260 (ε : ℝ) (hε : 0 < ε) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    X ^ ((15319 / 20000 : ℝ) - ε) ≤ ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧
      (E4.nzeros p : ℝ) ≤ (13 / 50 : ℝ) * logb 2 X)).card : ℕ) : ℝ) :=
  E4RH.count_zeros_of_feasible riemannHypothesis _ _ E4.eRH_lower_260 ε hε

/-- table, `λ = 0.3`: `#{p < X : ones ≤ λ log₂ X} ≥ X^{0.86055 - ε}`, unconditionally -/
theorem table_ones_300 (ε : ℝ) (hε : 0 < ε) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    X ^ ((17211 / 20000 : ℝ) - ε) ≤ ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧
      (E4.wt p : ℝ) ≤ (3 / 10 : ℝ) * logb 2 X)).card : ℕ) : ℝ) :=
  E4RH.count_of_feasible riemannHypothesis _ _ E4.eRH_lower_300 ε hε

/-- table, `λ = 0.3`: `#{p < X : zeros ≤ λ log₂ X} ≥ X^{0.86055 - ε}`, unconditionally -/
theorem table_zeros_300 (ε : ℝ) (hε : 0 < ε) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    X ^ ((17211 / 20000 : ℝ) - ε) ≤ ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧
      (E4.nzeros p : ℝ) ≤ (3 / 10 : ℝ) * logb 2 X)).card : ℕ) : ℝ) :=
  E4RH.count_zeros_of_feasible riemannHypothesis _ _ E4.eRH_lower_300 ε hε

/-- table, `λ = 0.33`: `#{p < X : ones ≤ λ log₂ X} ≥ X^{0.90555 - ε}`, unconditionally -/
theorem table_ones_330 (ε : ℝ) (hε : 0 < ε) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    X ^ ((18111 / 20000 : ℝ) - ε) ≤ ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧
      (E4.wt p : ℝ) ≤ (33 / 100 : ℝ) * logb 2 X)).card : ℕ) : ℝ) :=
  E4RH.count_of_feasible riemannHypothesis _ _ E4.eRH_lower_330 ε hε

/-- table, `λ = 0.33`: `#{p < X : zeros ≤ λ log₂ X} ≥ X^{0.90555 - ε}`, unconditionally -/
theorem table_zeros_330 (ε : ℝ) (hε : 0 < ε) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    X ^ ((18111 / 20000 : ℝ) - ε) ≤ ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧
      (E4.nzeros p : ℝ) ≤ (33 / 100 : ℝ) * logb 2 X)).card : ℕ) : ℝ) :=
  E4RH.count_zeros_of_feasible riemannHypothesis _ _ E4.eRH_lower_330 ε hε

/-- table, `λ = 0.4`: `#{p < X : ones ≤ λ log₂ X} ≥ X^{0.96995 - ε}`, unconditionally -/
theorem table_ones_400 (ε : ℝ) (hε : 0 < ε) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    X ^ ((19399 / 20000 : ℝ) - ε) ≤ ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧
      (E4.wt p : ℝ) ≤ (2 / 5 : ℝ) * logb 2 X)).card : ℕ) : ℝ) :=
  E4RH.count_of_feasible riemannHypothesis _ _ E4.eRH_lower_400 ε hε

/-- table, `λ = 0.4`: `#{p < X : zeros ≤ λ log₂ X} ≥ X^{0.96995 - ε}`, unconditionally -/
theorem table_zeros_400 (ε : ℝ) (hε : 0 < ε) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    X ^ ((19399 / 20000 : ℝ) - ε) ≤ ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧
      (E4.nzeros p : ℝ) ≤ (2 / 5 : ℝ) * logb 2 X)).card : ℕ) : ℝ) :=
  E4RH.count_zeros_of_feasible riemannHypothesis _ _ E4.eRH_lower_400 ε hε

/-- table, `λ = 0.45`: `#{p < X : ones ≤ λ log₂ X} ≥ X^{0.99265 - ε}`, unconditionally -/
theorem table_ones_450 (ε : ℝ) (hε : 0 < ε) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    X ^ ((19853 / 20000 : ℝ) - ε) ≤ ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧
      (E4.wt p : ℝ) ≤ (9 / 20 : ℝ) * logb 2 X)).card : ℕ) : ℝ) :=
  E4RH.count_of_feasible riemannHypothesis _ _ E4.eRH_lower_450 ε hε

/-- table, `λ = 0.45`: `#{p < X : zeros ≤ λ log₂ X} ≥ X^{0.99265 - ε}`, unconditionally -/
theorem table_zeros_450 (ε : ℝ) (hε : 0 < ε) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    X ^ ((19853 / 20000 : ℝ) - ε) ≤ ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧
      (E4.nzeros p : ℝ) ≤ (9 / 20 : ℝ) * logb 2 X)).card : ℕ) : ℝ) :=
  E4RH.count_zeros_of_feasible riemannHypothesis _ _ E4.eRH_lower_450 ε hε

end E4Bridge

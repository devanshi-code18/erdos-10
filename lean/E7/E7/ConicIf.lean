import Mathlib

/-!
# E7 / Proposition `prop:barriers-conic`: the "if" direction

For the rank-two family `a = (2u+α, u+v+β, 2v+γ)`, `P = n − 2^α X² − 2^β XY − 2^γ Y²`.
* `conic_identity`: if `α + γ = 2β − 2` then `P = n − 2^α (X + 2^{β−1−α} Y)²` (in any field, `zpow` exponents);
* `conic_factor`: hence `P = (c − d L)(c + d L)` with `L = X + 2^{β−1−α}Y` whenever `c² = n`, `d² = 2^α`
  (over `ℂ` such `c, d` exist: `P` is reducible); over `ℚ`, if `α = 2a` is even and `n = m²`, take
  `c = m`, `d = 2^a` (`conic_factor_rat`).
The "only if" direction (singular-matrix criterion) is not formalized.
-/

namespace E7.Conic

variable {K : Type*} [Field K]

theorem conic_identity (α β γ : ℤ) (h : α + γ = 2 * β - 2) (n X Y : K) (h2 : (2 : K) ≠ 0) :
    n - (2 : K) ^ α * X ^ 2 - (2 : K) ^ β * X * Y - (2 : K) ^ γ * Y ^ 2 =
      n - (2 : K) ^ α * (X + (2 : K) ^ (β - 1 - α) * Y) ^ 2 := by
  have e1 : (2 : K) ^ α * (2 * (2 : K) ^ (β - 1 - α)) = (2 : K) ^ β := by
    rw [show (2 : K) * (2 : K) ^ (β - 1 - α) = (2 : K) ^ (1 + (β - 1 - α)) by
      rw [zpow_add₀ h2, zpow_one], ← zpow_add₀ h2]; congr 1; ring
  have e2 : (2 : K) ^ α * ((2 : K) ^ (β - 1 - α)) ^ 2 = (2 : K) ^ γ := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ h2]; congr 1; push_cast; omega
  have : (2 : K) ^ α * (X + (2 : K) ^ (β - 1 - α) * Y) ^ 2 =
      (2 : K) ^ α * X ^ 2 + ((2 : K) ^ α * (2 * (2 : K) ^ (β - 1 - α))) * X * Y +
        ((2 : K) ^ α * ((2 : K) ^ (β - 1 - α)) ^ 2) * Y ^ 2 := by ring
  rw [this, e1, e2]; ring

theorem conic_factor (α β γ : ℤ) (h : α + γ = 2 * β - 2) (n X Y c d : K) (h2 : (2 : K) ≠ 0)
    (hc : c ^ 2 = n) (hd : d ^ 2 = (2 : K) ^ α) :
    n - (2 : K) ^ α * X ^ 2 - (2 : K) ^ β * X * Y - (2 : K) ^ γ * Y ^ 2 =
      (c - d * (X + (2 : K) ^ (β - 1 - α) * Y)) * (c + d * (X + (2 : K) ^ (β - 1 - α) * Y)) := by
  rw [conic_identity α β γ h n X Y h2, ← hc, ← hd]; ring

/-- over `ℚ`: `α = 2a` even and `n = m²` give a rational factorization -/
theorem conic_factor_rat (a β γ : ℤ) (h : 2 * a + γ = 2 * β - 2) (m : ℤ) (X Y : ℚ) :
    (m : ℚ) ^ 2 - (2 : ℚ) ^ (2 * a) * X ^ 2 - (2 : ℚ) ^ β * X * Y - (2 : ℚ) ^ γ * Y ^ 2 =
      ((m : ℚ) - (2 : ℚ) ^ a * (X + (2 : ℚ) ^ (β - 1 - 2 * a) * Y)) *
        ((m : ℚ) + (2 : ℚ) ^ a * (X + (2 : ℚ) ^ (β - 1 - 2 * a) * Y)) := by
  apply conic_factor (2 * a) β γ h _ X Y _ _ (by norm_num) rfl
  rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring

end E7.Conic

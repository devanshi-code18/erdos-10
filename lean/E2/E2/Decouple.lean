import Mathlib

/-!
# Paper v22, Theorem 9.7 `thm:cong-ppower`, first piece: decoupling

"For `p` of order `q^a`, `2^x mod p` depends only on the `q`-coordinate of `x`, so the Chinese
remainder theorem separates different order bases `q`, whose periods are coprime."
Stated for the unit `2 ∈ (ℤ/p)^*` (`p` odd), or any elements of groups:
* `pow_iff`: `g^x = g^y ↔ x ≡ y (mod ord g)` (the value depends only on `x mod ord g`);
* `decouple`: if `ord g₁` and `ord g₂` are coprime, every pair of targets `(g₁^i, g₂^j)` is attained by
  some `x < ord g₁ · ord g₂`, so as `x` runs over `ℤ/(ord g₁ · ord g₂)` the two coordinates are
  independent and uniform.
The two-draw atom bound (Jacobi sums), the union bounds and the 233 exact atom checks of 9.7 are not
formalized. Kernel proofs.
-/
namespace Erdos10.E2.Decouple

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

theorem pow_iff (g : G₁) (x y : ℕ) : g ^ x = g ^ y ↔ x ≡ y [MOD orderOf g] :=
  pow_eq_pow_iff_modEq

theorem decouple (g₁ : G₁) (g₂ : G₂) (h1 : 0 < orderOf g₁) (h2 : 0 < orderOf g₂)
    (h : Nat.Coprime (orderOf g₁) (orderOf g₂)) (i j : ℕ) :
    ∃ x < orderOf g₁ * orderOf g₂, g₁ ^ x = g₁ ^ i ∧ g₂ ^ x = g₂ ^ j := by
  set k := Nat.chineseRemainder h i j
  refine ⟨k, Nat.chineseRemainder_lt_mul h i j h1.ne' h2.ne', ?_, ?_⟩
  · exact (pow_iff g₁ k i).mpr k.prop.1
  · exact (pow_iff g₂ k j).mpr k.prop.2

/-- The unit `2` modulo an odd prime and its order. -/
theorem two_unit (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ u : (ZMod p)ˣ, (u : ZMod p) = 2 ∧ orderOf u = orderOf (2 : ZMod p) ∧ 0 < orderOf u := by
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  refine ⟨ZMod.unitOfCoprime 2 hcop, by simp, ?_, orderOf_pos _⟩
  rw [← orderOf_units]
  simp

end Erdos10.E2.Decouple

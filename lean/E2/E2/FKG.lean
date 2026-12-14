import Mathlib

/-!
# Paper v22, Proposition 10.24 `prop:barriers-correlation` (i): a Harris–FKG inequality fails

Model (paper, §"Phase-4 barriers"): `A_q = {q ∣ n − Σ_{i ≤ R} 2^{a_i}}` with the exponents `a_i`
independent and uniform modulo the common order. Here `q = 23`, `q' = 89` (both of 2-order 11,
and `23 · 89 = 2^11 − 1`), `R = 2`, `n = 53`. The exponent pair is uniform on
`ZMod 11 × ZMod 11` (121 equally likely outcomes); `2 ^ a` uses the representative `a.val`,
which is legitimate because `2^11 ≡ 1` modulo both primes (`pow_period`).
All finite checks are kernel `decide`.
-/
namespace Erdos10.E2.FKG

/-- The event `A_q` at target `n` for the exponent pair `a`. -/
def hit (q n : ℤ) (a : ZMod 11 × ZMod 11) : Prop :=
  q ∣ n - 2 ^ a.1.val - 2 ^ a.2.val

instance (q n : ℤ) : DecidablePred (hit q n) := fun a => by unfold hit; infer_instance

/-- Probability of an event on the uniform space `ZMod 11 × ZMod 11`. -/
def prob (E : ZMod 11 × ZMod 11 → Prop) [DecidablePred E] : ℚ :=
  ((Finset.univ.filter E).card : ℚ) / 121

theorem card_space : Fintype.card (ZMod 11 × ZMod 11) = 121 := by decide

/-- Both primes have 2-order 11. -/
theorem order_23 : orderOf (2 : ZMod 23) = 11 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem order_89 : orderOf (2 : ZMod 89) = 11 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem mersenne_11 : (23 : ℤ) * 89 = 2 ^ 11 - 1 := by norm_num

/-- The events only depend on the exponents modulo the common order 11. -/
theorem pow_period (q : ℤ) (hq : q ∣ 2 ^ 11 - 1) (a : ℕ) : q ∣ 2 ^ (a + 11) - 2 ^ a := by
  have : (2 : ℤ) ^ (a + 11) - 2 ^ a = 2 ^ a * (2 ^ 11 - 1) := by ring
  rw [this]
  exact Dvd.dvd.mul_left hq _

theorem card_hit_23 : (Finset.univ.filter (hit 23 53)).card = 6 := by decide
theorem card_hit_89 : (Finset.univ.filter (hit 89 53)).card = 4 := by decide
theorem card_hit_both :
    (Finset.univ.filter (fun a => hit 23 53 a ∧ hit 89 53 a)).card = 0 := by decide
theorem card_neither :
    (Finset.univ.filter (fun a => ¬ hit 23 53 a ∧ ¬ hit 89 53 a)).card = 111 := by decide

/-- **Proposition 10.24 (i).** For `q = 23`, `q' = 89`, `R = 2`, `n = 53`:
`Pr(A_23) = 6/121`, `Pr(A_89) = 4/121`, `Pr(A_23 ∩ A_89) = 0`, and
`Pr(neither) = 111/121 < 13455/14641 = (1 − Pr A_23)(1 − Pr A_89)`. -/
theorem harris_fkg_fails :
    prob (hit 23 53) = 6 / 121 ∧
    prob (hit 89 53) = 4 / 121 ∧
    prob (fun a => hit 23 53 a ∧ hit 89 53 a) = 0 ∧
    prob (fun a => ¬ hit 23 53 a ∧ ¬ hit 89 53 a) = 111 / 121 ∧
    (1 - prob (hit 23 53)) * (1 - prob (hit 89 53)) = 13455 / 14641 ∧
    prob (fun a => ¬ hit 23 53 a ∧ ¬ hit 89 53 a) <
      (1 - prob (hit 23 53)) * (1 - prob (hit 89 53)) := by
  simp only [prob, card_hit_23, card_hit_89, card_hit_both, card_neither]
  norm_num

end Erdos10.E2.FKG

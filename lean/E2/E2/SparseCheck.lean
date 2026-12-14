import Mathlib

/-!
# Kernel checks for `Sparse.lean` (Theorem 5.8): binary exponentiation `pm`, the base-3 Fermat test
on `2^L − 1`, and `check L` for every `3 ≤ L ≤ 6000` (12 chunks, `decide +kernel`, about 12 min).
-/
namespace Erdos10.E2.Sparse


/-- `pm b m n e = b^e % m` for `e < 2^n` (binary exponentiation, kernel-reducible). -/
def pm (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | n + 1, e =>
    let r := pm b m n (e / 2)
    if e % 2 = 1 then r * r % m * b % m else r * r % m

theorem pm_spec (b m : ℕ) : ∀ n e, e < 2 ^ n → pm b m n e = b ^ e % m := by
  intro n
  induction n with
  | zero => intro e he; simp at he; subst he; simp [pm]
  | succ n ih =>
    intro e he
    have h2 : e / 2 < 2 ^ n := by rw [pow_succ] at he; omega
    simp only [pm, ih (e / 2) h2]
    have hsq : b ^ (e / 2) % m * (b ^ (e / 2) % m) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.mul_mod, pow_mul', sq]
    rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
    · have : e = 2 * (e / 2) := by omega
      rw [if_neg (by omega), hsq, ← this]
    · have : e = 2 * (e / 2) + 1 := by omega
      rw [if_pos h1, hsq, Nat.mod_mul_mod, ← pow_succ, ← this]

/-- Base-3 Fermat test on `2^L − 1` fails. -/
def fermat3 (L : ℕ) : Bool := pm 3 (2 ^ L - 1) (L + 1) (2 ^ L - 2) != 1

theorem not_prime_of_fermat3 (L : ℕ) (hL : 3 ≤ L) (h : fermat3 L = true) : ¬ (2 ^ L - 1).Prime := by
  intro hp
  set q := 2 ^ L - 1 with hq
  have h8 : 8 ≤ 2 ^ L := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have hq7 : 7 ≤ q := by omega
  have hlt : 2 ^ L - 2 < 2 ^ (L + 1) := by rw [pow_succ]; omega
  have hpm := pm_spec 3 q (L + 1) (2 ^ L - 2) hlt
  unfold fermat3 at h
  rw [hpm] at h
  have : Fact q.Prime := ⟨hp⟩
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro h0
    have : (q : ℕ) ∣ 3 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast h0)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hf := ZMod.pow_card_sub_one_eq_one h3
  have hq1 : q - 1 = 2 ^ L - 2 := by omega
  rw [hq1] at hf
  have : ((3 ^ (2 ^ L - 2) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by push_cast; exact hf
  rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < q)] at this
  simp [this] at h

/-- The 19 Mersenne prime exponents in `[3, 6000]`. -/
def S19 : List ℕ := [3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279, 2203, 2281, 3217, 4253, 4423]

/-- Every `L` is a Mersenne prime exponent, or has a factor `2 ≤ f < 78` (`f < L`), or the base-3
Fermat test on `2^L − 1` fails. -/
def check (L : ℕ) : Bool :=
  S19.elem L || (List.range 78).any (fun f => 2 ≤ f && f < L && L % f == 0) || fermat3 L

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_0 : ∀ L ∈ List.range' 3 500, check L = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_1 : ∀ L ∈ List.range' 503 500, check L = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_2 : ∀ L ∈ List.range' 1003 500, check L = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_3 : ∀ L ∈ List.range' 1503 500, check L = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_4 : ∀ L ∈ List.range' 2003 500, check L = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_5 : ∀ L ∈ List.range' 2503 500, check L = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_6 : ∀ L ∈ List.range' 3003 500, check L = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_7 : ∀ L ∈ List.range' 3503 500, check L = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_8 : ∀ L ∈ List.range' 4003 500, check L = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_9 : ∀ L ∈ List.range' 4503 500, check L = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_10 : ∀ L ∈ List.range' 5003 500, check L = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_11 : ∀ L ∈ List.range' 5503 498, check L = true := by decide +kernel

end Erdos10.E2.Sparse

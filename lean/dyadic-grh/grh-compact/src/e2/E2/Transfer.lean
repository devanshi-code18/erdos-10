import Mathlib
import E2.Weight

/-!
# Paper v22, Proposition 10.39 `prop:barriers-transfer` (transference from one cylinder per length)

A cylinder of `m`-bit integers with assigned bits `F` (positions below `m − 1`, besides the
leading one) and values `c`: `{u : 2^{m−1} ≤ u < 2^m, testBit u i = c i for i ∈ F}`.
* `transfer`: every `(m+1)`-bit `n` is `u + s` with `u` in the cylinder and `wt s ≤ |F| + 1`.
* `transfer_budget`: if all large members of the cylinders `C_m` have budget `K` and
  `|F_m| ≤ t`, then all large integers have budget `K + t + 1`.
Kernel proofs.
-/
namespace Erdos10.E2.Transfer

open Erdos10.E2.Weight Finset

/-- Membership in the cylinder `(m, F, c)`. -/
def InCyl (m : ℕ) (F : Finset ℕ) (c : ℕ → Bool) (u : ℕ) : Prop :=
  2 ^ (m - 1) ≤ u ∧ u < 2 ^ m ∧ ∀ i ∈ F, u.testBit i = c i

theorem testBit_sub_pow_lt (x a i : ℕ) (hx : 2 ^ a ≤ x) (hi : i < a) :
    (x - 2 ^ a).testBit i = x.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hsplit : 2 ^ a = 2 ^ i * 2 ^ (a - i) := by rw [← pow_add]; congr 1; omega
  have hdiv : (x - 2 ^ a) / 2 ^ i = x / 2 ^ i - 2 ^ (a - i) := by
    rw [hsplit, Nat.sub_mul_div]
  have hge : 2 ^ (a - i) ≤ x / 2 ^ i := by
    rw [Nat.le_div_iff_mul_le (by positivity), mul_comm, ← hsplit]; exact hx
  have heven : 2 ^ (a - i) % 2 = 0 := by
    obtain ⟨d, hd⟩ : ∃ d, a - i = d + 1 := ⟨a - i - 1, by omega⟩
    rw [hd, pow_succ]; simp
  rw [hdiv]
  congr 1
  apply propext
  omega

theorem testBit_sub_pow_self (x a : ℕ) (hx : 2 ^ a ≤ x) :
    (x - 2 ^ a).testBit a = !x.testBit a := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : (x - 2 ^ a) / 2 ^ a = x / 2 ^ a - 1 := by
    have := Nat.sub_mul_div x (2 ^ a) 1
    simpa using this
  have hge : 1 ≤ x / 2 ^ a := (Nat.one_le_div_iff (by positivity)).mpr hx
  rw [hdiv]
  by_cases h : x / 2 ^ a % 2 = 1
  · simp [h]; omega
  · simp [h]; omega

/-- Correcting the assigned bits by subtracting a subset of their powers (processing upwards). -/
theorem adjust (c : ℕ → Bool) (F : Finset ℕ) :
    ∀ v, ∑ i ∈ F, 2 ^ i ≤ v → ∃ S ⊆ F,
      (∀ i ∈ F, (v - ∑ j ∈ S, 2 ^ j).testBit i = c i) := by
  induction F using Finset.induction_on_max with
  | empty => intro v _; exact ⟨∅, by simp, by simp⟩
  | insert a s hlt ih =>
    intro v hv
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.sum_insert ha] at hv
    obtain ⟨S, hS, hbits⟩ := ih v (le_trans (Nat.le_add_left _ _) hv)
    have hSle : ∑ j ∈ S, 2 ^ j ≤ ∑ j ∈ s, 2 ^ j := Finset.sum_le_sum_of_subset hS
    set v' := v - ∑ j ∈ S, 2 ^ j with hv'
    have hroom : 2 ^ a ≤ v' := by omega
    have haS : a ∉ S := fun h => ha (hS h)
    by_cases hok : v'.testBit a = c a
    · refine ⟨S, hS.trans (Finset.subset_insert _ _), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hok
      · exact hbits i hi
    · refine ⟨insert a S, Finset.insert_subset_insert _ hS, ?_⟩
      have hsum : v - ∑ j ∈ insert a S, 2 ^ j = v' - 2 ^ a := by
        rw [Finset.sum_insert haS, hv']; omega
      intro i hi
      rw [hsum]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [testBit_sub_pow_self v' i hroom]
        cases h : v'.testBit i <;> cases h' : c i <;> simp_all
      · rw [testBit_sub_pow_lt v' a i hroom (hlt i hi)]
        exact hbits i hi

theorem wt_sum_pow_le (S : Finset ℕ) : wt (∑ j ∈ S, 2 ^ j) ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := wt_add_le (2 ^ a) (∑ j ∈ S, 2 ^ j)
    rw [wt_two_pow] at this
    omega

theorem sum_pow_lt (m : ℕ) (F : Finset ℕ) (hF : ∀ i ∈ F, i < m - 1) :
    ∑ i ∈ F, 2 ^ i < 2 ^ (m - 1) := by
  calc ∑ i ∈ F, 2 ^ i ≤ ∑ i ∈ range (m - 1), 2 ^ i :=
        Finset.sum_le_sum_of_subset (fun i hi => Finset.mem_range.mpr (hF i hi))
    _ < 2 ^ (m - 1) := by
        have := Nat.geomSum_eq (le_refl 2) (m - 1)
        rw [this]; simp

/-- **Proposition 10.39.** Every `(m+1)`-bit `n` is `u + s` with `u` in the cylinder
`(m, F, c)` and `wt s ≤ |F| + 1`. -/
theorem transfer (m : ℕ) (hm : 1 ≤ m) (F : Finset ℕ) (c : ℕ → Bool) (hF : ∀ i ∈ F, i < m - 1)
    (n : ℕ) (hn1 : 2 ^ m ≤ n) (hn2 : n < 2 ^ (m + 1)) :
    ∃ u s, InCyl m F c u ∧ n = u + s ∧ wt s ≤ F.card + 1 := by
  set P := 2 ^ (m - 1) with hP
  have hPm : 2 ^ m = 2 * P := by rw [hP, ← pow_succ']; congr 1; omega
  have hPm1 : 2 ^ (m + 1) = 4 * P := by rw [pow_succ, hPm]; ring
  have hsumF := sum_pow_lt m F hF
  obtain ⟨S, hS, hbits⟩ := adjust c F n (by omega)
  set s' := ∑ j ∈ S, 2 ^ j with hs'
  have hs'le : s' < P := lt_of_le_of_lt (Finset.sum_le_sum_of_subset hS) hsumF
  set v := n - s' with hv
  have hPpos : 0 < P := by positivity
  have hvlo : P ≤ v := by omega
  have hvhi : v < 4 * P := by omega
  set A := v / P with hA
  set b := v % P with hb
  have hA1 : 1 ≤ A := (Nat.one_le_div_iff hPpos).mpr hvlo
  have hA3 : A ≤ 3 := by
    have : v / P < 4 := (Nat.div_lt_iff_lt_mul hPpos).mpr (by linarith)
    omega
  have hblt : b < P := Nat.mod_lt _ hPpos
  have hvAb : v = A * P + b := by rw [hA, hb, mul_comm]; exact (Nat.div_add_mod v P).symm
  have hAP : (A - 1) * P + P = A * P := by
    obtain ⟨A', hA'⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
    rw [hA', Nat.add_sub_cancel]; ring
  refine ⟨P + b, s' + (A - 1) * P, ⟨le_self_add, by omega, ?_⟩, by omega, ?_⟩
  · intro i hi
    have hi' : i < m - 1 := hF i hi
    have h1 : (P + b).testBit i = ((P + b) % 2 ^ (m - 1)).testBit i := by
      rw [Nat.testBit_mod_two_pow]; simp [hi']
    have h2 : (P + b) % 2 ^ (m - 1) = v % 2 ^ (m - 1) := by
      rw [← hP, Nat.add_mod_left, Nat.mod_eq_of_lt hblt]
    have h3 : (v % 2 ^ (m - 1)).testBit i = v.testBit i := by
      rw [Nat.testBit_mod_two_pow]; simp [hi']
    rw [h1, h2, h3]
    exact hbits i hi
  · have h1 := wt_add_le s' ((A - 1) * P)
    have h2 : wt s' ≤ F.card := (wt_sum_pow_le S).trans (Finset.card_le_card hS)
    have h3 : wt ((A - 1) * P) ≤ 1 := by
      interval_cases A
      · simp
      · simp [hP, wt_two_pow]
      · rw [show (3 - 1) * P = 2 ^ m by omega, wt_two_pow]
    omega

/-- **Proposition 10.39, consequence.** Suppose for each `m ≥ 1` a cylinder `(m, F m, c m)` with
`|F m| ≤ t` assigned bits below `m − 1`, and suppose every member `u ≥ U` of every cylinder has
budget `K`. Then every integer `n ≥ 4U + 4` has budget `K + t + 1`. -/
theorem transfer_budget (F : ℕ → Finset ℕ) (c : ℕ → ℕ → Bool) (t K U : ℕ)
    (hF : ∀ m, ∀ i ∈ F m, i < m - 1) (ht : ∀ m, (F m).card ≤ t)
    (hK : ∀ m u, 1 ≤ m → InCyl m (F m) (c m) u → U ≤ u → R K u) :
    ∀ n, 4 * U + 4 ≤ n → R (K + t + 1) n := by
  intro n hn
  set m := Nat.log 2 n with hm
  have hn0 : n ≠ 0 := by omega
  have hlo : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn0
  have hhi : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hm1 : 1 ≤ m := by
    by_contra h
    push Not at h
    have : m = 0 := by omega
    rw [this] at hhi; omega
  obtain ⟨u, s, hu, hns, hws⟩ := transfer m hm1 (F m) (c m) (hF m) n hlo hhi
  have hUu : U ≤ u := by
    have h1 : 2 ^ (m - 1) ≤ u := hu.1
    have h2 : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
      rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
    omega
  obtain ⟨p, hp, hpr, hw⟩ := hK m u hm1 hu hUu
  refine ⟨p, by omega, hpr, ?_⟩
  have h := wt_add_le (u - p) s
  have heq : n - p = u - p + s := by omega
  rw [heq]
  have := ht m
  omega

end Erdos10.E2.Transfer

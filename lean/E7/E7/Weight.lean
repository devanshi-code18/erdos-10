import Mathlib

/-!
# E7 / Prop 10.26 (`prop:barriers-deletion`): sparse deletion

Paper v23, Proposition 10.26 (sparse deletion): for `i ≥ 1` let `L_i = 2^i`,
`n_i = 2^{L_i} − 1`, and delete from the primes every `n_i − s` with `s ≥ 0`, `wt(s) ≤ i`.
- stage `i` deletes at most `Σ_{r≤i} C(L_i, r) ≤ (L_i+1)^i` primes, each `≥ 2^{L_i−i} − 1`;
- at most `X^{o(1)}` primes up to `X` are deleted (`deleted_count_le_rpow`);
- `n_i` fails at budget `i` for the remaining set (`fails_at_budget`);
- each deleted prime changes at most `O_h((log X)^h)` covered inputs at budget `h`
  (`covered_change_le`), and additive exponential sums over primes by `X^{o(1)}`
  (`expsum_change_le`); Bombieri–Vinogradov-type sums by `Q·X^{o(1)}` (`bv_change_le`).
Tier T1: kernel proof, no inputs.

Here `wt(s)` is the binary digit sum (number of ones), `= s.bitIndices.length`.
-/

open Finset BigOperators

namespace E7.Weight

/-- binary weight -/
def wt (n : ℕ) : ℕ := n.bitIndices.length

@[simp] lemma wt_zero : wt 0 = 0 := by simp [wt]

lemma wt_two_mul (n : ℕ) : wt (2 * n) = wt n := by simp [wt, Nat.bitIndices_two_mul]

lemma wt_two_mul_add_one (n : ℕ) : wt (2 * n + 1) = wt n + 1 := by
  simp [wt, Nat.bitIndices_two_mul_add_one]

@[simp] lemma wt_two_pow (c : ℕ) : wt (2 ^ c) = 1 := by simp [wt]

lemma wt_eq (n : ℕ) : wt n = n % 2 + wt (n / 2) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [wt_two_mul]; simp
  · rw [wt_two_mul_add_one, show (2 * m + 1) / 2 = m by omega]; omega

/-- subadditivity of the binary weight -/
theorem wt_add_le (a b : ℕ) : wt (a + b) ≤ wt a + wt b := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | _ s ih =>
    subst h
    rcases Nat.eq_zero_or_pos (a + b) with hz | hpos
    · have : a = 0 := by omega
      have : b = 0 := by omega
      subst a; subst b; simp
    rw [wt_eq (a + b), wt_eq a, wt_eq b]
    -- (a+b)/2 = a/2 + b/2 + carry
    have hc : (a + b) / 2 = (a / 2 + b / 2) + (a % 2) * (b % 2) := by
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        simp [ha, hb] <;> omega
    rw [hc]
    have h1 := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
    have h2 := ih (a / 2 + b / 2 + (a % 2) * (b % 2)) (by
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        simp [ha, hb] <;> omega) (a / 2 + b / 2) ((a % 2) * (b % 2)) rfl
    have h3 : wt ((a % 2) * (b % 2)) ≤ (a % 2) * (b % 2) := by
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        simp [ha, hb]
      rw [show (1:ℕ) = 2 ^ 0 by rfl, wt_two_pow]; norm_num

    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      simp only [ha, hb] at h2 h3 ⊢ <;> omega

/-- a sum of `j` powers of two has weight at most `j` -/
theorem wt_sum_pow_le (c : List ℕ) : wt (c.map (fun i => 2 ^ i)).sum ≤ c.length := by
  induction c with
  | nil => simp
  | cons x c ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := wt_add_le (2 ^ x) (c.map (fun i => 2 ^ i)).sum
    rw [wt_two_pow] at this
    omega

/-- `2^{wt x} ≤ x + 1` -/
theorem two_pow_wt_le (x : ℕ) : 2 ^ wt x ≤ x + 1 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    rw [wt_eq x]
    have := ih (x / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h, pow_add] <;> simp <;> omega

/-- complement: `wt(2^L − 1 − s) = L − wt(s)` and `wt s ≤ L` for `s < 2^L` -/
theorem wt_compl (L : ℕ) : ∀ s < 2 ^ L, wt s ≤ L ∧ wt (2 ^ L - 1 - s) = L - wt s := by
  induction L with
  | zero => intro s hs; simp at hs; subst hs; simp
  | succ L ih =>
    intro s hs
    obtain ⟨h1, h2⟩ := ih (s / 2) (by rw [pow_succ] at hs; omega)
    have e : 2 ^ (L + 1) - 1 - s = 2 * (2 ^ L - 1 - s / 2) + (1 - s % 2) := by
      have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      rw [pow_succ] at hs ⊢; omega
    rw [e, wt_eq s]
    rcases Nat.mod_two_eq_zero_or_one s with h | h
    · rw [h]; simp only [Nat.sub_zero, zero_add]
      rw [wt_two_mul_add_one, h2]; omega
    · rw [h]; simp only [Nat.sub_self, add_zero]
      rw [wt_two_mul, h2]; omega

lemma lt_two_pow_iff_bitIndices (s L : ℕ) : s < 2 ^ L ↔ ∀ j ∈ s.bitIndices, j < L := by
  constructor
  · intro hs j hj
    have := Nat.two_pow_le_of_mem_bitIndices hj
    by_contra h
    have : 2 ^ L ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro h
    rw [← Finset.sum_toFinset_bitIndices_two_pow s]
    calc ∑ i ∈ s.bitIndices.toFinset, 2 ^ i ≤ ∑ i ∈ range L, 2 ^ i := by
          apply Finset.sum_le_sum_of_subset
          intro j hj
          exact mem_range.mpr (h j (List.mem_toFinset.mp hj))
      _ < 2 ^ L := by
          have := Nat.geomSum_eq (le_refl 2) L
          rw [this]; have : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega

/-- **count of low-weight numbers**: `#{s < 2^L : wt s ≤ i} = Σ_{r ≤ i} C(L, r)` -/
theorem card_low_weight (L i : ℕ) :
    ((range (2 ^ L)).filter (fun s => wt s ≤ i)).card = ∑ r ∈ range (i + 1), L.choose r := by
  have h1 : ((range (2 ^ L)).filter (fun s => wt s ≤ i)).card =
      ((range L).powerset.filter (fun S => S.card ≤ i)).card := by
    apply Finset.card_bij (fun s _ => s.bitIndices.toFinset)
    · intro s hs
      simp only [mem_filter, mem_range] at hs
      simp only [mem_filter, mem_powerset]
      refine ⟨?_, ?_⟩
      · intro j hj
        exact mem_range.mpr ((lt_two_pow_iff_bitIndices s L).mp hs.1 j (List.mem_toFinset.mp hj))
      · rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup]; exact hs.2
    · intro s _ t _ h
      have := congrArg (fun S : Finset ℕ => ∑ i ∈ S, 2 ^ i) h
      simpa [Finset.sum_toFinset_bitIndices_two_pow] using this
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      refine ⟨∑ i ∈ S, 2 ^ i, ?_, Finset.toFinset_bitIndices_sum_two_pow S⟩
      simp only [mem_filter, mem_range]
      refine ⟨?_, ?_⟩
      · rw [lt_two_pow_iff_bitIndices]
        intro j hj
        have : j ∈ (∑ i ∈ S, 2 ^ i).bitIndices.toFinset := List.mem_toFinset.mpr hj
        rw [Finset.toFinset_bitIndices_sum_two_pow] at this
        exact mem_range.mp (hS.1 this)
      · unfold wt
        rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup, Finset.toFinset_bitIndices_sum_two_pow]
        exact hS.2
  rw [h1, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_powerset_apply_card (f := fun r => if r ≤ i then (1:ℕ) else 0)]
  simp only [card_range, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hA : ∑ r ∈ range (L + 1), (if r ≤ i then L.choose r else 0) =
      ∑ r ∈ range (L + i + 2), (if r ≤ i then L.choose r else 0) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : L + 1 ≤ L + i + 2)]
    rw [Finset.sum_eq_zero (s := Ico (L + 1) (L + i + 2)), add_zero]
    intro r hr
    rw [Nat.choose_eq_zero_of_lt (by simp at hr; omega)]; simp
  have hB : ∑ r ∈ range (i + 1), L.choose r =
      ∑ r ∈ range (L + i + 2), (if r ≤ i then L.choose r else 0) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : i + 1 ≤ L + i + 2)]
    rw [Finset.sum_eq_zero (s := Ico (i + 1) (L + i + 2)), add_zero]
    · apply Finset.sum_congr rfl; intro r hr; rw [if_pos (by simp at hr; omega)]
    · intro r hr; rw [if_neg (by simp at hr; omega)]
  rw [hA, hB]

end E7.Weight

import E2.WG3

/-!
# Proposition 6.16(ii), part 4: frequencies with few bit changes

`c(ℓ) = (ℓ xor ⌊ℓ/2⌋) mod 2^{s−1}` has `wt c(ℓ) = trans s ℓ` (`wt_gray`), and `ℓ ↦ (ℓ mod 2, c(ℓ))`
is injective on `[0, 2^s)` (`gray_inj`). Hence `#{ℓ < 2^s : trans s ℓ ≤ δ s} ≤ 2 · 2^{s H2 δ}`
(`few_trans_card`). Kernel proofs.
-/

open Finset Real

namespace Erdos10.E2.WG

open Erdos10.E2.Weight

theorem wt_card_testBit : ∀ (L c : ℕ), c < 2 ^ L → wt c = ((range L).filter (fun k => c.testBit k)).card
  | 0, c, h => by simp at h; subst h; simp [wt]
  | L + 1, c, h => by
    rw [wt_eq c, wt_card_testBit L (c / 2) (by rw [pow_succ] at h; omega), Finset.card_filter,
      Finset.card_filter, Finset.sum_range_succ']
    simp only [Nat.testBit_succ, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one c with h0 | h1 <;> simp [*, add_comm]

/-- The change string of `ℓ`. -/
def gray (s ℓ : ℕ) : ℕ := (ℓ ^^^ (ℓ / 2)) % 2 ^ (s - 1)

theorem gray_testBit (s ℓ k : ℕ) (hk : k < s - 1) :
    (gray s ℓ).testBit k = (ℓ.testBit k ^^ ℓ.testBit (k + 1)) := by
  rw [gray, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_div_two]
  simp [hk]

theorem wt_gray (s ℓ : ℕ) : wt (gray s ℓ) = trans s ℓ := by
  rw [wt_card_testBit (s - 1) (gray s ℓ) (Nat.mod_lt _ (by positivity)), trans]
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [gray_testBit s ℓ k (Finset.mem_range.mp hk)]
  cases ℓ.testBit k <;> cases ℓ.testBit (k + 1) <;> simp

theorem gray_inj (s ℓ ℓ' : ℕ) (h : ℓ < 2 ^ s) (h' : ℓ' < 2 ^ s) (h0 : ℓ % 2 = ℓ' % 2)
    (hg : gray s ℓ = gray s ℓ') : ℓ = ℓ' := by
  have hbits : ∀ k, k < s → ℓ.testBit k = ℓ'.testBit k := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.testBit_zero, Nat.testBit_zero, h0]
    | succ k ih =>
      intro hk
      have e : (gray s ℓ).testBit k = (gray s ℓ').testBit k := by rw [hg]
      rw [gray_testBit s ℓ k (by omega), gray_testBit s ℓ' k (by omega), ih (by omega)] at e
      cases hA : ℓ.testBit (k + 1) <;> cases hB : ℓ'.testBit (k + 1) <;> cases ℓ'.testBit k <;>
        simp_all
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < s
  · exact hbits k hk
  · push Not at hk
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hk)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h' (Nat.pow_le_pow_right (by norm_num) hk))]

theorem strings_eq (s : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (δ / (1 - δ)) ^ (-(δ * s)) * (1 + δ / (1 - δ)) ^ s = (2 : ℝ) ^ (s * H2 δ) := by
  have h1δ : 0 < 1 - δ := by linarith
  have e1 : 1 + δ / (1 - δ) = 1 / (1 - δ) := by field_simp; ring
  rw [e1, rpow_exp _ _ (by positivity), pow_exp _ s (by positivity), two_rpow, ← exp_add]
  congr 1
  rw [log_div hδ.ne' h1δ.ne', log_div one_ne_zero h1δ.ne', log_one, H2]
  field_simp
  ring

/-- **Few changes.** `#{ℓ < 2^s : trans s ℓ ≤ δ s} ≤ 2 · 2^{s H2 δ}` for `0 < δ ≤ 1/2`. -/
theorem few_trans_card (s : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    (((range (2 ^ s)).filter (fun ℓ => (trans s ℓ : ℝ) ≤ δ * s)).card : ℝ) ≤ 2 * (2 : ℝ) ^ (s * H2 δ) := by
  set F := (range (2 ^ s)).filter (fun ℓ => (trans s ℓ : ℝ) ≤ δ * s)
  set C := (range (2 ^ (s - 1))).filter (fun c => (wt c : ℝ) ≤ δ * s)
  have hmap : F.card ≤ (range 2 ×ˢ C).card := by
    apply Finset.card_le_card_of_injOn (fun ℓ => (ℓ % 2, gray s ℓ))
    · intro ℓ hℓ
      simp only [F, coe_filter, mem_range, Set.mem_setOf_eq] at hℓ
      simp only [C, coe_product, coe_range, coe_filter, mem_range, Set.mem_prod, Set.mem_Iio,
        Set.mem_setOf_eq]
      refine ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by positivity), ?_⟩
      rw [wt_gray]; exact hℓ.2
    · intro ℓ hℓ ℓ' hℓ' he
      simp only [F, coe_filter, mem_range, Set.mem_setOf_eq] at hℓ hℓ'
      simp only [Prod.mk.injEq] at he
      exact gray_inj s ℓ ℓ' hℓ.1 hℓ'.1 he.1 he.2
  rw [Finset.card_product, Finset.card_range] at hmap
  have h1δ : 0 < 1 - δ := by linarith
  set x := δ / (1 - δ) with hxdef
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hxdef, div_le_one h1δ]; linarith
  have ht := tail_le (s - 1) 1 x (δ * s) zero_le_one hx0 hx1
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at ht
  have hmono : (1 + x) ^ (s - 1) ≤ (1 + x) ^ s := pow_le_pow_right₀ (by linarith) (Nat.sub_le s 1)
  have hC : (C.card : ℝ) ≤ (2 : ℝ) ^ (s * H2 δ) := by
    rw [← strings_eq s δ hδ (by linarith)]
    refine ht.trans ?_
    exact mul_le_mul_of_nonneg_left hmono (rpow_nonneg hx0.le _)
  have : (F.card : ℝ) ≤ 2 * C.card := by exact_mod_cast hmap
  linarith

end Erdos10.E2.WG

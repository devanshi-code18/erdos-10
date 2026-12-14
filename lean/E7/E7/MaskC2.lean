import E7.MaskC1

/-!
# E7 / masked primes (c), part 2: the scale, counting lemmas, and `M ⊆ E_k`

* `jX k x`: the largest `j ≤ x` with `N_{k,j} ≤ x`; `scale_facts`: for large `x`, `j ≥ 128(k+1)`,
  `N ≤ x < 2^{k+3} N`, `r ≥ k + 2`, `L ≥ k + 3`;
* `Mset ω k x`: the masked set `M = ⋃_c (c + B_{r−k}) ∩ I` (inner-ball points of the top interval `I`);
  `Mset_sub_Eset`: `M ⊆ E_k^{𝒫'}(x)`;
* `class_count`: `|#{n ∈ [A, B) : n ≡ a (q)} − (B − A)/q| ≤ 2`;
* `sum_inv_sqrt`: `Σ_{q ≤ Q} q^{−1/2} ≤ 2 √Q`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace E7.Mask

/-- the scale index at `x` -/
noncomputable def jX (k x : ℕ) : ℕ := Nat.findGreatest (fun j => Nm (k, j) ≤ x) x

/-- the masked set at scale `x`: inner points (radius `r − k`) of the top interval -/
noncomputable def Mset (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) (k x : ℕ) : Finset ℕ := by
  classical
  exact (Itop (k, jX k x)).filter (fun n => innerR (k, jX k x) (rm (k, jX k x) - k) (ω (k, jX k x)) n)

lemma rm_ge2 (k j : ℕ) (hj : j1 k ≤ j) : k + 2 < rm (k, j) ∧ k + 3 ≤ Lm (k, j) := by
  have hL := Lm_ge k j
  have hL' : 64 * (2 * k + 4) ≤ Lm (k, j) := by unfold j1 at hj; nlinarith
  have hR : 2 * k + 4 ≤ Lm (k, j) / 64 := by omega
  have := rad_gt (Nm (k, j)) (Lm (k, j)) (by omega)
  unfold rm; constructor <;> omega

/-- the scale at `x` -/
theorem scale_facts (k : ℕ) : ∀ᶠ x : ℕ in atTop,
    j1 k ≤ jX k x ∧ Nm (k, jX k x) ≤ x ∧ x < Nm (k, jX k x) * 2 ^ (k + 3) ∧
      k + 2 < rm (k, jX k x) ∧ k + 3 ≤ Lm (k, jX k x) := by
  filter_upwards [eventually_ge_atTop (Nm (k, j1 k))] with x hx
  classical
  have hi0 : j1 k ≤ x := le_trans (Nm_ge k _).le hx
  have hle : j1 k ≤ jX k x := Nat.le_findGreatest hi0 hx
  have hspec : Nm (k, jX k x) ≤ x := Nat.findGreatest_spec (P := fun i => Nm (k, i) ≤ x) hi0 hx
  have hnext : x < Nm (k, jX k x + 1) := by
    by_cases h : jX k x + 1 ≤ x
    · have := Nat.findGreatest_is_greatest (P := fun i => Nm (k, i) ≤ x) (Nat.lt_succ_self _) h
      push_neg at this; exact this
    · push_neg at h; exact lt_trans (by unfold jX at h ⊢; omega) (Nm_ge k _)
  rw [Nm_succ] at hnext
  obtain ⟨h1, h2⟩ := rm_ge2 k _ hle
  exact ⟨hle, hspec, hnext, h1, h2⟩

/-- **the masked set consists of exceptions** -/
theorem Mset_sub_Eset (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) (k x : ℕ) (hk : 1 ≤ k)
    (hj : 1 ≤ jX k x) (hN : Nm (k, jX k x) ≤ x) (hr : k ≤ rm (k, jX k x)) (hL : k + 3 ≤ Lm (k, jX k x)) :
    Mset ω k x ⊆ Eset (Psurv ω) k x := by
  classical
  intro n hn
  unfold Mset at hn
  rw [mem_filter, Itop, mem_Ico] at hn
  obtain ⟨⟨hn1, hn2⟩, c, hc, hB⟩ := hn
  simp only at hn1
  have hN8 : 8 ≤ Nm (k, jX k x) := by
    unfold Nm; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ Lm (k, jX k x) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdiv : Nm (k, jX k x) / 2 ^ (k + 2) ≤ Nm (k, jX k x) / 4 := Nat.div_le_div_left
    (by calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num)
  have hq : Nm (k, jX k x) / 4 * 4 ≤ Nm (k, jX k x) := Nat.div_mul_le_self _ _
  unfold Eset
  rw [mem_filter, mem_Icc]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rintro ⟨p, ⟨hp, hpd⟩, hpn, hw⟩
  apply hpd
  have hex := exception_of_inner (Lm (k, jX k x)) k (rm (k, jX k x)) n (n - p) c hL hr hn1 hn2 hB (Nat.sub_le _ _) hw
  rw [Nat.sub_sub_self hpn] at hex
  exact ⟨(k, jX k x), ⟨hk, hj, hex.1, hex.2.1⟩, c, hc, hex.2.2⟩

/-- the number of `n ∈ [A, B)` in a class mod `q` -/
theorem class_count (q A B a : ℕ) (hq : 0 < q) (hAB : A ≤ B) :
    |(((Ico A B).filter (fun n => n % q = a % q)).card : ℝ) - ((B : ℝ) - A) / q| ≤ 2 := by
  classical
  have hsplit : ((range B).filter (fun n => n % q = a % q)).card =
      ((range A).filter (fun n => n % q = a % q)).card + ((Ico A B).filter (fun n => n % q = a % q)).card := by
    rw [← card_union_of_disjoint]
    · congr 1; rw [← filter_union, range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (Nat.zero_le _) hAB]
    · rw [disjoint_left]; intro n h1 h2
      simp only [mem_filter, mem_range, mem_Ico] at h1 h2; omega
  have hcB := Nat.count_modEq_card (b := B) hq a
  have hcA := Nat.count_modEq_card (b := A) hq a
  rw [Nat.count_eq_card_filter_range] at hcB hcA
  have e1 : ((range B).filter (fun n => n ≡ a [MOD q])) = (range B).filter (fun n => n % q = a % q) := rfl
  have e2 : ((range A).filter (fun n => n ≡ a [MOD q])) = (range A).filter (fun n => n % q = a % q) := rfl
  rw [e1] at hcB; rw [e2] at hcA
  have hc : (((Ico A B).filter (fun n => n % q = a % q)).card : ℝ) =
      ((B / q : ℕ) : ℝ) + (if a % q < B % q then 1 else 0) - (((A / q : ℕ) : ℝ) + (if a % q < A % q then 1 else 0)) := by
    have := congrArg (Nat.cast (R := ℝ)) hsplit
    rw [hcB, hcA] at this; push_cast at this ⊢; linarith
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hdB1 : ((B / q : ℕ) : ℝ) ≤ (B : ℝ) / q := Nat.cast_div_le
  have hdA1 : ((A / q : ℕ) : ℝ) ≤ (A : ℝ) / q := Nat.cast_div_le
  have hdB2 : (B : ℝ) / q < ((B / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hqr]
    have := Nat.lt_div_mul_add (a := B) hq
    have : (B : ℝ) < ((B / q : ℕ) : ℝ) * q + q := by exact_mod_cast this
    linarith
  have hdA2 : (A : ℝ) / q < ((A / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hqr]
    have := Nat.lt_div_mul_add (a := A) hq
    have : (A : ℝ) < ((A / q : ℕ) : ℝ) * q + q := by exact_mod_cast this
    linarith
  have hsub : ((B : ℝ) - A) / q = (B : ℝ) / q - (A : ℝ) / q := sub_div _ _ _
  rw [hc, hsub, abs_le]
  constructor <;> split_ifs <;> linarith

/-- `Σ_{q ≤ Q} q^{−1/2} ≤ 2√Q` -/
theorem sum_inv_sqrt (Q : ℕ) : ∑ q ∈ Icc 1 Q, 1 / Real.sqrt q ≤ 2 * Real.sqrt Q := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : 1 / Real.sqrt ((Q + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((Q + 1 : ℕ) : ℝ) - 2 * Real.sqrt Q := by
      have hQ1 : (0 : ℝ) < Real.sqrt ((Q + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hs : Real.sqrt ((Q + 1 : ℕ) : ℝ) ^ 2 = Q + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hs' : Real.sqrt (Q : ℝ) ^ 2 = Q := Real.sq_sqrt (by positivity)
      have hs0 : 0 ≤ Real.sqrt (Q : ℝ) := Real.sqrt_nonneg _
      have hprod : Real.sqrt (Q : ℝ) * Real.sqrt ((Q + 1 : ℕ) : ℝ) ≤ Q + 1 / 2 := by
        nlinarith [sq_nonneg (Real.sqrt (Q : ℝ) - Real.sqrt ((Q + 1 : ℕ) : ℝ))]
      rw [div_le_iff₀ hQ1]
      nlinarith
    linarith

end E7.Mask

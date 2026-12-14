import E3.NCKDefs

/-!
# NC_K: pointwise inequalities and the box-sum expansion
-/

namespace E3

open Finset Real

variable {K : ℕ}

lemma hitI_nonneg (q : ℕ) (t : ℕ → ℕ) (a : Fin K → ℕ) : 0 ≤ hitI q t a := by
  unfold hitI; split_ifs <;> norm_num

lemma hitI_le_one (q : ℕ) (t : ℕ → ℕ) (a : Fin K → ℕ) : hitI q t a ≤ 1 := by
  unfold hitI; split_ifs <;> norm_num

lemma avoidI_nonneg (P : Finset ℕ) (t : ℕ → ℕ) (a : Fin K → ℕ) : 0 ≤ avoidI P t a :=
  Finset.prod_nonneg (fun q _ => by linarith [hitI_le_one q t a])

lemma avoidI_le_one (P : Finset ℕ) (t : ℕ → ℕ) (a : Fin K → ℕ) : avoidI P t a ≤ 1 :=
  Finset.prod_le_one₀ (fun q _ => by linarith [hitI_le_one q t a])
    (fun q _ => by linarith [hitI_nonneg q t a])

lemma xS_nonneg (S : Finset ℕ) (t : ℕ → ℕ) (a : Fin K → ℕ) : 0 ≤ xS S t a :=
  Finset.prod_nonneg (fun q _ => hitI_nonneg q t a)

lemma avoidI_eq_ite (P : Finset ℕ) (t : ℕ → ℕ) (a : Fin K → ℕ) :
    avoidI P t a = if avoid P t a then 1 else 0 := by
  unfold avoidI avoid
  induction P using Finset.induction_on with
  | empty => simp
  | insert q P hq ih =>
    rw [Finset.prod_insert hq, ih]
    unfold hitI hit
    by_cases h1 : (∑ i, 2 ^ a i) % q = t q % q
    · rw [if_pos h1]
      have : ¬ ∀ q' ∈ insert q P, (∑ i, 2 ^ a i) % q' ≠ t q' % q' :=
        fun h => h q (Finset.mem_insert_self _ _) h1
      rw [if_neg this]; ring
    · rw [if_neg h1, sub_zero, one_mul]
      by_cases h2 : ∀ q' ∈ P, (∑ i, 2 ^ a i) % q' ≠ t q' % q'
      · rw [if_pos h2, if_pos]
        intro q' hq'
        rcases Finset.mem_insert.1 hq' with rfl | hq'
        · exact h1
        · exact h2 q' hq'
      · rw [if_neg h2, if_neg]
        intro h; exact h2 (fun q' hq' => h q' (Finset.mem_insert_of_mem hq'))

lemma boxSurvivors_eq_sum (H : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) :
    (boxSurvivors K H P r : ℝ) = ∑ a ∈ box K H, avoidI P r a := by
  rw [boxSurvivors_eq]
  simp_rw [avoidI_eq_ite]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma avoidI_anti {P P' : Finset ℕ} (h : P ⊆ P') (t : ℕ → ℕ) (a : Fin K → ℕ) :
    avoidI P' t a ≤ avoidI P t a := by
  unfold avoidI
  rw [← Finset.prod_sdiff h]
  have h1 : ∏ q ∈ P' \ P, (1 - hitI q t a) ≤ 1 :=
    Finset.prod_le_one₀ (fun q _ => by linarith [hitI_le_one q t a])
      (fun q _ => by linarith [hitI_nonneg q t a])
  have h2 : 0 ≤ ∏ q ∈ P, (1 - hitI q t a) := Finset.prod_nonneg (fun q _ => by linarith [hitI_le_one q t a])
  nlinarith

lemma avoidI_mul_le (A B : Finset ℕ) (t : ℕ → ℕ) (a : Fin K → ℕ) :
    avoidI A t a * avoidI B t a ≤ avoidI (A ∪ B) t a := by
  unfold avoidI
  rw [← Finset.prod_union_inter]
  have h1 : ∏ q ∈ A ∩ B, (1 - hitI q t a) ≤ 1 :=
    Finset.prod_le_one₀ (fun q _ => by linarith [hitI_le_one q t a])
      (fun q _ => by linarith [hitI_nonneg q t a])
  have h2 : 0 ≤ ∏ q ∈ A ∪ B, (1 - hitI q t a) := Finset.prod_nonneg (fun q _ => by linarith [hitI_le_one q t a])
  nlinarith

lemma esym_one (T : Finset ℕ) (x : ℕ → ℝ) : esym 1 T x = ∑ p ∈ T, x p := by
  induction T using Finset.induction_on with
  | empty => simp [esym]
  | insert q T hq ih => rw [esym_insert 0 T q hq, ih, esym_zero, Finset.sum_insert hq]; ring

lemma bonf_one (T : Finset ℕ) (x : ℕ → ℝ) : bonf 1 T x = 1 - ∑ p ∈ T, x p := by
  rw [bonf_succ, bonf_zero, esym_one]; ring

/-- Union bound: `1_{avoid R} ≥ 1 - ∑_{p∈R} 1_{B_p}`. -/
lemma avoidI_ge (R : Finset ℕ) (t : ℕ → ℕ) (a : Fin K → ℕ) :
    1 - ∑ p ∈ R, hitI p t a ≤ avoidI R t a := by
  rw [← bonf_one]
  exact bonf_le_prod R (fun p => hitI p t a) (fun p _ => ⟨hitI_nonneg p t a, hitI_le_one p t a⟩) 1
    (by decide)

/-- The weight used at depth `j`: `w^-` at even depths, `w^+` at odd depths. -/
noncomputable def wAt (j : ℕ) (wm wp : ℝ) : ℝ := if Even j then wm else wp

/-- Pointwise Bonferroni with sieve weights: for odd `r`, `w^- ≤ y ≤ w^+`, `y ≥ 0`,
`∑_{J⊆T, |J|≤r} (-1)^{|J|} w_{|J|} x_J ≤ y ∏_{p∈T} (1 - x_p)` for `x_p ∈ [0,1]`. -/
lemma pointwise_bonf (T : Finset ℕ) (r : ℕ) (hr : Odd r) (y wm wp : ℝ) (hy : 0 ≤ y)
    (hwm : wm ≤ y) (hwp : y ≤ wp) (x : ℕ → ℝ) (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1) :
    (∑ J ∈ T.powerset, if J.card ≤ r then (-1) ^ J.card * wAt J.card wm wp * ∏ p ∈ J, x p else 0)
      ≤ y * ∏ p ∈ T, (1 - x p) := by
  calc _ ≤ ∑ J ∈ T.powerset, if J.card ≤ r then (-1) ^ J.card * y * ∏ p ∈ J, x p else 0 := by
        refine sum_le_sum (fun J hJ => ?_)
        have hxJ : 0 ≤ ∏ p ∈ J, x p :=
          Finset.prod_nonneg (fun p hp => (hx p (Finset.mem_powerset.1 hJ hp)).1)
        split_ifs with h
        · unfold wAt
          by_cases he : Even J.card
          · rw [if_pos he, he.neg_one_pow, one_mul, one_mul]
            exact mul_le_mul_of_nonneg_right hwm hxJ
          · rw [if_neg he, (Nat.not_even_iff_odd.1 he).neg_one_pow]
            nlinarith
        · exact le_rfl
    _ = y * bonf r T x := by
        unfold bonf; rw [Finset.mul_sum]
        refine sum_congr rfl (fun J _ => ?_)
        split_ifs <;> ring
    _ ≤ y * ∏ p ∈ T, (1 - x p) := mul_le_mul_of_nonneg_left (bonf_le_prod T x hx r hr) hy

end E3

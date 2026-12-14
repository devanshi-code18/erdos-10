import E3.HeadBT
import E3.HUMertens

/-!
# `NewPrimeExclusion`: Rankin's bound on `Y`-smooth parts, and the atom lemma
-/

namespace E3

open Finset Real

lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (mem_insert_self _ _)) (Finset.prod_nonneg (fun i hi => hf i (mem_insert_of_mem hi))),
      ih (fun i hi => hf i (mem_insert_of_mem hi))]

/-- The sum of reciprocals of `n` distinct positive integers is at most `1 + log n`. -/
lemma sum_inv_distinct_le (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) :
    ∑ j ∈ J, (1 : ℝ) / j ≤ 1 + Real.log J.card := by
  set n := J.card
  set e := J.orderEmbOfFin rfl
  have hsum : ∑ j ∈ J, (1 : ℝ) / j = ∑ i : Fin n, (1 : ℝ) / (e i) := by
    rw [← Finset.sum_coe_sort J]
    exact (Fintype.sum_equiv (J.orderIsoOfFin rfl).toEquiv (fun i => (1 : ℝ) / (e i))
      (fun x : J => (1 : ℝ) / (x : ℕ)) (fun i => by simp [e, Finset.coe_orderIsoOfFin_apply])).symm
  have hge : ∀ i : Fin n, (i : ℕ) + 1 ≤ e i := by
    intro i
    induction' hi : (i : ℕ) with k ih generalizing i
    · have := hJ (e i) (Finset.orderEmbOfFin_mem J rfl i); omega
    · have hk : k < n := by omega
      have h1 := ih ⟨k, hk⟩ rfl
      have h2 : e ⟨k, hk⟩ < e i := e.strictMono (by simp [Fin.lt_def, hi])
      omega
  rw [hsum]
  calc ∑ i : Fin n, (1 : ℝ) / (e i) ≤ ∑ i : Fin n, (1 : ℝ) / ((i : ℕ) + 1) := by
        refine sum_le_sum (fun i _ => ?_)
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast hge i
    _ = ∑ j ∈ range n, (1 : ℝ) / (j + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun j => (1 : ℝ) / ((j : ℝ) + 1))]
    _ ≤ 1 + Real.log n := harmonic_real_le n

/-- Primes of order `d`: `∑ 1/p ≤ (1 + log d)/d` (they are `≡ 1 (mod d)`, at most `d` of them). -/
lemma recip_ord_eq_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (d : ℕ) (hd : 1 ≤ d) :
    ∑ p ∈ P.filter (fun p => ord2 p = d), (1 : ℝ) / p ≤ (1 + Real.log d) / d := by
  set F := P.filter (fun p => ord2 p = d)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  -- p = 1 + j d with j ≥ 1
  have hdiv : ∀ p ∈ F, d ∣ p - 1 := by
    intro p hp
    have hp' := mem_filter.1 hp
    obtain ⟨hpp, hp2⟩ := hP p hp'.1
    haveI : Fact p.Prime := ⟨hpp⟩
    rw [← hp'.2]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (two_ne_zero_zmod hpp hp2))
  set J := F.image (fun p => (p - 1) / d)
  have hinj : Set.InjOn (fun p => (p - 1) / d) F := by
    intro p hp p' hp' h
    simp only at h
    have h1 := Nat.div_mul_cancel (hdiv p hp)
    have h2 := Nat.div_mul_cancel (hdiv p' hp')
    have hp1 := (hP p (mem_filter.1 hp).1).1.one_lt
    have hp1' := (hP p' (mem_filter.1 hp').1).1.one_lt
    have : p - 1 = p' - 1 := by rw [← h1, ← h2, h]
    omega
  have hJcard : J.card ≤ d := by
    rw [Finset.card_image_of_injOn hinj]
    exact card_ord_eq_le P hP d
  have hJpos : ∀ j ∈ J, 1 ≤ j := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hj
    have h1 := Nat.div_mul_cancel (hdiv p hp)
    have hp1 := (hP p (mem_filter.1 hp).1).1.one_lt
    by_contra h
    push_neg at h
    have : (p - 1) / d = 0 := Nat.lt_one_iff.1 h
    rw [this, zero_mul] at h1
    omega
  have hper : ∀ p ∈ F, (1 : ℝ) / p ≤ (1 / d) * (1 / ((p - 1) / d : ℕ)) := by
    intro p hp
    have h1 := Nat.div_mul_cancel (hdiv p hp)
    have hp1 := (hP p (mem_filter.1 hp).1).1.one_lt
    have hj : 1 ≤ (p - 1) / d := hJpos _ (Finset.mem_image_of_mem _ hp)
    have h2 : (((p - 1) / d : ℕ) : ℝ) * d < p := by
      have : ((p - 1) / d) * d < p := by omega
      exact_mod_cast this
    have hjR : (1 : ℝ) ≤ ((p - 1) / d : ℕ) := by exact_mod_cast hj
    have hjd : (0 : ℝ) < (((p - 1) / d : ℕ) : ℝ) * d := by positivity
    calc (1 : ℝ) / p ≤ 1 / ((((p - 1) / d : ℕ) : ℝ) * d) := one_div_le_one_div_of_le hjd h2.le
      _ = (1 / d) * (1 / ((p - 1) / d : ℕ)) := by ring
  calc ∑ p ∈ F, (1 : ℝ) / p ≤ ∑ p ∈ F, (1 / (d : ℝ)) * (1 / (((p - 1) / d : ℕ) : ℝ)) := sum_le_sum hper
    _ = (1 / (d : ℝ)) * ∑ j ∈ J, (1 : ℝ) / j := by
        rw [← Finset.mul_sum, Finset.sum_image (fun p hp p' hp' h => hinj hp hp' h)]
    _ ≤ (1 / (d : ℝ)) * (1 + Real.log J.card) := mul_le_mul_of_nonneg_left (sum_inv_distinct_le J hJpos) (by positivity)
    _ ≤ (1 / (d : ℝ)) * (1 + Real.log d) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases Nat.eq_zero_or_pos J.card with h0 | h0
        · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, add_zero]
          have := Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast hd); linarith
        · have := Real.log_le_log (by exact_mod_cast h0) (show (J.card : ℝ) ≤ d by exact_mod_cast hJcard)
          linarith
    _ = (1 + Real.log d) / d := by ring

end E3

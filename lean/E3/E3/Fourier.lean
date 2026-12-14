import E3.Basic

/-!
# Finite Fourier analysis modulo `q` for sums of powers of two

* `sum_eN_mul`: orthogonality `∑_{ξ<q} e_q(ξx) = q·[q ∣ x]`.
* `count_hits_fourier`: for a product set `∏ S_i ⊆ ℕ^K`,
  `q · #{a : ∑ 2^{a_i} ≡ r} = ∑_{ξ<q} e_q(-ξr) ∏_i ∑_{a∈S_i} e_q(ξ 2^a)`.
* `abs_count_hits_sub_le`: if every nonzero frequency has `∏_i |∑_{a∈S_i} e_q(ξ2^a)| ≤ B`, then
  `|#{a : ∑ 2^{a_i} ≡ r} − ∏|S_i|/q| ≤ B`.
-/

namespace E3

open Finset Complex

lemma eN_add (m : ℕ) (x y : ℤ) : eN m (x + y) = eN m x * eN m y := by
  unfold eN; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eN_zero (m : ℕ) : eN m 0 = 1 := by simp [eN]

lemma eN_sum {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → ℤ) :
    eN m (∑ i ∈ s, f i) = ∏ i ∈ s, eN m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eN_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, eN_add, ih]

lemma eN_nat_mul (m : ℕ) (ξ : ℕ) (x : ℤ) : eN m (ξ * x) = eN m x ^ ξ := by
  unfold eN; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- Orthogonality: `∑_{ξ<q} e_q(ξx) = q` if `q ∣ x`, else `0`. -/
lemma sum_eN_mul (q : ℕ) (hq : q ≠ 0) (x : ℤ) :
    ∑ ξ ∈ range q, eN q (ξ * x) = if (q : ℤ) ∣ x then (q : ℂ) else 0 := by
  simp only [eN_nat_mul]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have : eN q (q * k) = 1 := by
      have := eN_add_mul q hq 0 k
      rw [zero_add] at this; rw [this, eN_zero]
    simp [this]
  · have hz : eN q x ≠ 1 := by
      intro h1
      unfold eN at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have : (x : ℂ) = (n * q : ℤ) := by
        push_cast
        field_simp at hn
        linear_combination hn
      have hx : x = n * q := by exact_mod_cast this
      exact h ⟨n, by rw [hx]; ring⟩
    have hzq : eN q x ^ q = 1 := by
      rw [← eN_nat_mul]
      have := eN_add_mul q hq 0 x
      rw [zero_add] at this; rw [this, eN_zero]
    rw [geom_sum_eq hz q, hzq, sub_self, zero_div]

/-- The hit predicate in divisibility form. -/
lemma hit_iff_dvd (q s r : ℕ) : s % q = r % q ↔ (q : ℤ) ∣ ((s : ℤ) - r) := by
  rw [← dvd_neg, neg_sub]
  exact Nat.modEq_iff_dvd

/-- Fourier expansion of the number of hits on a product set. -/
lemma count_hits_fourier {K : ℕ} (S : Fin K → Finset ℕ) (q : ℕ) (hq : q ≠ 0) (r : ℕ) :
    (q : ℂ) * ((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % q = r % q)).card
      = ∑ ξ ∈ range q, eN q (-(ξ * r : ℤ)) * ∏ i, ∑ a ∈ S i, eN q (ξ * 2 ^ a : ℤ) := by
  classical
  simp_rw [Finset.prod_univ_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ a : Fin K → ℕ, ∑ ξ ∈ range q, eN q (-(ξ * r : ℤ)) * ∏ i, eN q (ξ * 2 ^ a i : ℤ)
      = if (∑ i, 2 ^ a i) % q = r % q then (q : ℂ) else 0 := by
    intro a
    have : ∀ ξ : ℕ, eN q (-(ξ * r : ℤ)) * ∏ i, eN q (ξ * 2 ^ a i : ℤ)
        = eN q (ξ * (((∑ i, 2 ^ a i : ℕ) : ℤ) - r)) := by
      intro ξ
      rw [← eN_sum, ← eN_add]
      congr 1; push_cast; simp only [mul_sub, Finset.mul_sum]; ring
    simp_rw [this]
    rw [sum_eN_mul q hq]
    exact if_congr (hit_iff_dvd _ _ _).symm rfl rfl
  simp_rw [key]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Fourier counting bound.** If `∏_i |∑_{a∈S_i} e_q(ξ 2^a)| ≤ B` for every `ξ ∈ [1, q)`, then
the number of `a ∈ ∏ S_i` with `∑ 2^{a_i} ≡ r (mod q)` is within `B` of `∏ |S_i| / q`. -/
lemma abs_count_hits_sub_le {K : ℕ} (S : Fin K → Finset ℕ) (q : ℕ) (hq : q ≠ 0) (r : ℕ) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ ξ ∈ Ico 1 q, ∏ i, ‖∑ a ∈ S i, eN q (ξ * 2 ^ a : ℤ)‖ ≤ B) :
    |(((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % q = r % q)).card : ℝ)
        - (∏ i, ((S i).card : ℝ)) / q| ≤ B := by
  set N := ((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % q = r % q)).card
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hF := count_hits_fourier S q hq r
  have hsplit : range q = insert 0 (Ico 1 q) := by
    ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hsplit, sum_insert (by simp)] at hF
  have h0 : eN q (-((0 : ℕ) * r : ℤ)) * ∏ i, ∑ a ∈ S i, eN q (((0 : ℕ) : ℤ) * 2 ^ a : ℤ)
      = ∏ i, ((S i).card : ℂ) := by
    simp [eN_zero]
  rw [h0] at hF
  set R := ∑ ξ ∈ Ico 1 q, eN q (-(ξ * r : ℤ)) * ∏ i, ∑ a ∈ S i, eN q (ξ * 2 ^ a : ℤ) with hR
  have hRle : ‖R‖ ≤ (q - 1 : ℕ) * B := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ ξ ∈ Ico 1 q, ‖eN q (-(ξ * r : ℤ)) * ∏ i, ∑ a ∈ S i, eN q (ξ * 2 ^ a : ℤ)‖ ≤ B := by
      intro ξ hξ
      rw [norm_mul, norm_eN, one_mul, norm_prod]
      exact hB ξ hξ
    refine (sum_le_sum this).trans ?_
    simp
  have hNc : ((N : ℝ) : ℂ) * (q : ℂ) = ((∏ i, ((S i).card : ℝ) : ℝ) : ℂ) + R := by
    push_cast; rw [mul_comm]; exact hF
  have hRq : ((((N : ℝ) - (∏ i, ((S i).card : ℝ)) / q) : ℝ) : ℂ) = R / q := by
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    push_cast at hNc ⊢
    rw [eq_div_iff hq', sub_mul, div_mul_cancel₀ _ hq', hNc]; ring
  have : |(N : ℝ) - (∏ i, ((S i).card : ℝ)) / q| = ‖R‖ / q := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hRq, norm_div, Complex.norm_natCast]
  rw [this, div_le_iff₀ hqpos]
  calc ‖R‖ ≤ (q - 1 : ℕ) * B := hRle
    _ ≤ B * q := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ hB0
      have : ((q - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 1
      exact this

end E3

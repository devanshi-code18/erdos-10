import E5.Vendor.E4Weight

/-!
# Entropy bounds for binomial coefficients (natural-log binary entropy `Real.binEntropy`)

* `sum_choose_gt_le`: for `1/2 ≤ α < 1`, `Σ_{j > α l} C(l, j) ≤ exp (l · h(α))` (Chernoff).
* `choose_ge`: for `k ≤ L`, `C(L, k) ≥ exp (L · h(k/L)) / (L + 1)`.
-/

namespace E4

open Real Finset

/-- the binomial weights `t_j = C(L,j) p^j (1-p)^(L-j)` sum to one -/
lemma sum_binom_weights (L : ℕ) (p : ℝ) :
    ∑ j ∈ range (L + 1), (L.choose j : ℝ) * p ^ j * (1 - p) ^ (L - j) = 1 := by
  have h := add_pow p (1 - p) L
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  refine Eq.trans ?_ h.symm
  apply sum_congr rfl; intro j _; ring

/-- **Chernoff tail.** For `1/2 ≤ α < 1`: `Σ_{j ≤ l, α l < j} C(l, j) ≤ exp (l · h(α))`. -/
theorem sum_choose_gt_le (l : ℕ) (α : ℝ) (h1 : 1 / 2 ≤ α) (h2 : α < 1) :
    ∑ j ∈ (range (l + 1)).filter (fun j : ℕ => α * l < j), (l.choose j : ℝ) ≤
      exp (l * binEntropy α) := by
  have hα : 0 < α := by linarith
  have hβ : 0 < 1 - α := by linarith
  have hlog : log (1 - α) ≤ log α := log_le_log hβ (by linarith)
  -- each term of the tail has weight `≥ exp (-l h(α))`
  have key : ∀ j : ℕ, j ≤ l → α * l < j →
      exp (-(l * binEntropy α)) ≤ α ^ j * (1 - α) ^ (l - j) := by
    intro j hj hjα
    rw [← exp_log (pow_pos hα j), ← exp_log (pow_pos hβ (l - j)), ← exp_add, exp_le_exp,
      log_pow, log_pow, binEntropy, log_inv, log_inv, Nat.cast_sub hj]
    nlinarith
  have hsum := sum_binom_weights l α
  have hle : ∑ j ∈ (range (l + 1)).filter (fun j : ℕ => α * l < j),
      (l.choose j : ℝ) * exp (-(l * binEntropy α)) ≤ 1 := by
    refine le_trans ?_ hsum.le
    calc ∑ j ∈ (range (l + 1)).filter (fun j : ℕ => α * l < j),
          (l.choose j : ℝ) * exp (-(l * binEntropy α))
        ≤ ∑ j ∈ (range (l + 1)).filter (fun j : ℕ => α * l < j),
          (l.choose j : ℝ) * α ^ j * (1 - α) ^ (l - j) := by
          apply sum_le_sum; intro j hj
          simp only [mem_filter, mem_range] at hj
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (key j (by omega) hj.2) (Nat.cast_nonneg _)
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro j _ _; positivity
  rw [← sum_mul] at hle
  have hpos := exp_pos (-(l * binEntropy α))
  calc _ = (∑ j ∈ (range (l + 1)).filter (fun j : ℕ => α * l < j), (l.choose j : ℝ)) *
        exp (-(l * binEntropy α)) * exp (l * binEntropy α) := by
          rw [mul_assoc, ← exp_add]; simp
    _ ≤ 1 * exp (l * binEntropy α) := by gcongr
    _ = _ := one_mul _

/-- one step of the ratio of consecutive binomial weights -/
lemma weight_step (L j : ℕ) (hj : j < L) (p : ℝ) :
    (L.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (L - (j + 1)) * ((j + 1) * (1 - p)) =
      (L.choose j : ℝ) * p ^ j * (1 - p) ^ (L - j) * ((L - j) * p) := by
  have hc : (L.choose (j + 1) : ℝ) * (j + 1) = L.choose j * (L - j) := by
    have := Nat.choose_succ_right_eq L j
    have h' : ((L.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((L.choose j * (L - j) : ℕ) : ℝ) := by
      rw [this]
    push_cast [Nat.cast_sub hj.le] at h'
    linarith
  have e : L - j = (L - (j + 1)) + 1 := by omega
  rw [e, pow_succ, pow_succ]
  have e2 : ((L - (j + 1) + 1 : ℕ) : ℝ) = (L : ℝ) - j := by
    rw [← e]; push_cast [Nat.cast_sub hj.le]; ring
  calc (L.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (L - (j + 1)) * ((j + 1) * (1 - p))
      = ((L.choose (j + 1) : ℝ) * (j + 1)) * p ^ j * p * (1 - p) ^ (L - (j + 1)) * (1 - p) := by
        ring
    _ = (L.choose j * (L - j)) * p ^ j * p * (1 - p) ^ (L - (j + 1)) * (1 - p) := by rw [hc]
    _ = _ := by ring

/-- **Binomial lower bound.** For `k ≤ L`: `C(L, k) ≥ exp (L · h(k / L)) / (L + 1)`. -/
theorem choose_ge (L k : ℕ) (hk : k ≤ L) :
    exp (L * binEntropy (k / L)) / (L + 1) ≤ (L.choose k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [Nat.cast_zero, zero_div, binEntropy_zero, mul_zero, exp_zero, Nat.choose_zero_right,
      Nat.cast_one]
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  rcases eq_or_lt_of_le hk with rfl | hkL
  · have : (k : ℝ) / k = 1 := div_self (by positivity)
    simp only [this, binEntropy_one, mul_zero, exp_zero, Nat.choose_self, Nat.cast_one]
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  -- now `0 < k < L`
  have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  set p : ℝ := k / L with hp
  have hp0 : 0 < p := div_pos (by exact_mod_cast hk0) hL
  have hp1 : p < 1 := by rw [hp, div_lt_one hL]; exact_mod_cast hkL
  have hq : 0 < 1 - p := by linarith
  set t : ℕ → ℝ := fun j => (L.choose j : ℝ) * p ^ j * (1 - p) ^ (L - j) with ht
  have tnn : ∀ j, 0 ≤ t j := fun j => by simp only [ht]; positivity
  have hpk : p * L = k := by rw [hp]; field_simp
  -- increasing up to `k`
  have up : ∀ j, j < k → t j ≤ t (j + 1) := by
    intro j hj
    have hs := weight_step L j (by omega) p
    have hpos : 0 < (j + 1 : ℝ) * (1 - p) := by positivity
    have hineq : (j + 1 : ℝ) * (1 - p) ≤ (L - j) * p := by
      have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
      have : (j + 1 : ℝ) * (1 - p) * L ≤ (L - j) * p * L := by
        have e1 : (j + 1 : ℝ) * (1 - p) * L = (j + 1) * (L - k) := by rw [← hpk]; ring
        have e2 : ((L : ℝ) - j) * p * L = (L - j) * k := by rw [← hpk]; ring
        rw [e1, e2]; nlinarith
      exact le_of_mul_le_mul_right this hL
    have : t j * ((j + 1) * (1 - p)) ≤ t (j + 1) * ((j + 1) * (1 - p)) := by
      simp only [ht] at hs ⊢; rw [hs]
      exact mul_le_mul_of_nonneg_left hineq (tnn j)
    exact le_of_mul_le_mul_right this hpos
  -- decreasing after `k`
  have down : ∀ j, k ≤ j → j < L → t (j + 1) ≤ t j := by
    intro j hj hjL
    have hs := weight_step L j hjL p
    have hpos : 0 < (j + 1 : ℝ) * (1 - p) := by positivity
    have hineq : ((L : ℝ) - j) * p ≤ (j + 1) * (1 - p) := by
      have hj' : (k : ℝ) ≤ j := by exact_mod_cast hj
      have : ((L : ℝ) - j) * p * L ≤ (j + 1) * (1 - p) * L := by
        have e1 : (j + 1 : ℝ) * (1 - p) * L = (j + 1) * (L - k) := by rw [← hpk]; ring
        have e2 : ((L : ℝ) - j) * p * L = (L - j) * k := by rw [← hpk]; ring
        rw [e1, e2]; nlinarith
      exact le_of_mul_le_mul_right this hL
    have : t (j + 1) * ((j + 1) * (1 - p)) ≤ t j * ((j + 1) * (1 - p)) := by
      simp only [ht] at hs ⊢; rw [hs]
      exact mul_le_mul_of_nonneg_left hineq (tnn j)
    exact le_of_mul_le_mul_right this hpos
  have upto : ∀ i j, i ≤ j → j ≤ k → t i ≤ t j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hij ih => intro hj; exact (ih (by omega)).trans (up j (by omega))
  have downto : ∀ j, k ≤ j → j ≤ L → t j ≤ t k := by
    intro j hkj
    induction j, hkj using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hkj ih => intro hj; exact (down j hkj (by omega)).trans (ih (by omega))
  have mode : ∀ j, j ≤ L → t j ≤ t k := by
    intro j hj
    rcases le_total j k with hjk | hjk
    · exact upto j k hjk le_rfl
    · exact downto j hjk hj
  have hsum : ∑ j ∈ range (L + 1), t j = 1 := sum_binom_weights L p
  have hbound : 1 ≤ (L + 1 : ℝ) * t k := by
    calc (1 : ℝ) = ∑ j ∈ range (L + 1), t j := hsum.symm
      _ ≤ ∑ j ∈ range (L + 1), t k := by
          apply sum_le_sum; intro j hj; exact mode j (by simp at hj; omega)
      _ = (L + 1 : ℝ) * t k := by simp
  have htk : t k = (L.choose k : ℝ) * exp (-(L * binEntropy p)) := by
    simp only [ht]
    rw [mul_assoc]; congr 1
    rw [← exp_log (pow_pos hp0 k), ← exp_log (pow_pos hq (L - k)), ← exp_add, log_pow, log_pow,
      binEntropy, log_inv, log_inv, Nat.cast_sub hk]
    congr 1
    have e1 : (k : ℝ) = p * L := hpk.symm
    rw [e1]; ring
  rw [htk] at hbound
  rw [div_le_iff₀ (by positivity)]
  have hexp : exp (L * binEntropy p) * exp (-(L * binEntropy p)) = 1 := by
    rw [← exp_add]; simp
  have hE := exp_pos (L * binEntropy p)
  nlinarith [exp_pos (-(L * binEntropy p))]

end E4

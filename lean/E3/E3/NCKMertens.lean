import E3.NCKCost

/-!
# NC_K: Mertens-type estimates for the tail and for `Π`
-/

namespace E3

open Finset Real

lemma bonf_ge (T : Finset ℕ) (dep : ℕ) (hdep : Odd dep) (x : ℕ → ℝ)
    (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1) :
    ∏ p ∈ T, (1 - x p) - esym (dep + 1) T x ≤ bonf dep T x := by
  have h1 := prod_le_bonf T x hx (dep + 1) (hdep.add_one)
  rw [bonf_succ, (hdep.add_one).neg_one_pow, one_mul] at h1
  linarith

/-- Reciprocal sum over tail primes in `(H^η, A₁H]`: `≤ log(1/η) + (log A₁ + |C| + |C|/η)/log H`. -/
lemma lam_le (Bm Cm : ℝ)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log x) - Bm|
        ≤ Cm / Real.log x)
    (H : ℕ) (η A₁ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hA₁ : 1 ≤ A₁) (hH : 2 ≤ H)
    (hy : 2 ≤ (H : ℝ) ^ η) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ (H : ℝ) ^ η < p ∧ (p : ℝ) ≤ A₁ * H) :
    ∑ p ∈ T, 1 / (p : ℝ)
      ≤ Real.log (1 / η) + (Real.log A₁ + |Cm| + |Cm| / η) / Real.log H := by
  have hHR : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hHpos : (0 : ℝ) < H := by linarith
  set N := ⌊A₁ * H⌋₊ with hN
  have hHN : H ≤ N := Nat.le_floor (by nlinarith)
  have hNR : (H : ℝ) ≤ N := by exact_mod_cast hHN
  have hyH : (H : ℝ) ^ η ≤ H := by
    calc (H : ℝ) ^ η ≤ (H : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hη1
      _ = H := Real.rpow_one _
  have hms := msum_le Bm Cm hM N ((H : ℝ) ^ η) hy (le_trans hyH hNR)
  have hsub : T ⊆ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (H : ℝ) ^ η < (p : ℝ)) := by
    intro p hp
    obtain ⟨hpp, hpy, hpA⟩ := hT p hp
    simp only [mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor hpA), hpp, hpy⟩
  have h1 : ∑ p ∈ T, 1 / (p : ℝ)
      ≤ ∑ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (H : ℝ) ^ η < (p : ℝ)), (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hlH : 0 < Real.log H := Real.log_pos (by linarith)
  have hlN : Real.log H ≤ Real.log N := Real.log_le_log hHpos hNR
  have hly : Real.log ((H : ℝ) ^ η) = η * Real.log H := Real.log_rpow hHpos η
  have hNA : (N : ℝ) ≤ A₁ * H := Nat.floor_le (by positivity)
  have hlNA : Real.log N ≤ Real.log A₁ + Real.log H := by
    rw [← Real.log_mul (by linarith) hHpos.ne']
    exact Real.log_le_log (by linarith) hNA
  have hll : Real.log (Real.log N) - Real.log (Real.log ((H : ℝ) ^ η))
      ≤ Real.log (1 / η) + Real.log A₁ / Real.log H := by
    rw [hly]
    have h2 : Real.log (Real.log N) ≤ Real.log (Real.log A₁ + Real.log H) :=
      Real.log_le_log (by linarith) hlNA
    have hlA : 0 ≤ Real.log A₁ := Real.log_nonneg hA₁
    have key : ∀ u v : ℝ, 0 ≤ u → 0 < v →
        Real.log (u + v) - Real.log (η * v) = Real.log (1 / η) + Real.log (1 + u / v) := by
      intro u v hu hv
      rw [← Real.log_div (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp; ring
    have h3 := key (Real.log A₁) (Real.log H) hlA hlH
    have h4 : Real.log (1 + Real.log A₁ / Real.log H) ≤ Real.log A₁ / Real.log H := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log A₁ / Real.log H by positivity)
      linarith
    linarith
  have hc1 : Cm / Real.log N ≤ |Cm| / Real.log H := by
    calc Cm / Real.log N ≤ |Cm| / Real.log N := div_le_div_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ |Cm| / Real.log H := div_le_div_of_nonneg_left (abs_nonneg _) hlH hlN
  have hc2 : Cm / Real.log ((H : ℝ) ^ η) ≤ |Cm| / η / Real.log H := by
    rw [hly, div_div, mul_comm η]
    exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
  have e : (Real.log A₁ + |Cm| + |Cm| / η) / Real.log H
      = Real.log A₁ / Real.log H + |Cm| / Real.log H + |Cm| / η / Real.log H := by ring
  rw [e]
  linarith

/-- `∏_{p∈T}(1-1/p) ≥ exp(-(∑ 1/p)(1 + 2/y))` when every `p ∈ T` exceeds `y ≥ 2`. -/
lemma Pminus_ge (T : Finset ℕ) (y : ℝ) (hy : 2 ≤ y) (hT : ∀ p ∈ T, y < p) :
    Real.exp (-((∑ p ∈ T, 1 / (p : ℝ)) * (1 + 2 / y))) ≤ ∏ p ∈ T, (1 - 1 / (p : ℝ)) := by
  have h2 : ∀ p ∈ T, 2 ≤ p := fun p hp => by
    have := hT p hp; exact_mod_cast (show (2 : ℝ) ≤ p by linarith)
  refine le_trans ?_ (Vprod_ge T h2)
  apply Real.exp_le_exp.2
  rw [neg_le_neg_iff, Finset.sum_mul]
  refine sum_le_sum (fun p hp => ?_)
  have hp := hT p hp
  have hp2 : (2 : ℝ) ≤ p := by linarith
  have := inv_sub_one_le p hp2
  have e : 1 / (p : ℝ) * (1 + 2 / y) = 1 / p + 2 / (p * y) := by field_simp
  rw [e]
  have : 2 / (p : ℝ) ^ 2 ≤ 2 / (p * y) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [sq]; exact mul_le_mul_of_nonneg_left hp.le (by linarith)
  linarith

/-- Lower bound for `Π = V(S)`: `V(S) ≥ exp(-(log log X + B + |C| + 2 + 2M/X))` when every prime of
`S` above `X` lies in a set of at most `M` primes. -/
lemma Pi_ge (Bm Cm : ℝ)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log x) - Bm|
        ≤ Cm / Real.log x)
    (S : Finset ℕ) (X M : ℝ) (hX : 3 ≤ X) (hS : ∀ p ∈ S, p.Prime)
    (hbig : ((S.filter (fun p : ℕ => X < (p : ℝ))).card : ℝ) ≤ M) :
    Real.exp (-(Real.log (Real.log X) + Bm + |Cm| + 2 + 2 * M / X)) ≤ Vprod S := by
  have h2 : ∀ p ∈ S, 2 ≤ p := fun p hp => (hS p hp).two_le
  refine le_trans ?_ (Vprod_ge S h2)
  apply Real.exp_le_exp.2
  rw [neg_le_neg_iff]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => X < (p : ℝ))]
  -- large primes
  have hlarge : ∑ p ∈ S.filter (fun p : ℕ => X < (p : ℝ)), 1 / ((p : ℝ) - 1) ≤ 2 * M / X := by
    have hper : ∀ p ∈ S.filter (fun p : ℕ => X < (p : ℝ)), 1 / ((p : ℝ) - 1) ≤ 2 / X := by
      intro p hp
      have hpX := (mem_filter.1 hp).2
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    calc _ ≤ ((S.filter (fun p : ℕ => X < (p : ℝ))).card : ℝ) * (2 / X) :=
          sum_le_card_mul hper (by positivity) le_rfl
      _ ≤ M * (2 / X) := mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = 2 * M / X := by ring
  -- small primes
  have hX2 : (2 : ℝ) ≤ X := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hsmall : ∑ p ∈ S.filter (fun p : ℕ => ¬ X < (p : ℝ)), 1 / ((p : ℝ) - 1)
      ≤ Real.log (Real.log X) + Bm + |Cm| + 2 := by
    set Ssm := S.filter (fun p : ℕ => ¬ X < (p : ℝ))
    have hsub : Ssm ⊆ (range (⌊X⌋₊ + 1)).filter Nat.Prime := by
      intro p hp
      have hp' := mem_filter.1 hp
      simp only [mem_filter, mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor (not_lt.1 hp'.2)), hS p hp'.1⟩
    have h1 : ∑ p ∈ Ssm, 1 / ((p : ℝ) - 1) ≤ ∑ p ∈ Ssm, (1 / (p : ℝ) + 2 * (1 / (p : ℝ) ^ 2)) :=
      sum_le_sum (fun p hp => by
        have := inv_sub_one_le p (by exact_mod_cast h2 p (mem_filter.1 hp).1)
        have e : 2 / (p : ℝ) ^ 2 = 2 * (1 / (p : ℝ) ^ 2) := by ring
        linarith)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have h3 : ∑ p ∈ Ssm, 1 / (p : ℝ) ≤ ∑ p ∈ (range (⌊X⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h4 : ∑ p ∈ Ssm, 1 / (p : ℝ) ^ 2 ≤ 1 := by
      have := sum_inv_sq_le Ssm 2 le_rfl (fun p hp => h2 p (mem_filter.1 hp).1)
      norm_num at this ⊢; linarith
    have h5 := (abs_le.1 (hM X hX2)).2
    have h6 : Cm / Real.log X ≤ |Cm| := by
      calc Cm / Real.log X ≤ |Cm| / Real.log X := div_le_div_of_nonneg_right (le_abs_self _) (by linarith)
        _ ≤ |Cm| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) one_pos hlogX
        _ = |Cm| := div_one _
    linarith
  linarith

end E3

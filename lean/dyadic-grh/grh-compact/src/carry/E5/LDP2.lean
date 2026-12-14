import E5.LDP

/-!
# Corollary 6.15, lower bound: two-sided exponential tilting

`conc`: under `TiltPNT qlo qhi` (with `2/5 ≤ qlo`, `qhi ≤ 3/5`), for `L ≥ L₀` and every
`λ* ∈ [qlo + 2/√L, qhi − 2/√L]`, the number of primes `p < 2^L` with `|s₂(p) − λ* L| ≤ 2√L` is at least
`exp(L·h(λ*) − 4√L)` (`h` = binary entropy in nats).
-/

namespace E5

open Real Finset

section tilt

variable {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
include hl0 hl1

lemma q_of_z : l / (1 - l) / (1 + l / (1 - l)) = l := by
  have : (1 - l) ≠ 0 := by linarith
  field_simp; ring

lemma q_of_ztilt (η : ℝ) : l / (1 - l) * exp η / (1 + l / (1 - l) * exp η) = uq l η := by
  have : (1 - l) ≠ 0 := by linarith
  have := bern_pos hl0.le hl1.le η
  unfold uq; field_simp

lemma uq_ge (η : ℝ) (hη : 0 ≤ η) : l ≤ uq l η := by
  have hp := bern_pos hl0.le hl1.le η
  unfold uq; rw [le_div_iff₀ hp]
  have : 1 ≤ exp η := Real.one_le_exp hη
  have h := mul_le_mul_of_nonneg_left this (by nlinarith : 0 ≤ l * (1 - l))
  nlinarith

lemma uq_le (η : ℝ) (hη : η ≤ 0) : uq l η ≤ l := by
  have hp := bern_pos hl0.le hl1.le η
  unfold uq; rw [div_le_iff₀ hp]
  have : exp η ≤ 1 := Real.exp_le_one_iff.2 hη
  have h := mul_le_mul_of_nonneg_left this (by nlinarith : 0 ≤ l * (1 - l))
  nlinarith

lemma mainT_eq (L : ℕ) : mainT L (l / (1 - l)) = 2 * l * ((1 - l)⁻¹) ^ L := by
  have h1 : (1 - l) ≠ 0 := by linarith
  unfold mainT
  rw [show 2 * (l / (1 - l)) / (1 + l / (1 - l)) = 2 * (l / (1 - l) / (1 + l / (1 - l))) by ring,
    q_of_z hl0 hl1]
  have e2 : 1 + l / (1 - l) = (1 - l)⁻¹ := by field_simp; ring
  rw [e2]

/-- `M(z e^η) = M(z)·e^η·(1 − λ + λe^η)^{L−1}`, `z = λ/(1−λ)` -/
lemma mainT_tilt (L : ℕ) (hL : 1 ≤ L) (η : ℝ) :
    mainT L (l / (1 - l) * exp η) = mainT L (l / (1 - l)) * exp η * (1 - l + l * exp η) ^ (L - 1) := by
  have h1 : (1 - l) ≠ 0 := by linarith
  have hp := (bern_pos hl0.le hl1.le η).ne'
  rw [mainT_eq hl0 hl1]
  unfold mainT
  rw [show 2 * (l / (1 - l) * exp η) / (1 + l / (1 - l) * exp η) =
    2 * (l / (1 - l) * exp η / (1 + l / (1 - l) * exp η)) by ring, q_of_ztilt hl0 hl1]
  have e1 : 1 + l / (1 - l) * exp η = (1 - l + l * exp η) * (1 - l)⁻¹ := by field_simp
  rw [e1, mul_pow]
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold uq
  rw [pow_succ (1 - l + l * exp η)]
  field_simp

lemma mainT_pos (L : ℕ) : 0 < mainT L (l / (1 - l)) := by
  have : 0 < 1 - l := by linarith
  unfold mainT; positivity

end tilt

/-! ## Splitting the tilted sum -/

lemma tiltSum_split (L : ℕ) (z a b : ℝ) :
    tiltSum L z = ∑ p ∈ (primesBelow L).filter (fun p => a ≤ (s2 p : ℝ) ∧ (s2 p : ℝ) ≤ b),
        Real.log p * z ^ s2 p +
      ∑ p ∈ (primesBelow L).filter (fun p => b < (s2 p : ℝ)), Real.log p * z ^ s2 p +
      ∑ p ∈ (primesBelow L).filter (fun p => (s2 p : ℝ) < a ∧ ¬ b < (s2 p : ℝ)), Real.log p * z ^ s2 p := by
  unfold tiltSum
  rw [← primesBelow, ← sum_filter_add_sum_filter_not (primesBelow L) (fun p => b < (s2 p : ℝ))]
  rw [← sum_filter_add_sum_filter_not ((primesBelow L).filter (fun p => ¬ b < (s2 p : ℝ)))
    (fun p => (s2 p : ℝ) < a)]
  simp only [filter_filter]
  have e : ((primesBelow L).filter (fun p => ¬ b < (s2 p : ℝ) ∧ ¬ (s2 p : ℝ) < a)) =
      (primesBelow L).filter (fun p => a ≤ (s2 p : ℝ) ∧ (s2 p : ℝ) ≤ b) := by
    apply filter_congr; intro p _; constructor
    · rintro ⟨h1, h2⟩; exact ⟨not_lt.1 h2, not_lt.1 h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨not_lt.2 h2, not_lt.2 h1⟩
  have e2 : ((primesBelow L).filter (fun p => ¬ b < (s2 p : ℝ) ∧ (s2 p : ℝ) < a)) =
      (primesBelow L).filter (fun p => (s2 p : ℝ) < a ∧ ¬ b < (s2 p : ℝ)) := by
    apply filter_congr; intro p _; exact And.comm
  rw [e, e2]; ring

lemma log_nonneg_prime (p : ℕ) (hp : p.Prime) : 0 ≤ Real.log p := by
  apply Real.log_nonneg; exact_mod_cast hp.one_lt.le

lemma upper_tail (L : ℕ) {z : ℝ} (hz : 0 < z) {η a : ℝ} (hη : 0 ≤ η) :
    ∑ p ∈ (primesBelow L).filter (fun p => a < (s2 p : ℝ)), Real.log p * z ^ s2 p ≤
      exp (-(η * a)) * tiltSum L (z * exp η) := by
  unfold tiltSum
  rw [← primesBelow, mul_sum]
  calc ∑ p ∈ (primesBelow L).filter (fun p => a < (s2 p : ℝ)), Real.log p * z ^ s2 p
      ≤ ∑ p ∈ (primesBelow L).filter (fun p => a < (s2 p : ℝ)),
          exp (-(η * a)) * (Real.log p * (z * exp η) ^ s2 p) := by
        apply sum_le_sum; intro p hp
        simp only [primesBelow, mem_filter] at hp
        have hl := log_nonneg_prime p hp.1.2
        rw [mul_pow, ← Real.exp_nat_mul]
        have : z ^ s2 p ≤ exp (-(η * a)) * (z ^ s2 p * exp (s2 p * η)) := by
          rw [show exp (-(η * a)) * (z ^ s2 p * exp (s2 p * η)) = z ^ s2 p * exp (η * (s2 p - a)) by
            rw [mul_comm, mul_assoc, ← Real.exp_add]; congr 2; ring]
          have : 1 ≤ exp (η * (s2 p - a)) := Real.one_le_exp (mul_nonneg hη (by linarith [hp.2]))
          nlinarith [pow_nonneg hz.le (s2 p)]
        nlinarith
    _ ≤ ∑ p ∈ primesBelow L, exp (-(η * a)) * (Real.log p * (z * exp η) ^ s2 p) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro p hp _
        simp only [primesBelow, mem_filter] at hp
        have := log_nonneg_prime p hp.2
        positivity

lemma lower_tail (L : ℕ) {z : ℝ} (hz : 0 < z) {η a : ℝ} (hη : 0 ≤ η) (b : ℝ) :
    ∑ p ∈ (primesBelow L).filter (fun p => (s2 p : ℝ) < a ∧ ¬ b < (s2 p : ℝ)), Real.log p * z ^ s2 p ≤
      exp (η * a) * tiltSum L (z * exp (-η)) := by
  unfold tiltSum
  rw [← primesBelow, mul_sum]
  calc ∑ p ∈ (primesBelow L).filter (fun p => (s2 p : ℝ) < a ∧ ¬ b < (s2 p : ℝ)), Real.log p * z ^ s2 p
      ≤ ∑ p ∈ (primesBelow L).filter (fun p => (s2 p : ℝ) < a ∧ ¬ b < (s2 p : ℝ)),
          exp (η * a) * (Real.log p * (z * exp (-η)) ^ s2 p) := by
        apply sum_le_sum; intro p hp
        simp only [primesBelow, mem_filter] at hp
        have hl := log_nonneg_prime p hp.1.2
        rw [mul_pow, ← Real.exp_nat_mul]
        have : z ^ s2 p ≤ exp (η * a) * (z ^ s2 p * exp (s2 p * -η)) := by
          rw [show exp (η * a) * (z ^ s2 p * exp (s2 p * -η)) = z ^ s2 p * exp (η * (a - s2 p)) by
            rw [mul_comm, mul_assoc, ← Real.exp_add]; congr 2; ring]
          have : 1 ≤ exp (η * (a - s2 p)) := Real.one_le_exp (mul_nonneg hη (by linarith [hp.2.1]))
          nlinarith [pow_nonneg hz.le (s2 p)]
        nlinarith
    _ ≤ ∑ p ∈ primesBelow L, exp (η * a) * (Real.log p * (z * exp (-η)) ^ s2 p) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro p hp _
        simp only [primesBelow, mem_filter] at hp
        have := log_nonneg_prime p hp.2
        positivity

end E5

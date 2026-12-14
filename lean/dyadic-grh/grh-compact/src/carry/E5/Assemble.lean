import E5.Step1b
import E5.Windows

/-!
# Assembly I: from the weighted prime sum to the tilted sum

For `z = q/(1−q)`: `w(n) = 2^L (1−q)^L z^{s₂(n)}` on `n < 2^L`, so
`Σ_{n<N} Λ(n) w(n) = 2^L(1−q)^L · tiltSum(L, z) + (prime powers p^k, k ≥ 2)` and
`2^L(1−q)^L · mainT(L, z) = 2qN`. The prime-power part is `≤ (√N+1)(L+1)·L·(2q₁)^L`.
-/

namespace E5

open Real Finset ArithmeticFunction

lemma wq_eq_tilt {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (L n : ℕ) (hn : n < 2 ^ L) :
    wq q L n = 2 ^ L * (1 - q) ^ L * (q / (1 - q)) ^ s2 n := by
  have hs := s2_le_log n L hn
  have h1q : (1 - q) ≠ 0 := by linarith
  unfold wq
  obtain ⟨d, hd⟩ : ∃ d, L = s2 n + d := ⟨L - s2 n, by omega⟩
  rw [hd, Nat.add_sub_cancel_left, mul_pow, mul_pow, div_pow, pow_add, pow_add]
  field_simp

lemma wq_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (L n : ℕ) : 0 ≤ wq q L n := by
  unfold wq; apply mul_nonneg <;> apply pow_nonneg <;> linarith

lemma wq_le {q q₁ : ℝ} (hq₁ : 1 / 2 ≤ q₁) (hq₁' : q₁ ≤ 1) (hlo : 1 - q₁ ≤ q) (hhi : q ≤ q₁) (L n : ℕ) (hn : n < 2 ^ L) :
    wq q L n ≤ (2 * q₁) ^ L := by
  have hs := s2_le_log n L hn
  unfold wq
  calc (2 * q) ^ s2 n * (2 * (1 - q)) ^ (L - s2 n) ≤ (2 * q₁) ^ s2 n * (2 * q₁) ^ (L - s2 n) := by
        apply mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _)
          (pow_le_pow_left₀ (by linarith) (by linarith) _) (pow_nonneg (by linarith) _)
          (pow_nonneg (by linarith) _)
    _ = (2 * q₁) ^ L := by rw [← pow_add]; congr 1; omega

/-- the non-prime part of `Σ Λ w` -/
noncomputable def PPs (q : ℝ) (L : ℕ) : ℝ :=
  ∑ n ∈ (range (2 ^ L)).filter (fun n => ¬ n.Prime), (vonMangoldt n : ℝ) * wq q L n

lemma lam_w_split {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (L : ℕ) :
    ∑ n ∈ range (2 ^ L), (vonMangoldt n : ℝ) * wq q L n =
      2 ^ L * (1 - q) ^ L * tiltSum L (q / (1 - q)) + PPs q L := by
  rw [← sum_filter_add_sum_filter_not (range (2 ^ L)) Nat.Prime]
  congr 1
  unfold tiltSum
  rw [mul_sum]
  apply sum_congr rfl; intro p hp
  simp only [mem_filter, mem_range] at hp
  rw [vonMangoldt_apply_prime hp.2, wq_eq_tilt h0 h1 L p hp.1]; ring

lemma mainT_rel {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (L : ℕ) :
    2 ^ L * (1 - q) ^ L * mainT L (q / (1 - q)) = 2 * q * 2 ^ L := by
  unfold mainT
  have h1q : (1 - q) ≠ 0 := by linarith
  have e : 1 + q / (1 - q) = 1 / (1 - q) := by field_simp; ring
  rw [e]
  field_simp
  rw [div_pow, one_pow]; field_simp

/-- prime powers that are not primes, below `2^L` -/
lemma card_pp (L : ℕ) :
    (((range (2 ^ L)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ) ≤ (√((2 : ℝ) ^ L) + 1) * (L + 1) := by
  classical
  set S := (range (2 ^ L)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  set f : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac)
  have hinj : Set.InjOn f S := by
    intro n hn m hm he
    simp only [S, mem_coe, mem_filter] at hn hm
    simp only [f, Prod.mk.injEq] at he
    calc n = n.minFac ^ (n.factorization n.minFac) := hn.2.1.minFac_pow_factorization_eq.symm
      _ = m.minFac ^ (m.factorization m.minFac) := by rw [he.2, he.1]
      _ = m := hm.2.1.minFac_pow_factorization_eq
  have hsub : S.image f ⊆ range (Nat.sqrt (2 ^ L) + 1) ×ˢ range (L + 1) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
    simp only [S, mem_filter, mem_range] at hn
    obtain ⟨hnL, hpp, hnp⟩ := hn
    have hn0 : 0 < n := hpp.pos
    simp only [f, mem_product, mem_range]
    constructor
    · have h2 := Nat.minFac_sq_le_self hn0 hnp
      have : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt'.2 h2
      have : Nat.sqrt n ≤ Nat.sqrt (2 ^ L) := Nat.sqrt_le_sqrt hnL.le
      omega
    · have hp := Nat.minFac_prime (show n ≠ 1 from hpp.ne_one)
      have he := hpp.minFac_pow_factorization_eq
      have h2 : 2 ^ (n.factorization n.minFac) ≤ n := by
        calc 2 ^ (n.factorization n.minFac) ≤ n.minFac ^ (n.factorization n.minFac) :=
              Nat.pow_le_pow_left hp.two_le _
          _ = n := he
      have : n.factorization n.minFac < L := by
        by_contra h; push Not at h
        have : 2 ^ L ≤ 2 ^ (n.factorization n.minFac) := Nat.pow_le_pow_right (by norm_num) h
        omega
      omega
  have h1 := card_le_card hsub
  rw [card_image_of_injOn hinj, card_product, card_range, card_range] at h1
  have hs : (Nat.sqrt (2 ^ L) : ℝ) ≤ √((2 : ℝ) ^ L) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have := Nat.sqrt_le' (2 ^ L)
    exact_mod_cast this
  calc (S.card : ℝ) ≤ ((Nat.sqrt (2 ^ L) + 1) * (L + 1) : ℕ) := by exact_mod_cast h1
    _ = ((Nat.sqrt (2 ^ L) : ℝ) + 1) * (L + 1) := by push_cast; ring
    _ ≤ _ := by gcongr

lemma PPs_bound {q q₁ : ℝ} (hq₁ : 1 / 2 ≤ q₁) (hq₁' : q₁ ≤ 1) (hlo : 1 - q₁ ≤ q) (hhi : q ≤ q₁) (L : ℕ) :
    0 ≤ PPs q L ∧ PPs q L ≤ (√((2 : ℝ) ^ L) + 1) * (L + 1) * L * (2 * q₁) ^ L := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  constructor
  · unfold PPs; apply sum_nonneg; intro n _
    exact mul_nonneg vonMangoldt_nonneg (wq_nonneg hq0 hq1 L n)
  · classical
    unfold PPs
    rw [← sum_filter_add_sum_filter_not ((range (2 ^ L)).filter (fun n => ¬ n.Prime)) IsPrimePow]
    have hzero : ∑ n ∈ ((range (2 ^ L)).filter (fun n => ¬ n.Prime)).filter (fun n => ¬ IsPrimePow n),
        (vonMangoldt n : ℝ) * wq q L n = 0 := by
      apply sum_eq_zero; intro n hn
      simp only [mem_filter] at hn
      rw [vonMangoldt_eq_zero_iff.2 hn.2, zero_mul]
    rw [hzero, add_zero, filter_filter]
    have hS : ((range (2 ^ L)).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)) =
        (range (2 ^ L)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) := by
      apply filter_congr; intro n _; exact and_comm
    rw [hS]
    have hterm : ∀ n ∈ (range (2 ^ L)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
        (vonMangoldt n : ℝ) * wq q L n ≤ L * (2 * q₁) ^ L := by
      intro n hn
      simp only [mem_filter, mem_range] at hn
      have hΛ : (vonMangoldt n : ℝ) ≤ L := by
        calc (vonMangoldt n : ℝ) ≤ Real.log n := vonMangoldt_le_log
          _ ≤ L := log_le_L L n (by exact_mod_cast hn.2.1.pos) (by exact_mod_cast hn.1.le)
      exact mul_le_mul hΛ (wq_le hq₁ hq₁' hlo hhi L n hn.1) (wq_nonneg hq0 hq1 L n) (by positivity)
    calc _ ≤ ∑ n ∈ (range (2 ^ L)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime), (L : ℝ) * (2 * q₁) ^ L :=
          sum_le_sum hterm
      _ = (((range (2 ^ L)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ) * (L * (2 * q₁) ^ L) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (√((2 : ℝ) ^ L) + 1) * (L + 1) * (L * (2 * q₁) ^ L) :=
          mul_le_mul_of_nonneg_right (card_pp L) (by have : 0 ≤ q₁ := by linarith
                                                     positivity)
      _ = _ := by ring

end E5

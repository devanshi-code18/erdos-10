import E7.FermatGen

/-!
# E7 / Theorem 10.3, numeric core: the series `Σ_{s≥9} G(s)`

`G s = (1 + s log 2)/2^{s+1} + ⌊2^s/(s+1)⌋ c_s` (the generic bound). Explicit rational bounds for
`9 ≤ s ≤ 20` (with rational `U_s ≥ 2^{(s+1)/3}`), a geometric tail for `s ≥ 21`:
`Σ_{9 ≤ s < S} G(s) ≤ 0.1789888 + 0.013`.
-/

open Finset BigOperators

namespace E7.FermatSeries

open E7.FermatGen

noncomputable def G (s : ℕ) : ℝ := (1 + s * Real.log 2) / 2 ^ (s + 1) + ((2 ^ s / (s + 1) : ℕ) : ℝ) * cS s

lemma cS_nonneg (s : ℕ) : 0 ≤ cS s := by unfold cS; positivity

lemma G_nonneg (s : ℕ) : 0 ≤ G s := by
  unfold G
  have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have := cS_nonneg s
  positivity

lemma rpow_third_le (D : ℕ) (U : ℝ) (hU : 0 ≤ U) (h : (D : ℝ) ≤ U ^ 3) : (D : ℝ) ^ (1 / 3 : ℝ) ≤ U := by
  have h1 : (D : ℝ) ^ (1 / 3 : ℝ) ≤ (U ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
  rw [← Real.rpow_natCast U 3, ← Real.rpow_mul hU] at h1
  norm_num at h1; exact h1

lemma G_le (s m : ℕ) (U T : ℝ) (hm : 2 ^ s / (s + 1) = m) (hU0 : 0 ≤ U) (hU : ((2 ^ (s + 1) : ℕ) : ℝ) ≤ U ^ 3)
    (hT : (1 + s * 0.6931471808) / 2 ^ (s + 1) + m * ((8 * (U + 1) ^ 2 + 1) / ((2 ^ (s + 1) : ℕ) : ℝ) ^ 2) ≤ T) :
    G s ≤ T := by
  refine le_trans ?_ hT
  unfold G
  rw [hm]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have := Real.log_two_lt_d9
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold cS
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h3 := rpow_third_le _ U hU0 hU
    have h0 : 0 ≤ ((2 ^ (s + 1) : ℕ) : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
    nlinarith

lemma G_9 : G 9 ≤ 548857/10000000 := G_le 9 51 (252/25) (548857/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma G_10 : G 10 ≤ 371881/10000000 := G_le 10 93 (127/10) (371881/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma G_11 : G 11 ≤ 63857/2500000 := G_le 11 170 (16) (63857/2500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma G_12 : G 12 ≤ 89769/5000000 := G_le 12 315 (20159/1000) (89769/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma G_13 : G 13 ≤ 63817/5000000 := G_le 13 585 (25399/1000) (63817/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma G_14 : G 14 ≤ 91879/10000000 := G_le 14 1092 (32) (91879/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma G_15 : G 15 ≤ 16717/2500000 := G_le 15 2048 (20159/500) (16717/2500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma G_16 : G 16 ≤ 49087/10000000 := G_le 16 3855 (50797/1000) (49087/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma G_17 : G 17 ≤ 36301/10000000 := G_le 17 7281 (64) (36301/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma G_18 : G 18 ≤ 13509/5000000 := G_le 18 13797 (16127/200) (13509/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma G_19 : G 19 ≤ 20211/10000000 := G_le 19 26214 (50797/500) (20211/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma G_20 : G 20 ≤ 7593/5000000 := G_le 20 49932 (128) (7593/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma sum_explicit : ∑ s ∈ Ico 9 21, G s ≤ 0.1789888 := by
  simp only [sum_Ico_succ_top (show 9 ≤ 9 by norm_num), Finset.sum_Ico_eq_sum_range]
  simp only [show (21 - 9 : ℕ) = 12 by rfl, sum_range_succ, sum_range_zero]
  norm_num
  linarith [G_9, G_10, G_11, G_12, G_13, G_14, G_15, G_16, G_17, G_18, G_19, G_20]

lemma lin_le_pow (n : ℕ) : (n : ℝ) ≤ (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> norm_num
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      rw [pow_succ]; push_cast; nlinarith

lemma G_tail (s : ℕ) (hs : 21 ≤ s) : G s ≤ (3 / 4 : ℝ) ^ (s + 1) + 0.001145 * (4 / 5 : ℝ) ^ (s - 21) := by
  unfold G
  apply add_le_add
  · have hl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h1 : (1 + s * Real.log 2) ≤ ((s + 1 : ℕ) : ℝ) := by
      push_cast; have : (0:ℝ) ≤ s := Nat.cast_nonneg s; nlinarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
    have h2 := lin_le_pow (s + 1)
    rw [div_le_iff₀ (by positivity)]
    calc 1 + s * Real.log 2 ≤ ((s + 1 : ℕ) : ℝ) := h1
      _ ≤ (3 / 2 : ℝ) ^ (s + 1) := h2
      _ = (3 / 4 : ℝ) ^ (s + 1) * 2 ^ (s + 1) := by rw [← mul_pow]; norm_num
  · set D : ℝ := ((2 ^ (s + 1) : ℕ) : ℝ)
    have hD : 0 < D := by positivity
    set u := D ^ (1 / 3 : ℝ)
    have hu0 : 0 ≤ u := Real.rpow_nonneg hD.le _
    have hu3 : u ^ 3 = D := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hD.le]; norm_num
    have hulow : 161 * (5 / 4 : ℝ) ^ (s - 21) ≤ u := by
      rw [← pow_le_pow_iff_left₀ (by positivity) hu0 (show (3 : ℕ) ≠ 0 by norm_num), hu3]
      have e : D = 2 ^ 22 * (2 : ℝ) ^ (s - 21) := by
        simp only [D]; push_cast; rw [← pow_add]; congr 1; omega
      rw [e, mul_pow, ← pow_mul, mul_comm (s - 21) 3, pow_mul]
      apply mul_le_mul (by norm_num) _ (by positivity) (by positivity)
      apply pow_le_pow_left₀ (by norm_num) (by norm_num)
    have hu161 : 161 ≤ u := le_trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))) hulow
    have hupos : 0 < u := by linarith
    have hm : ((2 ^ s / (s + 1) : ℕ) : ℝ) ≤ u ^ 3 / 44 := by
      rw [hu3]
      have h1 : ((2 ^ s / (s + 1) : ℕ) : ℝ) ≤ (2 ^ s : ℝ) / (s + 1) := by
        have := Nat.cast_div_le (α := ℝ) (m := 2 ^ s) (n := s + 1); push_cast at this; exact this
      refine h1.trans ?_
      have hs1 : (22 : ℝ) ≤ s + 1 := by
        have : (21:ℝ) ≤ s := by exact_mod_cast hs
        linarith
      simp only [D]; push_cast
      rw [div_le_div_iff₀ (by linarith) (by norm_num), pow_succ]
      have : (0:ℝ) < 2 ^ s := by positivity
      nlinarith
    have hcS : cS s = (8 * (u + 1) ^ 2 + 1) / u ^ 6 := by
      unfold cS; rw [show u ^ 6 = (u ^ 3) ^ 2 by ring, hu3]
    rw [hcS]
    have hnum : 8 * (u + 1) ^ 2 + 1 ≤ 8.11 * u ^ 2 := by nlinarith
    calc ((2 ^ s / (s + 1) : ℕ) : ℝ) * ((8 * (u + 1) ^ 2 + 1) / u ^ 6)
        ≤ (u ^ 3 / 44) * (8.11 * u ^ 2 / u ^ 6) := by
          apply mul_le_mul hm (div_le_div_of_nonneg_right hnum (by positivity)) (by positivity) (by positivity)
      _ = 8.11 / 44 / u := by field_simp
      _ ≤ 8.11 / 44 / (161 * (5 / 4 : ℝ) ^ (s - 21)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hulow
      _ ≤ 0.001145 * (4 / 5 : ℝ) ^ (s - 21) := by
          rw [div_le_iff₀ (by positivity)]
          have : (4 / 5 : ℝ) ^ (s - 21) * (5 / 4 : ℝ) ^ (s - 21) = 1 := by rw [← mul_pow]; norm_num
          nlinarith

lemma sum_tail (S : ℕ) : ∑ s ∈ Ico 21 S, G s ≤ 0.013 := by
  calc ∑ s ∈ Ico 21 S, G s ≤ ∑ s ∈ Ico 21 S, ((3 / 4 : ℝ) ^ (s + 1) + 0.001145 * (4 / 5 : ℝ) ^ (s - 21)) :=
        sum_le_sum (fun s hs => G_tail s (mem_Ico.mp hs).1)
    _ = (3 / 4) * ∑ s ∈ Ico 21 S, (3 / 4 : ℝ) ^ s + 0.001145 * (5 / 4 : ℝ) ^ 21 * ∑ s ∈ Ico 21 S, (4 / 5 : ℝ) ^ s := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl; intro s hs
        have h21 := (mem_Ico.mp hs).1
        have : (4 / 5 : ℝ) ^ s = (4 / 5 : ℝ) ^ (s - 21) * (4 / 5 : ℝ) ^ 21 := by rw [← pow_add]; congr 1; omega
        rw [this, pow_succ]
        have h1 : (5 / 4 : ℝ) ^ 21 * (4 / 5 : ℝ) ^ 21 = 1 := by rw [← mul_pow]; norm_num
        linear_combination (-(0.001145 : ℝ) * (4 / 5 : ℝ) ^ (s - 21)) * h1
    _ ≤ (3 / 4) * ((3 / 4 : ℝ) ^ 21 / (1 - 3 / 4)) + 0.001145 * (5 / 4 : ℝ) ^ 21 * ((4 / 5 : ℝ) ^ 21 / (1 - 4 / 5)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)) (by norm_num)
        · exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)) (by norm_num)
    _ ≤ 0.013 := by norm_num

/-- **the series**: `Σ_{9 ≤ s < S} G(s) ≤ 0.1919888` for every `S` -/
theorem sum_G_le (S : ℕ) : ∑ s ∈ Ico 9 S, G s ≤ 0.1789888 + 0.013 := by
  calc ∑ s ∈ Ico 9 S, G s ≤ ∑ s ∈ Ico 9 (max S 21), G s :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (le_max_left _ _)) (fun s _ _ => G_nonneg s)
    _ = ∑ s ∈ Ico 9 21, G s + ∑ s ∈ Ico 21 (max S 21), G s :=
        (sum_Ico_consecutive _ (by norm_num) (le_max_right _ _)).symm
    _ ≤ 0.1789888 + 0.013 := add_le_add sum_explicit (sum_tail _)

end E7.FermatSeries

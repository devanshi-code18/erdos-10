import E7.Cyclo4b

/-!
# E7 / Theorem 10.4, `k = 4`: the limit `c₄ = 3/7`
-/

open Finset

namespace E7.Cyclo4

/-- `#QdR(M,ρ₁,ρ₂,ρ₃,H)/#Qd(H) → 1/M³` -/
theorem tendsto_QdR (M ρ₁ ρ₂ ρ₃ : ℕ) (hM : 0 < M) (h1 : ρ₁ < M) (h2 : ρ₂ < M) (h3 : ρ₃ < M) :
    Filter.Tendsto (fun H => ((QdR M ρ₁ ρ₂ ρ₃ H).card : ℝ) / (Qd H).card) Filter.atTop
      (nhds (1 / (M : ℝ) ^ 3)) := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  set lo : ℕ → ℝ := fun H => (1 / (M : ℝ) ^ 3) * (1 - 4 * M / H) ^ 4
  set hi : ℕ → ℝ := fun H => (1 / (M : ℝ) ^ 3) * ((H + 4 * M) / ((H : ℝ) - 3)) ^ 4
  have hlo : Filter.Tendsto lo Filter.atTop (nhds (1 / (M : ℝ) ^ 3)) := by
    have : Filter.Tendsto (fun H : ℕ => (1 - 4 * (M : ℝ) / H)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have := (this.pow 4).const_mul (1 / (M : ℝ) ^ 3)
    rw [sub_zero, one_pow, mul_one] at this; exact this
  have hhi : Filter.Tendsto hi Filter.atTop (nhds (1 / (M : ℝ) ^ 3)) := by
    have : Filter.Tendsto (fun H : ℕ => ((H : ℝ) + 4 * M) / ((H : ℝ) - 3)) Filter.atTop (nhds 1) := by
      have h' : Filter.Tendsto (fun H : ℕ => (1 + 4 * (M : ℝ) / H) / (1 - 3 / H)) Filter.atTop
          (nhds ((1 + 0) / (1 - 0))) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div
          (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)) (by norm_num)
      rw [show ((1:ℝ) + 0) / (1 - 0) = 1 by norm_num] at h'
      apply h'.congr'
      filter_upwards [Filter.eventually_ge_atTop 4] with H hH
      have : (4:ℝ) ≤ H := by exact_mod_cast hH
      have hH0 : (H : ℝ) ≠ 0 := by linarith
      have hH3 : (H : ℝ) - 3 ≠ 0 := by linarith
      field_simp
    have := (this.pow 4).const_mul (1 / (M : ℝ) ^ 3)
    rw [one_pow, mul_one] at this; exact this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [Filter.eventually_ge_atTop (4 * M + 3)] with H hH
    set m := H / M
    have hm : M * m ≤ H := Nat.mul_div_le H M
    have hm2 : H < M * (m + 1) := by
      have := Nat.lt_mul_div_succ H hM; simp only [m]; linarith [Nat.mul_comm M (H / M + 1)]
    have hHr : (4 * (M : ℝ) + 3) ≤ H := by exact_mod_cast hH
    have hc1 := lower_count4 M ρ₁ ρ₂ ρ₃ m hM h1 h2 h3
    have hc2 := card_le_card (QdR_mono M ρ₁ ρ₂ ρ₃ hm)
    have hT := choose4_bounds H (by omega)
    rw [← card_Qd_eq] at hT
    have hm3 : 3 ≤ m := (Nat.le_div_iff_mul_le hM).mpr (by nlinarith)
    have hTm := choose4_bounds m hm3
    rw [← card_Qd_eq] at hTm
    have hmr : (H : ℝ) / M - 1 ≤ m := by
      have : (H : ℝ) < M * (m + 1) := by exact_mod_cast hm2
      rw [div_sub_one hMr.ne', div_le_iff₀ hMr]; linarith
    have hTpos : (0 : ℝ) < (Qd H).card := by
      have : (0:ℝ) < ((H : ℝ) - 3) ^ 4 / 24 := by apply div_pos _ (by norm_num); apply pow_pos; linarith
      linarith [hT.1]
    simp only [lo]
    rw [le_div_iff₀ hTpos]
    have hcnt : (M : ℝ) * (((m : ℝ) - 3) ^ 4 / 24) ≤ (QdR M ρ₁ ρ₂ ρ₃ H).card := by
      have : (M : ℝ) * (Qd m).card ≤ (QdR M ρ₁ ρ₂ ρ₃ H).card := by exact_mod_cast hc1.trans hc2
      have := mul_le_mul_of_nonneg_left hTm.1 hMr.le
      linarith
    have hx : (H : ℝ) - 4 * M ≤ M * ((m : ℝ) - 3) := by
      have := mul_le_mul_of_nonneg_left hmr hMr.le
      rw [mul_sub, mul_div_cancel₀ _ hMr.ne'] at this; nlinarith
    have hx0 : 0 ≤ (H : ℝ) - 4 * M := by linarith
    have hH0 : (H : ℝ) ≠ 0 := by linarith
    have key : 1 / (M : ℝ) ^ 3 * (1 - 4 * M / H) ^ 4 * ((H : ℝ) ^ 4 / 24) = M * (((H : ℝ) - 4 * M) / M) ^ 4 / 24 := by
      field_simp
    have hpow : (((H : ℝ) - 4 * M) / M) ^ 4 ≤ ((m : ℝ) - 3) ^ 4 := by
      apply pow_le_pow_left₀ (div_nonneg hx0 hMr.le)
      rw [div_le_iff₀ hMr]; linarith
    calc 1 / (M : ℝ) ^ 3 * (1 - 4 * M / H) ^ 4 * (Qd H).card
        ≤ 1 / (M : ℝ) ^ 3 * (1 - 4 * M / H) ^ 4 * ((H : ℝ) ^ 4 / 24) :=
          mul_le_mul_of_nonneg_left hT.2 (by positivity)
      _ = M * (((H : ℝ) - 4 * M) / M) ^ 4 / 24 := key
      _ ≤ M * (((m : ℝ) - 3) ^ 4 / 24) := by
          rw [mul_div_assoc]; apply mul_le_mul_of_nonneg_left _ hMr.le
          exact div_le_div_of_nonneg_right hpow (by norm_num)
      _ ≤ _ := hcnt
  · filter_upwards [Filter.eventually_ge_atTop (4 * M + 4)] with H hH
    set m := H / M
    have hm2 : H ≤ M * (m + 1) := by
      have := Nat.lt_mul_div_succ H hM; simp only [m]; linarith [Nat.mul_comm M (H / M + 1)]
    have hHr : (4 * (M : ℝ) + 4) ≤ H := by exact_mod_cast hH
    have hc1 := upper_count4 M ρ₁ ρ₂ ρ₃ (m + 1) hM
    have hc2 := card_le_card (QdR_mono M ρ₁ ρ₂ ρ₃ hm2)
    have hT := choose4_bounds H (by omega)
    rw [← card_Qd_eq] at hT
    have hTm := choose4_bounds (m + 1 + 3) (Nat.le_add_left 3 (m + 1))
    rw [← card_Qd_eq] at hTm
    have hmr : (m : ℝ) ≤ (H : ℝ) / M := by
      rw [le_div_iff₀ hMr]; have := Nat.div_mul_le_self H M; exact_mod_cast this
    have hTpos : (0 : ℝ) < (Qd H).card := by
      have : (0:ℝ) < ((H : ℝ) - 3) ^ 4 / 24 := by apply div_pos _ (by norm_num); apply pow_pos; linarith
      linarith [hT.1]
    simp only [hi]
    rw [div_le_iff₀ hTpos]
    have hcnt : ((QdR M ρ₁ ρ₂ ρ₃ H).card : ℝ) ≤ M * ((((m + 1 + 3 : ℕ) : ℝ)) ^ 4 / 24) := by
      have : ((QdR M ρ₁ ρ₂ ρ₃ H).card : ℝ) ≤ M * (Qd (m + 1 + 3)).card := by exact_mod_cast hc2.trans hc1
      have := mul_le_mul_of_nonneg_left hTm.2 hMr.le
      linarith
    have hH3 : (0:ℝ) < (H : ℝ) - 3 := by linarith
    have key : 1 / (M : ℝ) ^ 3 * (((H : ℝ) + 4 * M) / ((H : ℝ) - 3)) ^ 4 * (((H : ℝ) - 3) ^ 4 / 24) =
        M * (((H : ℝ) + 4 * M) / M) ^ 4 / 24 := by
      field_simp
    have hpow : (((m + 1 + 3 : ℕ) : ℝ)) ^ 4 ≤ (((H : ℝ) + 4 * M) / M) ^ 4 := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      rw [le_div_iff₀ hMr]
      have := mul_le_mul_of_nonneg_right hmr hMr.le
      rw [div_mul_cancel₀ _ hMr.ne'] at this
      nlinarith
    calc ((QdR M ρ₁ ρ₂ ρ₃ H).card : ℝ) ≤ M * ((((m + 1 + 3 : ℕ) : ℝ)) ^ 4 / 24) := hcnt
      _ ≤ M * ((((H : ℝ) + 4 * M) / M) ^ 4 / 24) := by
          apply mul_le_mul_of_nonneg_left _ hMr.le
          exact div_le_div_of_nonneg_right hpow (by norm_num)
      _ = 1 / (M : ℝ) ^ 3 * (((H : ℝ) + 4 * M) / ((H : ℝ) - 3)) ^ 4 * (((H : ℝ) - 3) ^ 4 / 24) := by
          rw [key]; ring
      _ ≤ 1 / (M : ℝ) ^ 3 * (((H : ℝ) + 4 * M) / ((H : ℝ) - 3)) ^ 4 * (Qd H).card :=
          mul_le_mul_of_nonneg_left hT.1 (by positivity)

end E7.Cyclo4

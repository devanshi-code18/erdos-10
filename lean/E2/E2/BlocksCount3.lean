import E2.BlocksCount2

/-!
# Theorem 10.22, counting bound: the asymptotic form

For `0 < η < 1/3` and every `δ > 0`, eventually in `T`:
`#{k < 2^T − 1 : |S| ≥ T^{1−η}} ≤ 2^T exp(−T^{1−2η−δ})` (`count_asymp`), from `count_S` with
`m = ⌈η log₂ T⌉ + 4`, `n = ⌊T/m⌋ − 1`: `2^m ≤ 32 T^η`, `n τ'²/2 ≥ T^{1−2η}/(64 L)` with
`L = log₂ T + 5 ≥ m`, and `L + 23 T^η + T^{1−2η−δ} ≤ T^{1−2η}/(64 L)` for large `T`.
-/

open Finset Real Filter

namespace Erdos10.E2.BlocksCount

open Erdos10.E2.Blocks

/-- Polylogarithms are eventually below every positive power. -/
theorem ev_L (s C : ℝ) (hs : 0 < s) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, C * (Real.logb 2 x + 5) ^ 2 ≤ x ^ s := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ho := (isLittleO_log_rpow_rpow_atTop 2 hs)
  set c : ℝ := Real.log 2 ^ 2 / (4 * C + 4)
  have hc : 0 < c := by positivity
  have h1 := ho.def hc
  have h2 : ∀ᶠ x : ℝ in atTop, 100 * C + 1 ≤ x ^ s / 2 := by
    have := (tendsto_rpow_atTop hs).eventually_ge_atTop (2 * (100 * C + 1))
    filter_upwards [this] with x hx
    linarith
  filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with x hx1 hx2 hx3
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx3
  have hxs : 0 < x ^ s := Real.rpow_pos_of_pos (by linarith) s
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
    abs_of_pos hxs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hx1
  have hlb : Real.logb 2 x = Real.log x / Real.log 2 := rfl
  have hsq : (Real.logb 2 x + 5) ^ 2 ≤ 2 * (Real.log x / Real.log 2) ^ 2 + 50 := by
    rw [hlb]; nlinarith [sq_nonneg (Real.log x / Real.log 2 - 5)]
  have hq : (Real.log x / Real.log 2) ^ 2 = Real.log x ^ 2 / Real.log 2 ^ 2 := by rw [div_pow]
  have h3 : 2 * C * (Real.log x ^ 2 / Real.log 2 ^ 2) ≤ x ^ s / 2 := by
    have : Real.log x ^ 2 / Real.log 2 ^ 2 ≤ x ^ s / (4 * C + 4) := by
      rw [div_le_iff₀ (by positivity)]
      calc Real.log x ^ 2 ≤ c * x ^ s := hx1
        _ = x ^ s / (4 * C + 4) * Real.log 2 ^ 2 := by simp only [c]; ring
    calc 2 * C * (Real.log x ^ 2 / Real.log 2 ^ 2) ≤ 2 * C * (x ^ s / (4 * C + 4)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ x ^ s / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  calc C * (Real.logb 2 x + 5) ^ 2 ≤ C * (2 * (Real.log x / Real.log 2) ^ 2 + 50) :=
        mul_le_mul_of_nonneg_left hsq hC
    _ = 2 * C * (Real.log x ^ 2 / Real.log 2 ^ 2) + 50 * C := by rw [hq]; ring
    _ ≤ x ^ s := by linarith

theorem ev_L_nat (s C : ℝ) (hs : 0 < s) (hC : 0 ≤ C) :
    ∀ᶠ T : ℕ in atTop, C * (Real.logb 2 T + 5) ^ 2 ≤ (T : ℝ) ^ s :=
  tendsto_natCast_atTop_atTop.eventually (ev_L s C hs hC)

/-- **Theorem 10.22, counting bound** (`e = 2^T − 1`, `0 < η < 1/3`): for every `δ > 0`,
eventually `#{k mod e : |S| ≥ T^{1−η}} ≤ 2^T exp(−T^{1−2η−δ})`. -/
theorem count_asymp (hB : BHC) (η δ : ℝ) (hη0 : 0 < η) (hη : η < 1 / 3) (hδ : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, (((range (2 ^ T - 1)).filter fun k : ℕ =>
        (T : ℝ) ^ (1 - η) ≤ ‖S (k : ℤ) (2 ^ T - 1) T‖).card : ℝ) ≤
      2 ^ T * Real.exp (-((T : ℝ) ^ (1 - 2 * η - δ))) := by
  set δ' := min δ ((1 - 3 * η) / 2) with hδ'def
  have hδ'0 : 0 < δ' := lt_min hδ (by linarith)
  have hδ'le : δ' ≤ δ := min_le_left _ _
  filter_upwards [ev_L_nat 1 4 one_pos (by norm_num), ev_L_nat (1 - η) 16 (by linarith) (by norm_num),
    ev_L_nat δ' 192 hδ'0 (by norm_num), ev_L_nat (1 - 3 * η) 4416 (by linarith) (by norm_num),
    ev_L_nat (1 - 2 * η) 192 (by linarith) (by norm_num), eventually_ge_atTop 2]
    with T h1 h2 h3 h4 h5 h6
  have : NeZero T := ⟨by omega⟩
  have hT : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  set L := Real.logb 2 T + 5 with hLdef
  have hlogb : 0 ≤ Real.logb 2 T := Real.logb_nonneg (by norm_num) hT1
  have hL5 : 5 ≤ L := by linarith
  have hLL : L ≤ L ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  set m := ⌈η * Real.logb 2 T⌉₊ + 4 with hmdef
  clear_value m
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ η * Real.logb 2 T by positivity)
  have hm_le : (m : ℝ) ≤ η * Real.logb 2 T + 5 := by
    simp only [hmdef]; push_cast; linarith
  have hm_L : (m : ℝ) ≤ L := by
    have : η * Real.logb 2 T ≤ Real.logb 2 T := mul_le_of_le_one_left hlogb (by linarith)
    linarith
  have hm_ge : η * Real.logb 2 T + 4 ≤ m := by
    simp only [hmdef]; push_cast; linarith [Nat.le_ceil (η * Real.logb 2 T)]
  have hm1 : 1 ≤ m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  -- `T ≥ 4m`
  have hT4m : 4 * m ≤ T := by
    have : (4 : ℝ) * m ≤ T := by
      rw [Real.rpow_one] at h1
      linarith
    exact_mod_cast this
  set n := T / m - 1 with hndef
  clear_value n
  have hTm : 4 ≤ T / m := by
    rw [Nat.le_div_iff_mul_le (by omega)]; linarith
  have hn : 0 < n := by omega
  have hmn : m * (n + 1) ≤ T := by
    rw [show n + 1 = T / m by omega]; exact Nat.mul_div_le T m
  have hrest : T - m * n ≤ 2 * m := by
    have h1' : m * (T / m) + T % m = T := Nat.div_add_mod T m
    have h2' : T % m < m := Nat.mod_lt T (by omega)
    have h3' : m * n + m = m * (T / m) := by rw [hndef, ← Nat.mul_succ]; congr 1; omega
    omega
  -- `4m/T ≤ T^{-η}/4`
  have hTη : (T : ℝ) ^ (1 - η) = T * (T : ℝ) ^ (-η) := by
    rw [show (1 : ℝ) - η = 1 + -η by ring, Real.rpow_add hT, Real.rpow_one]
  have hq : 4 * m / T ≤ (T : ℝ) ^ (-η) / 4 := by
    rw [div_le_div_iff₀ hT (by norm_num)]
    have h16 : (16 : ℝ) * m ≤ T * (T : ℝ) ^ (-η) := by rw [← hTη]; linarith
    linarith
  have hτ : 4 * m / T ≤ (T : ℝ) ^ (-η) / 2 := by
    have : 0 < (T : ℝ) ^ (-η) := Real.rpow_pos_of_pos hT _
    linarith
  have hc := count_S hB T m n hm1 hn hmn hrest η hη0.le hm_ge hτ
  refine hc.trans ?_
  -- the exponent
  set τ' := (T : ℝ) ^ (-η) / 2 - 4 * m / T
  have hTe : 0 < (T : ℝ) ^ (-η) := Real.rpow_pos_of_pos hT _
  have hτ' : (T : ℝ) ^ (-η) / 4 ≤ τ' := by simp only [τ']; linarith
  have hn' : (T : ℝ) / (2 * m) ≤ n := by
    have h' : (T : ℝ) < (T / m : ℕ) * m + m := by
      have := Nat.lt_div_mul_add (a := T) (b := m) (by omega)
      exact_mod_cast this
    have : (n : ℝ) = ((T / m : ℕ) : ℝ) - 1 := by
      rw [hndef, Nat.cast_sub (by omega)]; simp
    rw [this]
    have h4 : (4 : ℝ) * m ≤ T := by exact_mod_cast hT4m
    rw [div_le_iff₀ (by positivity)]
    have e : (((T / m : ℕ) : ℝ) - 1) * (2 * m) = 2 * (((T / m : ℕ) : ℝ) * m) - 2 * m := by ring
    rw [e]
    generalize ((T / m : ℕ) : ℝ) = Y at h' ⊢
    generalize (m : ℝ) = M at h' h4 ⊢
    generalize (T : ℝ) = TT at h' h4 ⊢
    linarith
  have hT2η : (T : ℝ) * ((T : ℝ) ^ (-η)) ^ 2 = (T : ℝ) ^ (1 - 2 * η) := by
    rw [show (1 : ℝ) - 2 * η = 1 + (-η + -η) by ring, Real.rpow_add hT, Real.rpow_add hT,
      Real.rpow_one, sq]
  have hX : (T : ℝ) ^ (1 - 2 * η) / (64 * L) ≤ n * τ' ^ 2 / 2 := by
    have hτ2 : ((T : ℝ) ^ (-η)) ^ 2 / 16 ≤ τ' ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hτ' 2
      linarith [show ((T : ℝ) ^ (-η) / 4) ^ 2 = ((T : ℝ) ^ (-η)) ^ 2 / 16 by ring]
    have : (T : ℝ) / (2 * m) * (((T : ℝ) ^ (-η)) ^ 2 / 16) / 2 ≤ n * τ' ^ 2 / 2 := by
      have := mul_le_mul hn' hτ2 (by positivity) (by positivity)
      linarith
    refine le_trans ?_ this
    rw [show (T : ℝ) / (2 * m) * (((T : ℝ) ^ (-η)) ^ 2 / 16) / 2 =
      (T : ℝ) * ((T : ℝ) ^ (-η)) ^ 2 / (64 * m) by field_simp; ring, hT2η]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  -- `2^m ≤ 32 T^η`
  have h2m : (2 : ℝ) ^ m ≤ 32 * (T : ℝ) ^ η := by
    have h16 : (2 : ℝ) ^ (η * Real.logb 2 T + 5) = 32 * (T : ℝ) ^ η := by
      rw [show η * Real.logb 2 T + 5 = Real.logb 2 T * η + 5 by ring,
        Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num)
        (by norm_num) hT]
      norm_num; ring
    rw [← h16, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le
  -- the three small terms
  have hA : (T : ℝ) ^ (1 - 2 * η - δ') ≤ (T : ℝ) ^ (1 - 2 * η) / (192 * L) := by
    have he : (T : ℝ) ^ (1 - 2 * η - δ') * (T : ℝ) ^ δ' = (T : ℝ) ^ (1 - 2 * η) := by
      rw [← Real.rpow_add hT]; ring_nf
    rw [le_div_iff₀ (by positivity), ← he]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hB' : 23 * (T : ℝ) ^ η ≤ (T : ℝ) ^ (1 - 2 * η) / (192 * L) := by
    have he : (T : ℝ) ^ η * (T : ℝ) ^ (1 - 3 * η) = (T : ℝ) ^ (1 - 2 * η) := by
      rw [← Real.rpow_add hT]; ring_nf
    rw [le_div_iff₀ (by positivity), ← he]
    have hTη0 : 0 < (T : ℝ) ^ η := Real.rpow_pos_of_pos hT _
    calc 23 * (T : ℝ) ^ η * (192 * L) = (T : ℝ) ^ η * (4416 * L) := by ring
      _ ≤ (T : ℝ) ^ η * (T : ℝ) ^ (1 - 3 * η) := mul_le_mul_of_nonneg_left (by linarith) hTη0.le
  have hC : L ≤ (T : ℝ) ^ (1 - 2 * η) / (192 * L) := by
    rw [le_div_iff₀ (by positivity)]
    calc L * (192 * L) = 192 * L ^ 2 := by ring
      _ ≤ _ := h5
  -- assemble
  have hl2 : Real.log 2 < 0.6932 := by have := Real.log_two_lt_d9; linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogm : Real.log m ≤ L := by
    have := Real.log_le_sub_one_of_pos hmr
    linarith
  have hbig : (m : ℝ) * 2 ^ (2 ^ m) * Real.exp (-(n * τ' ^ 2 / 2)) ≤
      Real.exp (-((T : ℝ) ^ (1 - 2 * η - δ'))) := by
    have e1 : (m : ℝ) = Real.exp (Real.log m) := (Real.exp_log hmr).symm
    have e2 : (2 : ℝ) ^ (2 ^ m) = Real.exp ((2 ^ m : ℕ) * Real.log 2) := by
      rw [← Real.log_rpow (by norm_num), Real.exp_log (by positivity), Real.rpow_natCast]
    rw [e1, e2, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have : ((2 ^ m : ℕ) : ℝ) * Real.log 2 ≤ 23 * (T : ℝ) ^ η := by
      push_cast
      have hTη0 : 0 < (T : ℝ) ^ η := Real.rpow_pos_of_pos hT _
      calc (2 : ℝ) ^ m * Real.log 2 ≤ (32 * (T : ℝ) ^ η) * 0.6932 :=
            mul_le_mul h2m hl2.le hl2'.le (by positivity)
        _ ≤ 23 * (T : ℝ) ^ η := by linarith
    have h3 : (T : ℝ) ^ (1 - 2 * η) / (64 * L) = 3 * ((T : ℝ) ^ (1 - 2 * η) / (192 * L)) := by
      field_simp; ring
    linarith
  have hfin : Real.exp (-((T : ℝ) ^ (1 - 2 * η - δ'))) ≤ Real.exp (-((T : ℝ) ^ (1 - 2 * η - δ))) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  calc (m : ℝ) * 2 ^ T * 2 ^ (2 ^ m) * Real.exp (-(n * τ' ^ 2 / 2))
      = 2 ^ T * ((m : ℝ) * 2 ^ (2 ^ m) * Real.exp (-(n * τ' ^ 2 / 2))) := by ring
    _ ≤ 2 ^ T * Real.exp (-((T : ℝ) ^ (1 - 2 * η - δ'))) :=
        mul_le_mul_of_nonneg_left hbig (by positivity)
    _ ≤ 2 ^ T * Real.exp (-((T : ℝ) ^ (1 - 2 * η - δ))) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)

end Erdos10.E2.BlocksCount

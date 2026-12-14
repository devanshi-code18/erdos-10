import E6.SignedCount

/-!
# Power-scale bounds for the signed count

`bitLength X = ⌊ℓ − √ℓ⌋₊`, `ℓ = log₂ X`.
* `bitLength_gt`, `bitLength_le`: `ℓ − √ℓ − 1 < bitLength X ≤ ℓ − √ℓ` (the latter for `X ≥ 1`).
* `exceptional_scale`: `C X^{1.5001} 2^{−0.501 bitLength X} ≤ ε X` eventually, since the exponent is
  `≤ 0.9991 ℓ + 0.501 √ℓ + 0.501` and `√ℓ = o(ℓ)`.
* `eventually_bitLength_pos`, `eventually_jumps_lt`: `0 < bitLength X` and `2^{bitLength X} < ⌊X⌋₊`.
-/

namespace Erdos10.Explicit.Signed

open Filter Real

noncomputable section

lemma bitLength_gt (X : ℝ) :
    Real.logb 2 X - Real.sqrt (Real.logb 2 X) - 1 < (bitLength X : ℝ) := by
  unfold bitLength
  have := Nat.lt_floor_add_one (Real.logb 2 X - Real.sqrt (Real.logb 2 X))
  linarith

lemma bitLength_le (X : ℝ) (h : 1 ≤ Real.logb 2 X) :
    (bitLength X : ℝ) ≤ Real.logb 2 X - Real.sqrt (Real.logb 2 X) := by
  unfold bitLength
  apply Nat.floor_le
  have hl : 0 ≤ Real.logb 2 X := by linarith
  have hs : Real.sqrt (Real.logb 2 X) ≤ Real.logb 2 X := by
    rw [Real.sqrt_le_left hl]; nlinarith
  linarith

/-- `X ≥ 2^N` gives `ℓ ≥ N`. -/
lemma logb_ge_of_ge (X : ℝ) (N : ℕ) (hX : (2 : ℝ) ^ N ≤ X) : (N : ℝ) ≤ Real.logb 2 X := by
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) h2 hX
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this

lemma eventually_logb_ge (N : ℕ) : ∀ᶠ X : ℝ in atTop, (N : ℝ) ≤ Real.logb 2 X ∧ 0 < X := by
  filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ N)] with X hX
  exact ⟨logb_ge_of_ge X N hX, lt_of_lt_of_le (by positivity) hX⟩

theorem eventually_bitLength_pos : ∀ᶠ X : ℝ in atTop, 0 < bitLength X := by
  filter_upwards [eventually_logb_ge 4] with X ⟨hl, _⟩
  have hl' : (4 : ℝ) ≤ Real.logb 2 X := by exact_mod_cast hl
  have hs : Real.sqrt (Real.logb 2 X) ≤ Real.logb 2 X / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have := bitLength_gt X
  have : (0 : ℝ) < bitLength X := by linarith
  exact_mod_cast this

theorem eventually_jumps_lt : ∀ᶠ X : ℝ in atTop, (2 ^ (bitLength X) : ℕ) < ⌊X⌋₊ := by
  filter_upwards [eventually_logb_ge 1] with X ⟨hl, hX0⟩
  have hl' : (1 : ℝ) ≤ Real.logb 2 X := by exact_mod_cast hl
  have hX1 : 1 ≤ X := by
    have := Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hX0
    rw [← this]; exact Real.one_le_rpow (by norm_num) (by linarith)
  have hX2 : 2 ≤ X := by
    have := Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hX0
    rw [← this]
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
      _ ≤ 2 ^ Real.logb 2 X := Real.rpow_le_rpow_of_exponent_le (by norm_num) hl'
  set ℓ := Real.logb 2 X
  have hs1 : 1 ≤ Real.sqrt ℓ := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hB := bitLength_le X hl'
  have hpow : ((2 ^ (bitLength X) : ℕ) : ℝ) ≤ X / 2 := by
    push_cast
    rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ ((bitLength X : ℕ) : ℝ) ≤ 2 ^ (ℓ - Real.sqrt ℓ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hB
      _ ≤ 2 ^ (ℓ - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = X / 2 := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) hX0]
  have hfl : X / 2 < (⌊X⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one X
    linarith
  exact_mod_cast lt_of_le_of_lt hpow hfl

/-- **Exceptional-set scale.** -/
theorem exceptional_scale (C : ℝ) (hC : 0 ≤ C) : ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
    C * X ^ (15001 / 10000 : ℝ) * Real.exp (-(501 / 1000 * Real.log 2) * (bitLength X : ℝ)) ≤ ε * X := by
  intro ε hε
  rcases hC.eq_or_lt with hC0 | hCpos
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [← hC0, zero_mul, zero_mul]; positivity
  set K := Real.logb 2 C - Real.logb 2 ε + 501 / 1000 with hK
  set S0 : ℝ := 600 + 2000 * |K| with hS0
  filter_upwards [eventually_logb_ge ⌈S0 ^ 2⌉₊] with X ⟨hl, hX0⟩
  set ℓ := Real.logb 2 X with hℓ
  have hl' : S0 ^ 2 ≤ ℓ := (Nat.le_ceil _).trans hl
  have hS0pos : 0 < S0 := by positivity
  have hℓ0 : 0 ≤ ℓ := le_trans (by positivity) hl'
  set s := Real.sqrt ℓ with hs
  have hsS : S0 ≤ s := by rw [hs, Real.le_sqrt hS0pos.le hℓ0]; exact hl'
  have hss : s ^ 2 = ℓ := Real.sq_sqrt hℓ0
  -- the key exponent inequality
  have hkey : 501 / 1000 * s + K ≤ 9 / 10000 * s ^ 2 := by
    have h1 : 2000 * |K| ≤ s - 600 := by linarith
    have h2 : 1 ≤ s := by linarith [abs_nonneg K]
    have h3 : 9 / 10000 * s * (s - 557) ≥ 9 / 10000 * 1 * (2000 * |K|) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by linarith) (by positivity)
        (by positivity)
    have h4 : K ≤ |K| := le_abs_self K
    have h5 : 9 / 10000 * s * (s - 557) = 9 / 10000 * s ^ 2 - 5013 / 10000 * s := by ring
    have h6 : 0 ≤ |K| := abs_nonneg K
    linarith
  -- rewrite everything in base 2
  have hX : X = 2 ^ ℓ := (Real.rpow_logb (by norm_num) (by norm_num) hX0).symm
  have hE : Real.exp (-(501 / 1000 * Real.log 2) * (bitLength X : ℝ)) = 2 ^ (-(501 / 1000) * (bitLength X : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
  have hXa : X ^ (15001 / 10000 : ℝ) = 2 ^ (15001 / 10000 * ℓ) := by
    rw [hX, ← Real.rpow_mul (by norm_num)]; ring_nf
  have hB := bitLength_gt X
  rw [hE, hXa, mul_assoc, ← Real.rpow_add (by norm_num)]
  have hexp : 15001 / 10000 * ℓ + -(501 / 1000) * (bitLength X : ℝ) ≤
      ℓ + Real.logb 2 ε - Real.logb 2 C := by
    have h1 : -(501 / 1000) * (bitLength X : ℝ) ≤ -(501 / 1000) * (ℓ - s - 1) := by
      have := hB; nlinarith
    have h2 : 501 / 1000 * s + (Real.logb 2 C - Real.logb 2 ε + 501 / 1000) ≤ 9 / 10000 * ℓ := by
      rw [← hss]; exact hkey
    linarith
  calc C * 2 ^ (15001 / 10000 * ℓ + -(501 / 1000) * (bitLength X : ℝ))
      ≤ C * 2 ^ (ℓ + Real.logb 2 ε - Real.logb 2 C) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) hC
    _ = ε * X := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hε, Real.rpow_logb (by norm_num) (by norm_num) hCpos,
          ← hX]
        field_simp

/-- `bitLength X / log₂ X → 1`. -/
theorem bitLength_ratio : Tendsto (fun X : ℝ => (bitLength X : ℝ) / Real.logb 2 X) atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set N : ℕ := ⌈(4 / δ) ^ 2⌉₊ + 1
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.1 (eventually_logb_ge N)
  refine ⟨max X0 1, fun X hX => ?_⟩
  obtain ⟨hl, hXpos⟩ := hX0 X (le_trans (le_max_left _ _) hX)
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  set ℓ := Real.logb 2 X
  have hN : (4 / δ) ^ 2 < (N : ℝ) := by
    have := Nat.le_ceil ((4 / δ) ^ 2); push_cast [N]; linarith
  have hlN : (4 / δ) ^ 2 < ℓ := lt_of_lt_of_le hN hl
  have hℓpos : 0 < ℓ := lt_of_le_of_lt (by positivity) hlN
  have hN1 : (1 : ℝ) ≤ N := by push_cast [N]; linarith [Nat.cast_nonneg (α := ℝ) ⌈(4 / δ) ^ 2⌉₊]
  have hℓ1 : 1 ≤ ℓ := le_trans hN1 hl
  have hsq : Real.sqrt ℓ < δ / 4 * ℓ := by
    have h4 : 4 / δ < Real.sqrt ℓ := by
      rw [Real.lt_sqrt (by positivity)]; exact hlN
    have hsl : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt hℓpos.le
    have hspos : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 hℓpos
    have : 4 < δ * Real.sqrt ℓ := by rwa [div_lt_iff₀ hδ, mul_comm] at h4
    nlinarith
  have h1 : 1 ≤ Real.sqrt ℓ := by rw [Real.le_sqrt (by norm_num) hℓpos.le]; linarith
  have hB1 := bitLength_gt X
  have hB2 := bitLength_le X hℓ1
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hℓpos]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hℓpos]
    nlinarith

/-- `log X / bitLength X → log 2`. -/
theorem log_div_bitLength : Tendsto (fun X : ℝ => Real.log X / (bitLength X : ℝ)) atTop
    (nhds (Real.log 2)) := by
  have h := (bitLength_ratio.inv₀ one_ne_zero).const_mul (Real.log 2)
  rw [inv_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_logb_ge 1, eventually_bitLength_pos] with X ⟨hl, hX0⟩ hB
  have hl' : (0 : ℝ) < Real.logb 2 X := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (by exact_mod_cast hl)
  have hB' : (0 : ℝ) < bitLength X := by exact_mod_cast hB
  have hlog : Real.log X = Real.logb 2 X * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [hlog, inv_div]
  field_simp

end

end Erdos10.Explicit.Signed

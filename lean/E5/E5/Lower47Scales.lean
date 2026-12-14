module

public import Mathlib

/-!
# Parameter scales for the lower bound

Take the integer parts of the logarithmic depth and the power-law modulus
scales. The strict slack in both exponent choices absorbs the floor losses
and the fixed constants in the lower-bound construction.
-/

@[expose] public section

namespace E5.Lower

open Filter

private theorem eventually_log_le_rpow {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ d * x ^ e := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), (isLittleO_log_rpow_atTop he).bound hd] with x hx h
  simpa only [Real.norm_of_nonneg (Real.log_nonneg hx),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) e)] using h

/-- The integer binary logarithm is at most the corresponding real logarithm. -/
theorem nat_log_two_le_real {X : ℕ} (hX : 0 < X) :
    (Nat.log 2 X : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
  have hpow : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hX.ne'
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog

private theorem le_nat_log_two {X n : ℕ} (hX : (0 : ℝ) < X)
    (hn : (n : ℝ) * Real.log 2 ≤ Real.log (X : ℝ)) : n ≤ Nat.log 2 X := by
  apply Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ))
  have hl : Real.log ((2 : ℝ) ^ n) ≤ Real.log (X : ℝ) := by
    simpa only [Real.log_pow] using hn
  have hp := Real.exp_le_exp.mpr hl
  rw [Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) _), Real.exp_log hX] at hp
  exact_mod_cast hp

private theorem floor_depth_lower {s t B D : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hB : 0 < B) (hD : 0 < D) (hslack : t ≤ (1 / B - 1 / D) * s) :
    s / (D * t) ≤ (⌊s / (B * t)⌋₊ : ℝ) := by
  have hdiff : 1 ≤ s / (B * t) - s / (D * t) := calc
    1 ≤ ((1 / B - 1 / D) * s) / t := by
      apply (le_div_iff₀ ht).mpr
      simpa only [one_mul] using hslack
    _ = _ := by field_simp [hB.ne', hD.ne', ht.ne']
  linarith only [Nat.lt_floor_add_one (s / (B * t)), hdiff]

private theorem depth_log_product {s t B d g : ℝ} (hs : 0 < s) (ht : 0 < t) (hB : 0 < B)
    (hd : d ≤ t) (hdsmall : d ≤ (g * B / 4) * t) (htsmall : t ≤ (g / 4) * s) :
    (2 * (s / (B * t)) + 1) * (t + d) ≤ (2 / B + g) * s := by
  have hsum : t + d ≤ t * (1 + g * B / 4) := by linarith only [hdsmall]
  have hslope : 2 * (s / (B * t)) * (t + d) ≤ (2 / B + g / 2) * s := calc
    _ ≤ 2 * (s / (B * t)) * (t * (1 + g * B / 4)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp [hB.ne', ht.ne']; ring
  have hrest : t + d ≤ (g / 2) * s := by linarith only [hd, htsmall]
  calc
    _ = 2 * (s / (B * t)) * (t + d) + (t + d) := by ring
    _ ≤ (2 / B + g / 2) * s + (g / 2) * s := add_le_add hslope hrest
    _ = _ := by ring

/-- The depth and modulus can be chosen jointly for every sufficiently large `X`. -/
theorem lower47_scales {η A C : ℝ} (hη : 0 < η) (hA : 1 ≤ A) (_hC : 0 ≤ C) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      1 ≤ Real.log (Real.log (Real.log (X : ℝ))) ∧
      (Nat.log 2 X : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 ∧
      ∃ K M : ℕ, 1 ≤ K ∧ 2 * K ≤ Nat.log 2 X ∧ 1 ≤ M ∧
        (2 * (K : ℝ) + 1) * (Real.log (A * (K : ℝ)) + 1) ≤
          (9 / 8 : ℝ) * Real.log (M : ℝ) - C ∧
        Real.log 32 + Real.log (X : ℝ) / (K : ℝ) + (M : ℝ) ^ 2 ≤
          (32 / 9 + η) * (Real.log (Real.log (Real.log (X : ℝ))) /
            Real.log (Real.log (X : ℝ))) * Real.log (X : ℝ) ∧
        Real.log 32 + Real.log (X : ℝ) / (K : ℝ) + (M : ℝ) ^ 2 ≤ Real.log (X : ℝ) / 3 := by
  let B : ℝ := 32 / 9 + η / 2
  let D : ℝ := B + η / 4
  let R : ℝ := 32 / 9 + η
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hBp : 0 < B := zero_lt_one.trans_le hB1
  have hDB : B < D := by dsimp [D]; linarith
  have hDp : 0 < D := hBp.trans hDB
  have hRp : 0 < R := by dsimp [R]; linarith
  have hcrit : (16 : ℝ) / (9 * B) < 1 / 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < 9 * B)).mpr
    dsimp [B]
    linarith
  obtain ⟨u, hu, huHalf⟩ := exists_between hcrit
  have hup : 0 < u := (by positivity : 0 < 16 / (9 * B)).trans hu
  have hmargin : 2 / B < (9 / 8 : ℝ) * u := by
    have h := (div_lt_iff₀ (by positivity : 0 < 9 * B)).mp hu
    apply (div_lt_iff₀ hBp).mpr
    nlinarith only [h]
  let q : ℝ := (2 / B + (9 / 8 : ℝ) * u) / 2
  let g : ℝ := q - 2 / B
  have hgp : 0 < g := by dsimp [g, q]; linarith only [hmargin]
  have hqp : 0 < (9 / 8 : ℝ) * u - q := by dsimp [q]; linarith only [hmargin]
  let d : ℝ := Real.log A + 1
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog32 : 0 < Real.log (32 : ℝ) := Real.log_pos (by norm_num)
  let ξ : ℝ := min (1 / B - 1 / D) (min (g / 4) (1 / (3 * R)))
  have hξ : 0 < ξ := lt_min (sub_pos.mpr (one_div_lt_one_div_of_lt hBp hDB))
    (lt_min (by positivity) (by positivity))
  let τ : ℝ := min ((η / 8) / Real.log 32) (1 / (2 * Real.log 2))
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  let L : ℕ → ℝ := fun X => Real.log (X : ℝ)
  let S : ℕ → ℝ := fun X => Real.log (L X)
  let T : ℕ → ℝ := fun X => Real.log (S X)
  have hn : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hn
  have hS : Tendsto S atTop atTop := Real.tendsto_log_atTop.comp hL
  have hT : Tendsto T atTop atTop := Real.tendsto_log_atTop.comp hS
  have hTu : ∀ᶠ X : ℕ in atTop, T X ≤ ξ * S X := by
    simpa only [T, Real.rpow_one] using hS.eventually (eventually_log_le_rpow hξ zero_lt_one)
  have hSu : ∀ᶠ X : ℕ in atTop, S X ≤ τ * L X := by
    simpa only [S, Real.rpow_one] using hL.eventually (eventually_log_le_rpow hτ zero_lt_one)
  have hSsmall : ∀ᶠ X : ℕ in atTop, S X ≤ (η / 8) * (L X) ^ (1 - 2 * u) :=
    hL.eventually (eventually_log_le_rpow (by positivity) (by linarith))
  have hMlarge := ((tendsto_rpow_atTop hup).comp hL).eventually_ge_atTop (2 : ℝ)
  let mS : ℝ := (C + (9 / 8 : ℝ) * Real.log 2) / ((9 / 8 : ℝ) * u - q)
  let mT : ℝ := max 1 (max d (d / (g * B / 4)))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1 : ℕ), hL.eventually_ge_atTop 1,
    hS.eventually_ge_atTop (max 1 mS), hT.eventually_ge_atTop mT, hTu, hSu, hSsmall, hMlarge]
    with X hX hl₁ hs₀ ht₀ hts hsl hslPower hm₀
  let l := L X
  let s := S X
  let t := T X
  have hlp : 0 < l := zero_lt_one.trans_le hl₁
  have hsp : 0 < s := zero_lt_one.trans_le ((le_max_left _ _).trans hs₀)
  have ht₁ : 1 ≤ t := (le_max_left _ _).trans ht₀
  have htp : 0 < t := zero_lt_one.trans_le ht₁
  have hBT : 0 < B * t := mul_pos hBp htp
  have hDT : 0 < D * t := mul_pos hDp htp
  have hBT₁ : 1 ≤ B * t := by
    simpa only [one_mul] using mul_le_mul hB1 ht₁ zero_le_one hBp.le
  have hα : t ≤ (1 / B - 1 / D) * s := hts.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hsp.le)
  have hβ : t ≤ (g / 4) * s := hts.trans
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hsp.le)
  have hγ : t ≤ (1 / (3 * R)) * s := hts.trans
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hsp.le)
  let K : ℕ := ⌊s / (B * t)⌋₊
  let M : ℕ := ⌊l ^ u⌋₊
  have hKlo : s / (D * t) ≤ (K : ℝ) := floor_depth_lower hsp htp hBp hDp hα
  have hKp : (0 : ℝ) < K := (div_pos hsp hDT).trans_le hKlo
  have hK₁ : 1 ≤ K := by exact_mod_cast (show 0 < K by exact_mod_cast hKp)
  have hKhi : (K : ℝ) ≤ s / (B * t) := Nat.floor_le (by positivity)
  have hKs : (K : ℝ) ≤ s := hKhi.trans (by
    apply (div_le_iff₀ hBT).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hBT₁ hsp.le)
  have hMhi : (M : ℝ) ≤ l ^ u := Nat.floor_le (Real.rpow_nonneg hlp.le _)
  have hMlo : l ^ u / 2 ≤ (M : ℝ) := by
    have hm₂ : 2 ≤ l ^ u := hm₀
    have hfloor : l ^ u < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hm₂, hfloor]
  have hMp : (0 : ℝ) < M := (div_pos (Real.rpow_pos_of_pos hlp _) (by norm_num)).trans_le hMlo
  have hM₁ : 1 ≤ M := by exact_mod_cast (show 0 < M by exact_mod_cast hMp)
  have hXr : (0 : ℝ) < X := by exact_mod_cast (zero_lt_one.trans_le hX)
  have hKlim : 2 * K ≤ Nat.log 2 X := by
    apply le_nat_log_two hXr
    have hs' : s ≤ (1 / (2 * Real.log 2)) * l := hsl.trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hlp.le)
    have hks' : (K : ℝ) ≤ (1 / (2 * Real.log 2)) * l := hKs.trans hs'
    calc
      ((2 * K : ℕ) : ℝ) * Real.log 2 = (K : ℝ) * (2 * Real.log 2) := by push_cast; ring
      _ ≤ ((1 / (2 * Real.log 2)) * l) * (2 * Real.log 2) :=
        mul_le_mul_of_nonneg_right hks' (by positivity)
      _ = l := by field_simp [hlog2.ne']
  have hd : d ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht₀
  have hdsmall : d ≤ (g * B / 4) * t := by
    have h : d / (g * B / 4) ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht₀
    simpa only [mul_comm t (g * B / 4)] using (div_le_iff₀ (by positivity : 0 < g * B / 4)).mp h
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hAK : 1 ≤ A * (K : ℝ) := hA.trans (by
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK₁
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hK' hAp.le)
  have hlogK : Real.log (A * (K : ℝ)) + 1 ≤ t + d := by
    rw [Real.log_mul hAp.ne' hKp.ne']
    have h : Real.log (K : ℝ) ≤ t := Real.log_le_log hKp hKs
    dsimp [d]
    linarith only [h]
  have hlogM : u * s - Real.log 2 ≤ Real.log (M : ℝ) := by
    have hpu := Real.rpow_pos_of_pos hlp u
    have h := Real.log_le_log (div_pos hpu (by norm_num)) hMlo
    rw [Real.log_div hpu.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_rpow hlp] at h
    exact h
  have hSlack : C + (9 / 8 : ℝ) * Real.log 2 ≤ s * ((9 / 8 : ℝ) * u - q) :=
    (div_le_iff₀ hqp).mp ((le_max_right _ _).trans hs₀)
  have hFirst : (2 * (K : ℝ) + 1) * (Real.log (A * (K : ℝ)) + 1) ≤
      (9 / 8 : ℝ) * Real.log (M : ℝ) - C := calc
    _ ≤ (2 * (s / (B * t)) + 1) * (t + d) := mul_le_mul
      (by linarith only [hKhi]) hlogK (by have := Real.log_nonneg hAK; linarith) (by positivity)
    _ ≤ (2 / B + g) * s := depth_log_product hsp htp hBp hd hdsmall hβ
    _ = q * s := by dsimp [g]; ring
    _ ≤ _ := by nlinarith only [hlogM, hSlack]
  have hKterm : l / (K : ℝ) ≤ D * (t / s) * l := calc
    _ ≤ l / (s / (D * t)) := div_le_div_of_nonneg_left hlp.le (div_pos hsp hDT) hKlo
    _ = _ := by rw [div_div_eq_mul_div]; ring
  have hMterm : (M : ℝ) ^ 2 ≤ (η / 8) * l / s := by
    have hpow : (l ^ u) ^ (2 : ℕ) = l ^ (2 * u) := by
      rw [mul_comm (2 : ℝ) u, Real.rpow_mul hlp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    refine ((pow_le_pow_left₀ (Nat.cast_nonneg M) hMhi 2).trans_eq hpow).trans ?_
    apply (le_div_iff₀ hsp).mpr
    calc
      _ ≤ l ^ (2 * u) * ((η / 8) * l ^ (1 - 2 * u)) :=
        mul_le_mul_of_nonneg_left hslPower (Real.rpow_nonneg hlp.le _)
      _ = (η / 8) * (l ^ (2 * u) * l ^ (1 - 2 * u)) := by ring
      _ = _ := by rw [← Real.rpow_add hlp, show 2 * u + (1 - 2 * u) = 1 by ring, Real.rpow_one]
  have h32term : Real.log 32 ≤ (η / 8) * l / s := by
    have hs' : s ≤ ((η / 8) / Real.log 32) * l := hsl.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hlp.le)
    apply (le_div_iff₀ hsp).mpr
    calc
      _ ≤ Real.log 32 * (((η / 8) / Real.log 32) * l) := mul_le_mul_of_nonneg_left hs' hlog32.le
      _ = _ := by field_simp [hlog32.ne']
  have hOther : Real.log 32 + (M : ℝ) ^ 2 ≤ (η / 4) * (t / s) * l := calc
    _ ≤ (η / 8) * l / s + (η / 8) * l / s := add_le_add h32term hMterm
    _ = 1 * ((η / 4) * l / s) := by ring
    _ ≤ t * ((η / 4) * l / s) := mul_le_mul_of_nonneg_right ht₁ (by positivity)
    _ = _ := by ring
  have hMain : Real.log 32 + l / (K : ℝ) + (M : ℝ) ^ 2 ≤ R * (t / s) * l := calc
    _ = l / (K : ℝ) + (Real.log 32 + (M : ℝ) ^ 2) := by ring
    _ ≤ D * (t / s) * l + (η / 4) * (t / s) * l := add_le_add hKterm hOther
    _ = _ := by dsimp [R, D, B]; ring
  have hThird : R * (t / s) * l ≤ l / 3 := calc
    _ ≤ (R * (1 / (3 * R))) * l := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ hsp).mpr hγ) hRp.le) hlp.le
    _ = _ := by field_simp [hRp.ne']
  exact ⟨ht₁, nat_log_two_le_real (zero_lt_one.trans_le hX), K, M, hK₁, hKlim, hM₁, hFirst,
    hMain, hMain.trans hThird⟩

end E5.Lower

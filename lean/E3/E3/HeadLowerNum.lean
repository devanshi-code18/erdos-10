import E3.HeadLowerAux

/-!
# Theorem 10.20, `OneStepLower`: numerical lemmas
-/

namespace E3

open Finset Real

lemma log_le_sqrt_of_ge (l : ℝ) (hl : 240 ≤ l) : Real.log (10 * l) ≤ Real.sqrt l := by
  have hl0 : 0 < l := by linarith
  have hs : 0 ≤ Real.sqrt l := Real.sqrt_nonneg l
  have h4 := Real.pow_div_factorial_le_exp (Real.sqrt l) hs 4
  have e : Real.sqrt l ^ 4 = l ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hl0.le]
  rw [e] at h4
  have h24 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h24] at h4
  have h10 : 10 * l ≤ Real.exp (Real.sqrt l) := by nlinarith
  calc Real.log (10 * l) ≤ Real.log (Real.exp (Real.sqrt l)) := Real.log_le_log (by positivity) h10
    _ = Real.sqrt l := Real.log_exp _

/-- The final combination of the lower recurrence. -/
lemma final_combine (U V Pq ε0 Tsum E1 E2 hP L l : ℝ) (hU0 : 0 ≤ U) (hV0 : 0 ≤ V) (hl : 0 < l)
    (hdet : Pq * U - Tsum - E2 ≤ hP) (hPq : V * (1 - ε0) ≤ Pq) (hε0 : ε0 ≤ 1 / l ^ 2)
    (hT : Tsum ≤ E1) (hE1 : E1 ≤ L / 2) (hE2 : E2 ≤ L / 2) (hL : L ≤ U * V / l ^ 2) :
    (1 - 2 / l ^ 2) * (U * V) ≤ hP := by
  have hl2 : 0 < l ^ 2 := by positivity
  have h1 : V * (1 - ε0) * U ≤ Pq * U := mul_le_mul_of_nonneg_right hPq hU0
  have h2 : U * V * ε0 ≤ U * V * (1 / l ^ 2) := mul_le_mul_of_nonneg_left hε0 (mul_nonneg hU0 hV0)
  have e1 : U * V * (1 / l ^ 2) = U * V / l ^ 2 := by ring
  have e2 : (1 - 2 / l ^ 2) * (U * V) = U * V - 2 * (U * V / l ^ 2) := by ring
  have e3 : V * (1 - ε0) * U = U * V - U * V * ε0 := by ring
  rw [e2]
  linarith

/-- `U(G_old) ≥ 2^{-C₀} l^{-C₀/2}`. -/
lemma Uold_lower (K : ℕ) (C₀ : ℝ) (hC₀ : 0 < C₀) (h5 : Bound5 K C₀) (old : Finset ℕ) (t : ℕ → ℕ)
    (l z0 : ℝ) (hl : 4 ≤ l) (hz0 : z0 = Real.exp (Real.sqrt l))
    (hold : ∀ p ∈ old, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z0) :
    (2 : ℝ) ^ (-C₀) * l ^ (-(C₀ / 2)) ≤ headProb K old t := by
  have hlpos : 0 < l := by linarith
  have hsq2 : 2 ≤ Real.sqrt l := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hl
  have hz0_3 : 3 ≤ z0 := by
    have := Real.add_one_le_exp (Real.sqrt l); rw [hz0]; linarith
  have h1 := h5 (max 3 z0) (le_max_left _ _) old t (fun p hp =>
    ⟨(hold p hp).1, (hold p hp).2.1, le_trans (hold p hp).2.2 (le_max_right _ _)⟩)
  have hL := lcmOrd_pos old (fun p hp => ⟨(hold p hp).1, (hold p hp).2.1⟩)
  have hLK : (0 : ℝ) < (lcmOrd old : ℝ) ^ K := by positivity
  have h2 : Real.log (3 * max 3 z0) ^ (-C₀) ≤ headProb K old t := by
    unfold headProb; rw [le_div_iff₀ hLK]; exact h1
  rw [max_eq_right hz0_3] at h2
  have h3 : Real.log (3 * z0) ≤ 2 * Real.sqrt l := by
    rw [Real.log_mul (by norm_num) (by positivity), hz0, Real.log_exp]
    have : Real.log 3 ≤ 2 := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    linarith
  have hlog3 : 0 < Real.log (3 * z0) := Real.log_pos (by linarith)
  have h4 : (2 * Real.sqrt l) ^ (-C₀) ≤ Real.log (3 * z0) ^ (-C₀) :=
    Real.rpow_le_rpow_of_nonpos hlog3 h3 (by linarith)
  have h5' : (2 * Real.sqrt l) ^ (-C₀) = (2 : ℝ) ^ (-C₀) * l ^ (-(C₀ / 2)) := by
    rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hlpos.le]
    ring_nf
  linarith

/-- The first error term. -/
lemma E1_bound (Cf Bm Cm CA CT C₀ cs l Y : ℝ) (hCf : 0 ≤ Cf) (hCA : 0 ≤ CA) (hCT : 0 ≤ CT)
    (hC₀ : 0 < C₀) (hcs : 0 < cs) (hl : 240 ≤ l) (hY : Y = l ^ (C₀ / 2 + 6))
    (hlS : 8 * ((1 + Cf) * (1 + |Bm| + |Cm|) * ((1 + CA) * (2 * CT + 1))) / cs + 1 ≤ l) :
    (1 + Cf) * (Real.log (10 * l) + Bm + |Cm|) *
        ((1 + CA) * (CT * (1 + Real.log (10 * l)) + 1) * (2 / Y) * (l / Real.log Y))
      ≤ cs / 2 * l ^ (-(C₀ / 2) - 3) := by
  set Cst := (1 + Cf) * (1 + |Bm| + |Cm|) * ((1 + CA) * (2 * CT + 1)) with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  have hlpos : 0 < l := by linarith
  have hlog10 := log_le_sqrt_of_ge l hl
  have hlog10' : 0 ≤ Real.log (10 * l) := Real.log_nonneg (by linarith)
  have hsqrt1 : 1 ≤ Real.sqrt l := by rw [Real.one_le_sqrt]; linarith
  have hsl : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt hlpos.le
  have hlY : l ≤ Y := by
    rw [hY]
    calc l = l ^ (1 : ℝ) := (Real.rpow_one l).symm
      _ ≤ l ^ (C₀ / 2 + 6) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hY0 : 0 < Y := by linarith
  have hlogY : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hA1 : Real.log (10 * l) + Bm + |Cm| ≤ (1 + |Bm| + |Cm|) * Real.sqrt l := by
    have : Bm ≤ |Bm| := le_abs_self _
    have h1 : |Bm| + |Cm| ≤ (|Bm| + |Cm|) * Real.sqrt l := by nlinarith [abs_nonneg Bm, abs_nonneg Cm]
    nlinarith
  have hA2 : (1 + CA) * (CT * (1 + Real.log (10 * l)) + 1) ≤ (1 + CA) * (2 * CT + 1) * Real.sqrt l := by
    have : CT * (1 + Real.log (10 * l)) + 1 ≤ (2 * CT + 1) * Real.sqrt l := by nlinarith
    calc (1 + CA) * (CT * (1 + Real.log (10 * l)) + 1) ≤ (1 + CA) * ((2 * CT + 1) * Real.sqrt l) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hA3 : l / Real.log Y ≤ l := div_le_self hlpos.le hlogY
  have hCw0 : 0 ≤ (1 + CA) * (CT * (1 + Real.log (10 * l)) + 1) := by positivity
  have h1 : (1 + Cf) * (Real.log (10 * l) + Bm + |Cm|) *
        ((1 + CA) * (CT * (1 + Real.log (10 * l)) + 1) * (2 / Y) * (l / Real.log Y))
      ≤ (1 + Cf) * ((1 + |Bm| + |Cm|) * Real.sqrt l) * (((1 + CA) * (2 * CT + 1) * Real.sqrt l) * (2 / Y) * l) := by
    have hX : 0 ≤ Real.log (10 * l) + Bm + |Cm| ∨ Real.log (10 * l) + Bm + |Cm| < 0 := le_or_gt _ _
    rcases hX with hX | hX
    · apply mul_le_mul (mul_le_mul_of_nonneg_left hA1 (by positivity)) _ (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hA2 (by positivity)) hA3 (by positivity) (by positivity)
    · have : (1 + Cf) * (Real.log (10 * l) + Bm + |Cm|) *
          ((1 + CA) * (CT * (1 + Real.log (10 * l)) + 1) * (2 / Y) * (l / Real.log Y)) ≤ 0 := by
        apply mul_nonpos_of_nonpos_of_nonneg
        · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hX.le
        · positivity
      have : 0 ≤ (1 + Cf) * ((1 + |Bm| + |Cm|) * Real.sqrt l) * (((1 + CA) * (2 * CT + 1) * Real.sqrt l) * (2 / Y) * l) := by
        positivity
      linarith
  have h2 : (1 + Cf) * ((1 + |Bm| + |Cm|) * Real.sqrt l) * (((1 + CA) * (2 * CT + 1) * Real.sqrt l) * (2 / Y) * l)
      = 2 * Cst * l ^ 2 / Y := by
    have e : (1 + Cf) * ((1 + |Bm| + |Cm|) * Real.sqrt l) * (((1 + CA) * (2 * CT + 1) * Real.sqrt l) * (2 / Y) * l)
        = 2 * Cst * (Real.sqrt l * Real.sqrt l) * l / Y := by rw [hCst]; ring
    rw [e, hsl]; ring
  have h3 : 2 * Cst * l ^ 2 / Y = 2 * Cst * l ^ (-(C₀ / 2) - 4) := by
    rw [hY]
    have : l ^ (-(C₀ / 2) - 4) = l ^ (2 : ℝ) / l ^ (C₀ / 2 + 6) := by
      rw [← Real.rpow_sub hlpos]; ring_nf
    rw [this, show (l ^ 2 : ℝ) = l ^ (2 : ℝ) by norm_cast]; ring
  have h4 : 2 * Cst * l ^ (-(C₀ / 2) - 4) ≤ cs / 2 * l ^ (-(C₀ / 2) - 3) := by
    have e : l ^ (-(C₀ / 2) - 4) = l ^ (-(C₀ / 2) - 3) * l⁻¹ := by
      rw [show -(C₀ / 2) - 4 = (-(C₀ / 2) - 3) + (-1) by ring, Real.rpow_add hlpos, Real.rpow_neg_one]
    rw [e]
    have hpos : 0 < l ^ (-(C₀ / 2) - 3) := by positivity
    have h5 : 2 * Cst * l⁻¹ ≤ cs / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hlpos]
      have h6 : 8 * Cst / cs ≤ l := by linarith
      rw [div_le_iff₀ hcs] at h6; nlinarith
    calc 2 * Cst * (l ^ (-(C₀ / 2) - 3) * l⁻¹) = (2 * Cst * l⁻¹) * l ^ (-(C₀ / 2) - 3) := by ring
      _ ≤ cs / 2 * l ^ (-(C₀ / 2) - 3) := mul_le_mul_of_nonneg_right h5 hpos.le
  linarith

/-- The second error term. -/
lemma E2_bound (C_N C₀ cs l : ℝ) (hcs : 0 < cs) (hl : 1 ≤ l) (hlN : 2 * |C_N| / cs + 1 ≤ l) :
    C_N / l ^ (C₀ / 2 + 4) ≤ cs / 2 * l ^ (-(C₀ / 2) - 3) := by
  have hlpos : 0 < l := by linarith
  have e : C_N / l ^ (C₀ / 2 + 4) = C_N * l⁻¹ * l ^ (-(C₀ / 2) - 3) := by
    have : l ^ (-(C₀ / 2) - 3) * l⁻¹ = (l ^ (C₀ / 2 + 4))⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hlpos, ← Real.rpow_neg hlpos.le]; ring_nf
    rw [div_eq_mul_inv, ← this]; ring
  rw [e]
  have hpos : 0 < l ^ (-(C₀ / 2) - 3) := by positivity
  have h1 : C_N * l⁻¹ ≤ cs / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hlpos]
    have h2 : 2 * |C_N| / cs ≤ l := by linarith
    rw [div_le_iff₀ hcs] at h2
    have := le_abs_self C_N
    nlinarith
  exact mul_le_mul_of_nonneg_right h1 hpos.le

end E3

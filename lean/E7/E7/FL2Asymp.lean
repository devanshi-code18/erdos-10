import E7.FL2Var4
import E7.FL2Measure

/-!
# E7 / 8.3 conjunct 2, piece P6 (asymptotic helpers)
-/

open Finset Filter Real

namespace E7.FL2

open Erdos10.Variance ArithmeticFunction

/-- `L(X) = ⌊log₂(X/4k)⌋ → ∞` -/
lemma box_ge (k : ℕ) (hk : 1 ≤ k) (M : ℕ) : ∀ᶠ X : ℕ in atTop, M ≤ Erdos10.E1.exponentBoxLength k X := by
  filter_upwards [eventually_ge_atTop (4 * k * 2 ^ M)] with X hX
  unfold Erdos10.E1.exponentBoxLength
  apply Nat.le_log_of_pow_le (by norm_num)
  rw [Nat.le_div_iff_mul_le (by omega)]
  linarith [mul_comm (4 * k) (2 ^ M)]

/-- `log(2X) ≤ log(16k) + L + 1` -/
lemma log_le_box (k X : ℕ) (hk : 1 ≤ k) (hX : 1 ≤ X) :
    Real.log (2 * X) ≤ Real.log (16 * k) + Erdos10.E1.exponentBoxLength k X + 1 := by
  set L := Erdos10.E1.exponentBoxLength k X
  have h1 : X / (4 * k) < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : X < 4 * k * 2 ^ (L + 1) := by
    have := Nat.lt_mul_div_succ X (show 0 < 4 * k by omega)
    have h3 : X / (4 * k) + 1 ≤ 2 ^ (L + 1) := h1
    calc X < 4 * k * (X / (4 * k) + 1) := this
      _ ≤ 4 * k * 2 ^ (L + 1) := Nat.mul_le_mul_left _ h3
  have h2r : (2 * X : ℝ) ≤ 16 * k * 2 ^ L := by
    have : ((X : ℕ) : ℝ) ≤ ((4 * k * 2 ^ (L + 1) : ℕ) : ℝ) := by exact_mod_cast h2.le
    push_cast at this; rw [pow_succ] at this; linarith
  have hX0 : (0:ℝ) < 2 * X := by have : (1:ℝ) ≤ X := by exact_mod_cast hX
                                 linarith
  calc Real.log (2 * X) ≤ Real.log (16 * k * 2 ^ L) := Real.log_le_log hX0 h2r
    _ = Real.log (16 * k) + L * Real.log 2 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    _ ≤ Real.log (16 * k) + L + 1 := by
        have := Real.log_two_lt_d9
        have hL : (0:ℝ) ≤ L := Nat.cast_nonneg L
        nlinarith

/-- higher prime powers are `o(Y)` -/
lemma hp_small (θ : ℝ) (hθ : 0 < θ) : ∀ᶠ Y : ℕ in atTop, ∑ m ∈ Icc 1 Y, hp m ≤ θ * Y := by
  have ho := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0:ℝ) < 1 / 2 by norm_num)
  have hb := ho.bound (show 0 < θ / 6 by positivity)
  have hb' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hb
  filter_upwards [hb', eventually_ge_atTop 3] with Y hY hY3
  have hYr : (3:ℝ) ≤ Y := by exact_mod_cast hY3
  have hlog1 : 1 ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hsq1 : 1 ≤ Real.sqrt Y := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  -- the little-o bound
  have hl2 : Real.log Y ^ 2 ≤ θ / 6 * Real.sqrt Y := by
    have e1 : ‖Real.log (Y : ℝ) ^ (2 : ℝ)‖ = Real.log Y ^ 2 := by
      rw [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have e2 : ‖(Y : ℝ) ^ (1 / 2 : ℝ)‖ = Real.sqrt Y := by
      rw [Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [e1, e2] at hY; exact hY
  have h1 := sum_hp_le Y
  have hs : (Nat.sqrt Y : ℝ) ≤ Real.sqrt Y := Real.nat_sqrt_le_real_sqrt
  have hlg : (Nat.log 2 Y : ℝ) ≤ 2 * Real.log Y := by
    have := Real.natLog_le_logb Y 2
    rw [Real.logb] at this
    have h2 : (1:ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlp : 0 < Real.log 2 := by linarith
    calc (Nat.log 2 Y : ℝ) ≤ Real.log (Y : ℕ) / Real.log ((2 : ℕ) : ℝ) := this
      _ ≤ 2 * Real.log Y := by
          push_cast
          rw [div_le_iff₀ hlp]; nlinarith
  have hprod : ((Nat.sqrt Y : ℝ) + 1) * ((Nat.log 2 Y : ℝ) + 1) ≤ 6 * Real.sqrt Y * Real.log Y := by
    have ha : (Nat.sqrt Y : ℝ) + 1 ≤ 2 * Real.sqrt Y := by linarith
    have hb2 : (Nat.log 2 Y : ℝ) + 1 ≤ 3 * Real.log Y := by linarith
    calc ((Nat.sqrt Y : ℝ) + 1) * ((Nat.log 2 Y : ℝ) + 1) ≤ (2 * Real.sqrt Y) * (3 * Real.log Y) :=
          mul_le_mul ha hb2 (by positivity) (by positivity)
      _ = _ := by ring
  have hYsq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (by linarith)
  calc ∑ m ∈ Icc 1 Y, hp m ≤ Real.log Y * (((Nat.sqrt Y : ℕ) + 1 : ℕ) * ((Nat.log 2 Y : ℕ) + 1 : ℕ) : ℕ) := by
        push_cast; exact h1
    _ ≤ Real.log Y * (6 * Real.sqrt Y * Real.log Y) := by
        push_cast; exact mul_le_mul_of_nonneg_left hprod (by linarith)
    _ = 6 * Real.sqrt Y * Real.log Y ^ 2 := by ring
    _ ≤ 6 * Real.sqrt Y * (θ / 6 * Real.sqrt Y) := mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ = θ * (Real.sqrt Y * Real.sqrt Y) := by ring
    _ = θ * Y := by rw [hYsq]

end E7.FL2

import E8.Assembly
import E8.Romanoff

/-!
# Exact scale choices for retained dyadic shells

This module supplies the elementary size conditions for the concrete three-block shift law.
The threshold `Y ≥ exp 40` is sufficient, not meant to be optimal; the retained-shell
condition makes it automatic for `X ≥ exp 42`. No prime-distribution hypotheses are used.
-/

namespace E8.ShellScales

open E8.Assembly

/-- Natural floor of the base-two logarithm. The arguments used below are all at least `2`. -/
noncomputable def floorLog2 (t : ℝ) : ℕ := ⌊Real.log t / Real.log 2⌋₊

/-- The dyadic power chosen by the floor is the largest one not exceeding `t`. -/
theorem floorLog2_bounds {t : ℝ} (ht : 2 ≤ t) :
    1 ≤ floorLog2 t ∧ (2 : ℝ) ^ floorLog2 t ≤ t ∧ t < 2 * (2 : ℝ) ^ floorLog2 t := by
  have ht0 : 0 < t := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  have hdiv : (1 : ℝ) ≤ Real.log t / Real.log 2 := by
    apply (le_div_iff₀ hl2).mpr
    simpa using hlog
  let d := floorLog2 t
  have hd₁ : 1 ≤ d := Nat.le_floor (by simpa using hdiv)
  have hd₂ : (d : ℝ) ≤ Real.log t / Real.log 2 := Nat.floor_le (by linarith)
  have hd₃ : Real.log t / Real.log 2 < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : Real.log ((2 : ℝ)^d) ≤ Real.log t := by
    rw [Real.log_pow]
    exact (le_div_iff₀ hl2).mp hd₂
  have hhi : Real.log t < Real.log ((2 : ℝ)^(d + 1)) := by
    rw [Real.log_pow, Nat.cast_succ]
    exact (div_lt_iff₀ hl2).mp hd₃
  refine ⟨hd₁, (Real.log_le_log_iff (by positivity) ht0).mp hlo, ?_⟩
  simpa [pow_succ'] using (Real.log_lt_log_iff ht0 (by positivity)).mp hhi

/-- The exponent of `R`, with `H₁ = 2^b`. -/
noncomputable def highExponent (Y : ℝ) (b : ℕ) : ℕ :=
  floorLog2 (Y / (16 * (2 : ℝ)^b))

/-- The scaled dyadic floor, for either the high block (`m = H₁`) or the long window
(`m = h`). The lower bound is strict even at integral logarithms. -/
theorem scaled_floor_bounds {Y m : ℝ} (hm : 0 < m) (hsize : 32 * m ≤ Y) :
    let d := floorLog2 (Y / (16 * m))
    1 ≤ d ∧ (2 : ℝ)^d * m ≤ Y / 16 ∧ Y / 32 < (2 : ℝ)^d * m := by
  intro d
  have hm16 : 0 < 16 * m := by positivity
  have ht : 2 ≤ Y / (16 * m) := (le_div_iff₀ hm16).mpr (by linarith)
  obtain ⟨hd, hlo, hhi⟩ := floorLog2_bounds ht
  change 1 ≤ d at hd
  change (2 : ℝ)^d ≤ Y / (16 * m) at hlo
  change Y / (16 * m) < 2 * (2 : ℝ)^d at hhi
  have h₁ := (le_div_iff₀ hm16).mp hlo
  have h₂ := (div_lt_iff₀ hm16).mp hhi
  exact ⟨hd, by nlinarith only [h₁], by nlinarith only [h₂]⟩

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]

private lemma long_square_of_log {Y : ℝ} {h : ℕ} (hY : 0 < Y)
    (ht : 40 ≤ Real.log Y) (hh : (h : ℝ) ≤ (11 / 10 : ℝ) * Real.log Y) :
    (16 * (h : ℝ)) ^ 2 ≤ Y := by
  let t := Real.log Y
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hh' : 16 * (h : ℝ) ≤ 16 * ((11 / 10 : ℝ) * t) :=
    mul_le_mul_of_nonneg_left hh (by norm_num)
  have hpow : (40 : ℝ)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht 3
  have hcoef : (16 * (11 / 10 : ℝ)) ^ 2 ≤ t ^ 3 / 120 := by linarith
  calc
    _ ≤ (16 * ((11 / 10 : ℝ) * t)) ^ 2 := pow_le_pow_left₀ (by positivity) hh' 2
    _ = (16 * (11 / 10 : ℝ)) ^ 2 * t ^ 2 := by ring
    _ ≤ t ^ 3 / 120 * t ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg t)
    _ = t ^ 5 / 120 := by ring
    _ ≤ Real.exp t := by
      have h := Real.pow_div_factorial_le_exp t ht0 5
      norm_num [Nat.factorial] at h
      exact h
    _ = Y := Real.exp_log hY

private lemma high_denom_of_log {Y : ℝ} {b : ℕ} (hY : 0 < Y)
    (ht : 40 ≤ Real.log Y) (hb : (b : ℝ) ≤ (2 / 5 : ℝ) * Real.log Y) :
    32 * (2 : ℝ)^b ≤ Y := by
  have hmul : (b : ℝ) * Real.log 2 ≤ b := by
    simpa using mul_le_mul_of_nonneg_left log_two_le_one (show (0 : ℝ) ≤ b by positivity)
  have h32 : Real.exp (5 * Real.log 2) = 32 := by
    have h := Real.exp_nat_mul (Real.log 2) 5
    norm_num [Real.exp_log (by norm_num : 0 < (2 : ℝ))] at h
    exact h
  have hp : Real.exp ((b : ℝ) * Real.log 2) = (2 : ℝ)^b := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
  calc
    _ = Real.exp (5 * Real.log 2 + (b : ℝ) * Real.log 2) := by rw [Real.exp_add, h32, hp]
    _ ≤ Real.exp (Real.log Y) := Real.exp_le_exp.mpr (by linarith [log_two_le_one])
    _ = Y := Real.exp_log hY

/-- The exact scales for the two binary blocks and the Romanoff averaging length. -/
structure Bounds (k : ℕ) (Y : ℝ) : Prop where
  shell_large : 3 ≤ Y
  long_pos : 1 ≤ longBudget k
  long_log : (longBudget k : ℝ) ≤ (11 / 10 : ℝ) * Real.log Y
  bits_log : (blockBits k : ℝ) ≤ (2 / 5 : ℝ) * Real.log Y
  long_square : (16 * (longBudget k : ℝ))^2 ≤ Y
  length_pos : 0 < Romanoff.paperLength Y (longBudget k)
  long_span : (longBudget k : ℝ) * (2 : ℝ)^Romanoff.paperLength Y (longBudget k) ≤ Y / 16
  low_span : 2 * (2 : ℝ)^blockBits k ≤ Y / 8
  high_exponent_pos : 1 ≤ highExponent Y (blockBits k)
  high_span_lower : Y / 32 < (2 : ℝ)^highExponent Y (blockBits k) * (2 : ℝ)^blockBits k
  high_span_upper : (2 : ℝ)^highExponent Y (blockBits k) * (2 : ℝ)^blockBits k ≤ Y / 16

/-- The exponent bound makes the integer stride even. -/
lemma Bounds.high_stride_even {k : ℕ} {Y : ℝ} (s : Bounds k Y) :
    Even ((2 : ℕ)^highExponent Y (blockBits k)) := by
  have hd := s.high_exponent_pos
  have he : highExponent Y (blockBits k) = (highExponent Y (blockBits k) - 1) + 1 := by omega
  nth_rewrite 1 [he]
  rw [pow_succ']
  exact even_two_mul _

/-- The logarithmic budgets imply all scale inequalities for `Y ≥ exp 40`. -/
theorem bounds_of_log {k : ℕ} {Y : ℝ} (hk : 3 ≤ k) (hY40 : Real.exp 40 ≤ Y)
    (hlog : (longBudget k : ℝ) ≤ (11 / 10 : ℝ) * Real.log Y)
    (hbits : (blockBits k : ℝ) ≤ (2 / 5 : ℝ) * Real.log Y) : Bounds k Y := by
  have hY : 0 < Y := (Real.exp_pos _).trans_le hY40
  have hY3 : 3 ≤ Y := by linarith [Real.add_one_le_exp (40 : ℝ)]
  have ht : 40 ≤ Real.log Y := by
    simpa using Real.log_le_log (Real.exp_pos 40) hY40
  have hh : 1 ≤ longBudget k := le_trans (by norm_num) (budget_bounds hk).1
  have hhR : (1 : ℝ) ≤ longBudget k := by exact_mod_cast hh
  have hSq := long_square_of_log hY ht hlog
  have h32 : 32 * (longBudget k : ℝ) ≤ Y := by
    have h₁ : (2 : ℝ) ≤ 16 * (longBudget k : ℝ) := by linarith
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 16 * (longBudget k : ℝ) by positivity)
    nlinarith only [h₂, hSq]
  obtain ⟨hL, hLspan, _⟩ := scaled_floor_bounds (m := (longBudget k : ℝ)) (by linarith) h32
  change 1 ≤ Romanoff.paperLength Y (longBudget k) at hL
  change (2 : ℝ)^Romanoff.paperLength Y (longBudget k) * (longBudget k : ℝ) ≤ Y / 16 at hLspan
  have hH := high_denom_of_log hY ht hbits
  obtain ⟨hd, hupper, hlower⟩ := scaled_floor_bounds (m := (2 : ℝ)^blockBits k) (by positivity) hH
  have hlow : 2 * (2 : ℝ)^blockBits k ≤ Y / 8 := by linarith [show (0 : ℝ) ≤ (2 : ℝ)^blockBits k by positivity]
  exact ⟨hY3, hh, hlog, hbits, hSq, by omega, by simpa [mul_comm] using hLspan,
    hlow, hd, hlower, hupper⟩

/-- All scale inequalities for a retained dyadic shell, assuming its large-scale condition. -/
theorem dyadic_bounds {X : ℝ} {N k : ℕ} (hX : 0 < X) (hk : 3 ≤ k)
    (hkX : (k : ℝ) ≤ Real.log X) (hNX : (N : ℝ) ≤ X)
    (hcut : X ^ (99 / 100 : ℝ) ≤ (N : ℝ)) (hlarge : Real.exp 40 ≤ (N : ℝ) / 2) :
    X ^ (99 / 100 : ℝ) / 2 ≤ (N : ℝ) / 2 ∧ (N : ℝ) / 2 ≤ X / 2 ∧
      Bounds k ((N : ℝ) / 2) := by
  have hlo : X ^ (99 / 100 : ℝ) / 2 ≤ (N : ℝ) / 2 := by linarith
  obtain ⟨hlog, hbits⟩ := local_log_budgets hX hk hkX hlo
  exact ⟨hlo, by linarith, bounds_of_log hk hlarge hlog hbits⟩

/-- An explicit global cutoff ensures the local scale threshold for every retained shell. -/
theorem dyadic_bounds_of_largeX {X : ℝ} {N k : ℕ} (hXlarge : Real.exp 42 ≤ X) (hk : 3 ≤ k)
    (hkX : (k : ℝ) ≤ Real.log X) (hNX : (N : ℝ) ≤ X)
    (hcut : X ^ (99 / 100 : ℝ) ≤ (N : ℝ)) :
    X ^ (99 / 100 : ℝ) / 2 ≤ (N : ℝ) / 2 ∧ (N : ℝ) / 2 ≤ X / 2 ∧
      Bounds k ((N : ℝ) / 2) := by
  have hX : 0 < X := (Real.exp_pos _).trans_le hXlarge
  have hXlog : 42 ≤ Real.log X := by
    simpa using Real.log_le_log (Real.exp_pos 42) hXlarge
  have hlo : X ^ (99 / 100 : ℝ) / 2 ≤ (N : ℝ) / 2 := by linarith
  have hY : 0 < (N : ℝ) / 2 := lt_of_lt_of_le (by positivity) hlo
  have hYlog : 40 ≤ Real.log ((N : ℝ) / 2) := by
    linarith [dyadic_log_lower hX hlo, log_two_le_one]
  refine dyadic_bounds hX hk hkX hNX hcut ?_
  calc
    _ ≤ Real.exp (Real.log ((N : ℝ) / 2)) := Real.exp_le_exp.mpr hYlog
    _ = _ := Real.exp_log hY

end E8.ShellScales

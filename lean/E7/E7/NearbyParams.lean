import E7.NearbyResidue

/-!
# E7 / Theorem 9.11 (nearby primes): helper inequalities and the shift parameters
-/

open Finset

namespace E7.Nearby

lemma orderOf_two_pos (Mo : ℕ) (hMo : Odd Mo) : 0 < orderOf (2 : ZMod Mo) := by
  have hcop : Nat.Coprime 2 Mo := Nat.coprime_two_left.mpr hMo
  haveI : NeZero Mo := ⟨by have := hMo.pos; omega⟩
  set u := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod Mo) = 2 := by simp [u]
  rw [← hu, orderOf_units]; exact orderOf_pos u

lemma choose_pred_le (a d : ℕ) (hd : 1 ≤ d) (ha : 2 * d ≤ a) :
    (a.choose (d - 1) : ℝ) ≤ 2 * d / a * a.choose d := by
  have h := Nat.choose_succ_right_eq a (d - 1)
  rw [Nat.sub_add_cancel hd] at h
  have hapos : (0 : ℝ) < a := by have : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
                                 linarith
  have h' : (a.choose d : ℝ) * d = a.choose (d - 1) * ((a : ℝ) - (d - 1 : ℕ)) := by
    have := congrArg (Nat.cast (R := ℝ)) h
    push_cast [Nat.cast_sub (show d - 1 ≤ a by omega)] at this
    rw [Nat.cast_sub hd] at *; push_cast at this ⊢; linarith
  have hd1 : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub hd]; simp
  rw [hd1] at h'
  have har : (2 * d : ℝ) ≤ a := by exact_mod_cast ha
  have hc0 : (0 : ℝ) ≤ a.choose (d - 1) := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ hapos]
  nlinarith

lemma choose_lower (a d : ℕ) (ha : 2 * d ≤ a) : ((a : ℝ) / 2) ^ d / d.factorial ≤ a.choose d := by
  have h := Nat.pow_le_choose (α := ℝ) d a
  refine le_trans ?_ h
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  have : (a : ℝ) / 2 ≤ ((a + 1 - d : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast
    have : (2 * d : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  exact this

lemma frac_mono (z c Λ : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) (hΛ : 0 ≤ Λ) (hz : c * Λ ≤ z) :
    c * (Λ / (1 + Λ)) ≤ z / (1 + z) := by
  have hz0 : 0 ≤ z := le_trans (by positivity) hz
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : c * Λ * z ≤ Λ * z := by nlinarith [mul_nonneg hΛ hz0]
  nlinarith

/-- the shift parameters: `lo = ⌊log₂ H⌋/2 + 1`, `hi = ⌊log₂ H⌋ − (⌊log₂ d⌋ + 3)` -/
def loH (H : ℕ) : ℕ := Nat.log 2 H / 2 + 1
def hiH (d H : ℕ) : ℕ := Nat.log 2 H - (Nat.log 2 d + 3)

theorem shift_params (d T v t : ℕ) (hd : 1 ≤ d) (hT : 0 < T) :
    ∃ H₁ : ℕ, ∀ H ≥ H₁, ∀ a0 : ℕ,
      v ≤ loH H ∧ 4 * t ≤ H ∧ 4 * d * 2 ^ hiH d H < H ∧ Real.sqrt H ≤ 2 ^ loH H ∧ 256 ≤ H ∧
      2 * d ≤ (expSet (loH H) (hiH d H) T a0).card ∧
      (Nat.log 2 H : ℝ) ≤ 8 * T * (expSet (loH H) (hiH d H) T a0).card ∧
      Real.log H ≤ Nat.log 2 H ∧ 1 ≤ loH H ∧ hiH d H ≤ Nat.log 2 H := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 16 * T * d := ⟨_, rfl⟩
  obtain ⟨L₁, hL₁⟩ : ∃ L₁, L₁ = 2 * v + 4 * (Nat.log 2 d + 4) + Q + 8 * T + 8 := ⟨_, rfl⟩
  refine ⟨2 ^ L₁ + 4 * t + 256, fun H hH a0 => ?_⟩
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = Nat.log 2 H := ⟨_, rfl⟩
  have hpow1 : 2 ^ L₁ ≤ H := le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hH)
  have hℓ : L₁ ≤ ℓ := hℓdef ▸ Nat.le_log_of_pow_le (by norm_num) hpow1
  have hH0 : 0 < H := lt_of_lt_of_le (by positivity) hpow1
  have hpowℓ : 2 ^ ℓ ≤ H := hℓdef ▸ Nat.pow_log_le_self 2 hH0.ne'
  have hltℓ : H < 2 ^ (ℓ + 1) := hℓdef ▸ Nat.lt_pow_succ_log_self (by norm_num) H
  have hloH : loH H = ℓ / 2 + 1 := by unfold loH; rw [hℓdef]
  have hhiH : hiH d H = ℓ - (Nat.log 2 d + 3) := by unfold hiH; rw [hℓdef]
  have h8dT : 8 * d * T ≤ ℓ := by
    have : 8 * d * T ≤ Q := by rw [hQ]; nlinarith
    omega
  -- the exponent-set size
  have hA1 := card_expSet_ge (loH H) (hiH d H) T a0 hT
  have hA2 : ℓ / 4 ≤ hiH d H + 1 - loH H := by rw [hloH, hhiH]; omega
  have hA3 : ℓ / 4 / T ≤ (hiH d H + 1 - loH H) / T := Nat.div_le_div_right hA2
  set q := ℓ / 4 / T
  have hq2d : 2 * d ≤ q := by
    rw [Nat.le_div_iff_mul_le hT, Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith
  have h4t : 4 * t ≤ H := le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hH
  have h256 : 256 ≤ H := le_trans (Nat.le_add_left _ _) hH
  refine ⟨?_, h4t, ?_, ?_, h256, ?_, ?_, ?_, by rw [hloH]; omega, by rw [hhiH, ← hℓdef]; omega⟩
  · rw [hloH]; omega
  · -- `4 d 2^{hi} < H`
    have hd2 : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
    have e : 2 ^ (Nat.log 2 d + 1) * 4 * 2 ^ hiH d H = 2 ^ ℓ := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; rw [hhiH]; omega
    calc 4 * d * 2 ^ hiH d H < 2 ^ (Nat.log 2 d + 1) * 4 * 2 ^ hiH d H := by
          have : 0 < 2 ^ hiH d H := by positivity
          nlinarith
      _ = 2 ^ ℓ := e
      _ ≤ H := hpowℓ
  · -- `√H ≤ 2^{lo}`
    rw [Real.sqrt_le_left (by positivity)]
    have : H < 2 ^ (2 * loH H) := by
      calc H < 2 ^ (ℓ + 1) := hltℓ
        _ ≤ 2 ^ (2 * loH H) := Nat.pow_le_pow_right (by norm_num) (by rw [hloH]; omega)
    rw [← pow_mul, mul_comm]; exact_mod_cast this.le
  · exact hq2d.trans (hA3.trans hA1)
  · -- `ℓ ≤ 8 T |A|`
    have a2 : ℓ / 4 < (q + 1) * T := by
      have := Nat.lt_div_mul_add (a := ℓ / 4) hT
      simp only [q]; nlinarith
    have a1 : ℓ < 4 * (ℓ / 4) + 4 := by omega
    have hq2 : 2 ≤ q := by omega
    have h5 : ℓ ≤ 8 * T * q := by nlinarith
    have : ℓ ≤ 8 * T * (expSet (loH H) (hiH d H) T a0).card :=
      h5.trans (Nat.mul_le_mul_left _ (hA3.trans hA1))
    rw [← hℓdef]; exact_mod_cast this
  · -- `log H ≤ ℓ`
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h1 : Real.log H < (ℓ + 1) * Real.log 2 := by
      have := Real.log_lt_log (by exact_mod_cast hH0) (show (H : ℝ) < ((2 ^ (ℓ + 1) : ℕ) : ℝ) by exact_mod_cast hltℓ)
      rw [Nat.cast_pow, Real.log_pow] at this; push_cast at this; linarith
    have h2 : (8 : ℝ) ≤ ℓ := by exact_mod_cast (show 8 ≤ ℓ by omega)
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [← hℓdef]; nlinarith

end E7.Nearby

import E7.MaskB5

/-!
# E7 / masked primes (b), part 6: an interval on which all shifts stay in one band

`exists_J`: for large `X` there are `X ≤ A ≤ B ≤ 2X` with `B − A ≥ 3X/8 − 1` and a mask `(k, j)` with
`2k ≤ r`, `L < L_m`, such that `n − s(a)` lies in band `(k, j)` for every `n ∈ (A, B]` and every shift `a`
(the band boundaries of level `k` are a factor `2^{k+3}` apart, and the shifts are at most `X/4`).
-/

open Finset Filter

namespace E7.Mask

lemma Nm_mono (k j j' : ℕ) (h : j ≤ j') : Nm (k, j) ≤ Nm (k, j') :=
  Nat.pow_le_pow_right (by norm_num) (by unfold Lm; simp only; nlinarith)

lemma rm_ge_2k (k j : ℕ) (hj : j1 k ≤ j) : 2 * k ≤ rm (k, j) := by
  have hL := Lm_ge k j
  have hL' : 64 * (4 * k + 1) ≤ Lm (k, j) := by unfold j1 at hj; nlinarith
  have hR : 4 * k + 1 ≤ Lm (k, j) / 64 := by omega
  have := rad_gt (Nm (k, j)) (Lm (k, j)) (by omega)
  unfold rm; omega

lemma Nm_lt_iff (k j L : ℕ) (h : 2 ^ L < Nm (k, j)) : L < Lm (k, j) := by
  unfold Nm at h; exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h

theorem exists_J (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ X : ℕ in atTop, ∃ A B j : ℕ, X ≤ A ∧ A ≤ B ∧ B ≤ 2 * X ∧ (3 / 8 : ℝ) * X - 1 ≤ (B : ℝ) - A ∧
      2 * k ≤ rm (k, j) ∧ LX k X < Lm (k, j) ∧
      ∀ n ∈ Ioc A B, ∀ a : Fin k → Fin (LX k X), shX k X a ≤ n ∧ inBand (k, j) (n - shX k X a) := by
  filter_upwards [eventually_ge_atTop (Nm (k, j1 k)), eventually_ge_atTop (2 ^ (2 ^ k)),
    eventually_ge_atTop (8 * k + 16)] with X hX hXp hX8
  have hX4 : 4 * k ≤ X := by omega
  have hsh := shX_le k X hk hX4
  -- the band of `2X`
  have hb := band_exists k (2 * X) hk (le_trans hXp (Nat.le_mul_of_pos_left X two_pos))
  set j₂ := jOf k (2 * X) with hj₂def
  obtain ⟨-, hj₂1, hlo, hhi⟩ := hb
  simp only at hlo hhi hj₂1
  -- `j₂ ≥ j1 k + 1`
  have hj₂ : j1 k + 1 ≤ j₂ := by
    by_contra h; push_neg at h
    have := Nm_mono k j₂ (j1 k) (by omega)
    omega
  obtain ⟨i, hi⟩ : ∃ i, j₂ = i + 1 := ⟨j₂ - 1, by omega⟩
  have hNs : Nm (k, j₂) = Nm (k, i) * 2 ^ (k + 3) := by rw [hi, Nm_succ]
  have hBnd : Nm (k, j₂) / 2 ^ (k + 3) = Nm (k, i) := by rw [hNs, Nat.mul_div_cancel _ (by positivity)]
  rw [hBnd] at hlo
  set Bd := Nm (k, i)
  have hi1 : j1 k ≤ i := by omega
  -- `2^L ≤ X/4`
  have hLX : 2 ^ LX k X ≤ X / 4 := by
    unfold LX Erdos10.E1.exponentBoxLength
    have h1 : X / (4 * k) ≠ 0 := by
      have : 1 ≤ X / (4 * k) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    exact (Nat.pow_log_le_self 2 h1).trans (Nat.div_le_div_left (by omega) (by norm_num))
  have hLj₂ : LX k X < Lm (k, j₂) := Nm_lt_iff k j₂ _ (by omega)
  have hr₂ : 2 * k ≤ rm (k, j₂) := rm_ge_2k k j₂ (by omega)
  have hri : 2 * k ≤ rm (k, i) := rm_ge_2k k i hi1
  have h16 : 16 ≤ 2 ^ (k + 3) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hBd16 : Bd * 16 ≤ Nm (k, j₂) := by rw [hNs]; exact Nat.mul_le_mul_left _ h16
  by_cases hcase : 4 * Bd ≤ 3 * X
  · -- the whole interval
    refine ⟨X, 2 * X, j₂, le_rfl, by omega, le_rfl, ?_, hr₂, hLj₂, ?_⟩
    · push_cast; have : (0 : ℝ) ≤ X := Nat.cast_nonneg X
      linarith
    · intro n hn a
      rw [mem_Ioc] at hn
      have hs := hsh a
      refine ⟨by omega, hk, hj₂1, ?_, by omega⟩
      simp only; rw [hBnd]; omega
  · push_neg at hcase
    have hLi : LX k X < Lm (k, i) := Nm_lt_iff k i _ (by omega)
    have hi0 : 1 ≤ i := by unfold j1 at hi1; omega
    -- the lower piece `(X, Bd − 1]` in band `i`, the upper piece `(Bd + X/4, 2X]` in band `j₂`
    by_cases hpiece : 2 * X - (Bd + X / 4) ≤ (Bd - 1) - X
    · have hBX : X ≤ Bd - 1 := by omega
      refine ⟨X, Bd - 1, i, le_rfl, hBX, by omega, ?_, hri, hLi, ?_⟩
      · have h1 : (3 * X / 4 : ℕ) ≤ 2 * X - (Bd + X / 4) + ((Bd - 1) - X) + 1 := by omega
        have h2 : (3 * X : ℝ) / 4 ≤ ((3 * X / 4 : ℕ) : ℝ) + 1 := by
          have := Nat.lt_div_mul_add (a := 3 * X) (show 0 < 4 by norm_num)
          have : (3 * X : ℝ) < ((3 * X / 4 : ℕ) : ℝ) * 4 + 4 := by exact_mod_cast this
          linarith
        have h3 : ((2 * X - (Bd + X / 4) : ℕ) : ℝ) ≤ ((Bd - 1 - X : ℕ) : ℝ) := by exact_mod_cast hpiece
        have h4 : ((3 * X / 4 : ℕ) : ℝ) ≤ ((2 * X - (Bd + X / 4) : ℕ) : ℝ) + ((Bd - 1 - X : ℕ) : ℝ) + 1 := by
          exact_mod_cast h1
        rw [show ((Bd - 1 : ℕ) : ℝ) - X = ((Bd - 1 - X : ℕ) : ℝ) by rw [Nat.cast_sub hBX]]
        push_cast at h2
        linarith
      · intro n hn a
        rw [mem_Ioc] at hn
        have hs := hsh a
        refine ⟨by omega, hk, hi0, ?_, by omega⟩
        simp only
        have hNi : Nm (k, i) / 2 ^ (k + 3) ≤ Nm (k, i) / 16 := Nat.div_le_div_left h16 (by norm_num)
        have : Nm (k, i) / 16 * 16 ≤ Nm (k, i) := Nat.div_mul_le_self _ _
        omega
    · push_neg at hpiece
      have hAB : Bd + X / 4 ≤ 2 * X := by omega
      refine ⟨Bd + X / 4, 2 * X, j₂, by omega, hAB, le_rfl, ?_, hr₂, hLj₂, ?_⟩
      · have h1 : (3 * X / 4 : ℕ) ≤ 2 * X - (Bd + X / 4) + ((Bd - 1) - X) + 1 := by omega
        have h2 : (3 * X : ℝ) / 4 ≤ ((3 * X / 4 : ℕ) : ℝ) + 1 := by
          have := Nat.lt_div_mul_add (a := 3 * X) (show 0 < 4 by norm_num)
          have : (3 * X : ℝ) < ((3 * X / 4 : ℕ) : ℝ) * 4 + 4 := by exact_mod_cast this
          linarith
        have h3 : ((Bd - 1 - X : ℕ) : ℝ) ≤ ((2 * X - (Bd + X / 4) : ℕ) : ℝ) := by exact_mod_cast hpiece.le
        have h4 : ((3 * X / 4 : ℕ) : ℝ) ≤ ((2 * X - (Bd + X / 4) : ℕ) : ℝ) + ((Bd - 1 - X : ℕ) : ℝ) + 1 := by
          exact_mod_cast h1
        rw [show ((2 * X : ℕ) : ℝ) - ((Bd + X / 4 : ℕ) : ℝ) = ((2 * X - (Bd + X / 4) : ℕ) : ℝ) by
          rw [Nat.cast_sub hAB]]
        push_cast at h2
        linarith
      · intro n hn a
        rw [mem_Ioc] at hn
        have hs := hsh a
        refine ⟨by omega, hk, hj₂1, ?_, by omega⟩
        simp only; rw [hBnd]; omega

end E7.Mask

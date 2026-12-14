import E5.Fixed.Boxes
import E5.Fixed.PolyGeom

/-!
# Proposition 8.10: the level-set rates and the "Consequently" clause
-/

namespace E5

open Real Finset MeasureTheory

/-- **Named input (GRH for Dirichlet `L`-functions, through Proposition 8.9(i)):** the sup bound
`sup_α |T_L(α)| ≪ X^{3/4} log² X`, `X = 2^L`, for the family `T = S − S_Q^{loc}`. -/
def GRHsup (T : ℕ → ℝ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ L : ℕ, ∀ α : ℝ, ‖T L α‖ ≤ C * (2 : ℝ) ^ ((3 / 4 : ℝ) * L) * ((L : ℝ) + 1) ^ 2

/-- **Proposition 8.10 (one-sided certified rates).** For `λ = 0.5, 0.6, 0.7, 0.72, 0.8` (and `0.73`)
the measure of `{α ∈ [0,1) : |U_L(α)| ≥ λL}` is at most `C·2^{−J L}` with
`J = 0.2551, 0.3565, 0.4741, 0.4997, 0.6105` (and `0.5125`): each is the paper's value minus `0.005`. -/
theorem prop_8_10 :
    (∃ C : ℝ, ∀ L : ℕ, volume (levelSet L ((1 : ℕ) / (2 : ℕ))) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-((2551 : ℕ) / (10000 : ℕ) : ℝ) * L))) ∧
    (∃ C : ℝ, ∀ L : ℕ, volume (levelSet L ((3 : ℕ) / (5 : ℕ))) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-((3565 : ℕ) / (10000 : ℕ) : ℝ) * L))) ∧
    (∃ C : ℝ, ∀ L : ℕ, volume (levelSet L ((7 : ℕ) / (10 : ℕ))) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-((4741 : ℕ) / (10000 : ℕ) : ℝ) * L))) ∧
    (∃ C : ℝ, ∀ L : ℕ, volume (levelSet L ((18 : ℕ) / (25 : ℕ))) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-((4997 : ℕ) / (10000 : ℕ) : ℝ) * L))) ∧
    (∃ C : ℝ, ∀ L : ℕ, volume (levelSet L ((4 : ℕ) / (5 : ℕ))) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-((6105 : ℕ) / (10000 : ℕ) : ℝ) * L))) ∧
    (∃ C : ℝ, ∀ L : ℕ, volume (levelSet L ((73 : ℕ) / (100 : ℕ))) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-((5125 : ℕ) / (10000 : ℕ) : ℝ) * L))) :=
  ⟨level_rate05, level_rate06, level_rate07, level_rate072, level_rate08, level_rate073⟩

lemma levelSet_mono (L : ℕ) {l1 l2 : ℝ} (h : l1 ≤ l2) : levelSet L l2 ⊆ levelSet L l1 := by
  rintro α ⟨h1, h2⟩
  exact ⟨h1, le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg L)) h2⟩

/-- **The "Consequently" clause** at `λ ≥ 0.73`, `δ = 0.01`: under the GRH sup bound,
`μ_T({|U| ≥ λL}) = ∫_{|U| ≥ λL} |T|² ≤ X^{1−δ}` for all large `L` (`X = 2^L`). -/
theorem prop_8_10_consequently (T : ℕ → ℝ → ℂ) (hT : GRHsup T) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ lam : ℝ, 73 / 100 ≤ lam →
      ∫⁻ α in levelSet L lam, ENNReal.ofReal (‖T L α‖ ^ 2) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((1 - 1 / 100 : ℝ) * L)) := by
  obtain ⟨C, hC⟩ := hT
  obtain ⟨C', hC'⟩ := level_rate073
  set γ : ℝ := (2 : ℝ) ^ (-(1 / 400 : ℝ))
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  obtain ⟨Cp, hCp⟩ := Fixed.poly_geom_bdd γ hγ0 hγ1 5
  set K : ℝ := (|C| + 1) ^ 2 * (|C'| + 1)
  have hK : 0 < K := by positivity
  have hCp0 : 0 ≤ Cp := le_trans (by positivity) (hCp 0)
  refine ⟨⌈K * Cp⌉₊, fun L hL lam hlam => ?_⟩
  set M : ℝ := (|C| + 1) * (2 : ℝ) ^ ((3 / 4 : ℝ) * L) * ((L : ℝ) + 1) ^ 2
  have hM0 : 0 ≤ M := by positivity
  have hTM : ∀ α, ENNReal.ofReal (‖T L α‖ ^ 2) ≤ ENNReal.ofReal (M ^ 2) := by
    intro α
    have h1 : ‖T L α‖ ≤ M := by
      refine (hC L α).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [le_abs_self C]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have hsub : levelSet L lam ⊆ levelSet L ((73 : ℕ) / (100 : ℕ)) :=
    levelSet_mono L (by norm_num; linarith)
  have hvol := (measure_mono hsub).trans (hC' L)
  calc ∫⁻ α in levelSet L lam, ENNReal.ofReal (‖T L α‖ ^ 2)
      ≤ ∫⁻ _ in levelSet L lam, ENNReal.ofReal (M ^ 2) := lintegral_mono hTM
    _ = ENNReal.ofReal (M ^ 2) * volume (levelSet L lam) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (C' * (2 : ℝ) ^ (-((5125 : ℕ) / (10000 : ℕ) : ℝ) * L)) :=
        mul_le_mul_right hvol _
    _ = ENNReal.ofReal (M ^ 2 * (C' * (2 : ℝ) ^ (-((5125 : ℕ) / (10000 : ℕ) : ℝ) * L))) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hL1 : K * Cp ≤ (L : ℝ) + 1 := by
          have := Nat.le_ceil (K * Cp)
          have : ((⌈K * Cp⌉₊ : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
          linarith
        have hpoly : ((L : ℝ) + 1) ^ 5 * γ ^ L ≤ Cp := hCp L
        have hγL : γ ^ L = (2 : ℝ) ^ (-(1 / 400 : ℝ) * L) := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
        have h2 : (0 : ℝ) < (2 : ℝ) ^ ((1 / 400 : ℝ) * L) := by positivity
        -- `(L+1)^4 · K ≤ 2^{L/400}`
        have hkey : K * ((L : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ ((1 / 400 : ℝ) * L) := by
          have e : γ ^ L * (2 : ℝ) ^ ((1 / 400 : ℝ) * L) = 1 := by
            rw [hγL, ← Real.rpow_add (by norm_num)]; norm_num
          have hL0 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
          have h3 : ((L : ℝ) + 1) ^ 5 ≤ Cp * (2 : ℝ) ^ ((1 / 400 : ℝ) * L) := by
            calc ((L : ℝ) + 1) ^ 5 = ((L : ℝ) + 1) ^ 5 * γ ^ L * (2 : ℝ) ^ ((1 / 400 : ℝ) * L) := by
                  rw [mul_assoc, e, mul_one]
              _ ≤ Cp * (2 : ℝ) ^ ((1 / 400 : ℝ) * L) := mul_le_mul_of_nonneg_right hpoly h2.le
          have h4 : K * ((L : ℝ) + 1) ^ 4 * ((L : ℝ) + 1) ≤ (2 : ℝ) ^ ((1 / 400 : ℝ) * L) * ((L : ℝ) + 1) := by
            calc K * ((L : ℝ) + 1) ^ 4 * ((L : ℝ) + 1) = K * ((L : ℝ) + 1) ^ 5 := by ring
              _ ≤ K * (Cp * (2 : ℝ) ^ ((1 / 400 : ℝ) * L)) := mul_le_mul_of_nonneg_left h3 hK.le
              _ = (K * Cp) * (2 : ℝ) ^ ((1 / 400 : ℝ) * L) := by ring
              _ ≤ ((L : ℝ) + 1) * (2 : ℝ) ^ ((1 / 400 : ℝ) * L) := mul_le_mul_of_nonneg_right hL1 h2.le
              _ = _ := by ring
          exact le_of_mul_le_mul_right h4 hL0
        have hM2 : M ^ 2 = (|C| + 1) ^ 2 * (2 : ℝ) ^ ((3 / 2 : ℝ) * L) * ((L : ℝ) + 1) ^ 4 := by
          simp only [M]
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((3 / 4 : ℝ) * L)) 2, ← Real.rpow_mul (by norm_num)]
          push_cast; ring_nf
        rw [hM2]
        have hC'1 : C' ≤ |C'| + 1 := by linarith [le_abs_self C']
        have hexp : (2 : ℝ) ^ ((3 / 2 : ℝ) * L) * (2 : ℝ) ^ (-((5125 : ℕ) / (10000 : ℕ) : ℝ) * L) *
            (2 : ℝ) ^ ((1 / 400 : ℝ) * L) = (2 : ℝ) ^ ((1 - 1 / 100 : ℝ) * L) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
        have hpos1 : (0 : ℝ) < (2 : ℝ) ^ ((3 / 2 : ℝ) * L) := by positivity
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-((5125 : ℕ) / (10000 : ℕ) : ℝ) * L) := by positivity
        rw [← hexp]
        have hCC : (|C| + 1) ^ 2 * C' * ((L : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ ((1 / 400 : ℝ) * L) := by
          refine le_trans ?_ hkey
          simp only [K]
          have : 0 ≤ (|C| + 1) ^ 2 * ((L : ℝ) + 1) ^ 4 := by positivity
          nlinarith
        have := mul_le_mul_of_nonneg_left hCC (le_of_lt (mul_pos hpos1 hpos2))
        nlinarith

end E5

import DyadicGRH.TwistPrincipalAux
import DyadicGRH.TwistVdC
import E4RH.Explicit

/-!
# The explicit formula for `ψ` on a whole range `[2, 3X]`, under RH

`explicit_range` is `E4RH.explicit_window` (same proof, same height `T ∈ [X³, X³+1]`) with the
window `[X, 3X]` replaced by `[2, 3X]`: the error terms of `E4RH.explicit_at` are increasing in
`y`, so the same constant works for every `y ≤ 3X`.
-/

namespace E4RH

open Real Complex Finset Filter Topology MeasureTheory intervalIntegral

noncomputable section

/-- `log_bounds2` for `0 ≤ y ≤ 3X` -/
lemma log_bounds_range (X T y : ℝ) (hX : 5 ≤ X) (hT1 : X ^ 3 ≤ T) (hT2 : T ≤ X ^ 3 + 1)
    (hy1 : 0 ≤ y) (hy2 : y ≤ 3 * X) :
    Real.log (T + 1) ≤ 4 * Real.log X ∧ Real.log (T + 3) ≤ 4 * Real.log X ∧
    Real.log (X ^ 3 + 4) ≤ 4 * Real.log X ∧
    Real.log (2 * (T / (1 / 10)) + 1) ≤ 5 * Real.log X ∧ Real.log (y + 1) ≤ 2 * Real.log X := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := log_bounds2 X T (3 * X) hX hT1 hT2 (by linarith) le_rfl
  refine ⟨c1, c2, c3, c4, (Real.log_le_log (by linarith) (by linarith)).trans c5⟩

/-- **(S4) under RH, on `[2, 3X]`**: there are `C, X₁` such that for every `X ≥ X₁` some
`T ∈ [X³, X³+1]` gives `|ψ(y) - y + Σ_{|γ| ≤ T} m_ρ y^ρ/ρ| ≤ C X^{1/10} (log X)²` for all
`y ∈ [2, 3X]`. -/
theorem explicit_range (hRH : RiemannHypothesis) :
    ∃ C X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → ∃ T : ℝ, X ^ 3 ≤ T ∧ T ≤ X ^ 3 + 1 ∧
      ∀ y ∈ Set.Icc 2 (3 * X), ‖((Chebyshev.psi y : ℝ) : ℂ) - y +
        ∑ ρ ∈ Z (-T) T, (y : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ)‖ ≤
          C * X ^ (1 / 10 : ℝ) * Real.log X ^ 2 := by
  obtain ⟨A, hA⟩ := localZeroCount_of_RH hRH
  have hA0 := A_nonneg hA
  obtain ⟨ML, hML0, hML⟩ := left_line_bound hRH
  obtain ⟨C32, hC32⟩ := LogDerivZetaBdd_of_Re_ge_three_halves
  have hC320 : 0 ≤ C32 := (norm_nonneg _).trans (hC32 2 (by norm_num))
  have hKL : 0 ≤ KL := by
    unfold KL
    have : 0 < Real.log ((99 / 100 : ℝ) / (97 / 100)) := Real.log_pos (by norm_num)
    have : (0 : ℝ) < (99 / 100) ^ 2 / (97 / 100) - 97 / 100 := by norm_num
    positivity
  set cB := Real.log 3604 / Real.log 6 + 2 with hcB
  have hcB0 : 0 ≤ cB := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 3604 by norm_num)
    have := Real.log_pos (show (1 : ℝ) < 6 by norm_num); positivity
  set cH := C32 + 4 * KL * cB + 8 * A * (64 * A + 4) with hcH
  have hcH0 : 0 ≤ cH := by positivity
  have hpi := Real.pi_pos
  refine ⟨36 * KΛ / π + (4 + 64 / π) + 171 / (10 * π) * cH + 60 / π * ML, 5, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    have : Real.exp 1 ≤ X := by have := Real.exp_one_lt_d9; linarith
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  set L := Real.log X with hLdef
  have hx3 : (125 : ℝ) ≤ X ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hX 3; norm_num at this; linarith
  obtain ⟨T, hT1, hT2, hgap⟩ := exists_good_T hRH A hA (X ^ 3) (by linarith)
  set δ := 1 / (4 * (4 * A * Real.log (X ^ 3 + 4) + 1))
  have hδ0 : 0 < δ := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ X ^ 3 + 4 by linarith); positivity
  have hT3 : 3 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  set MH := C32 + KL * Real.log (Bu T) + 2 * A * Real.log (T + 3) / δ with hMHdef
  have hH : ∀ σ : ℝ, 1 / 10 ≤ σ → σ ≤ 2 →
      ‖deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) / riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ MH ∧
      ‖deriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) /
        riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ MH := by
    intro σ h1 h2
    constructor
    · have := horiz_bound hRH C32 hC32 A hA T δ (by rw [abs_of_pos hT0]; exact hT3) hδ0
        (fun ρ hρ a b => (hgap ρ hρ a b).1) σ h1 h2
      rw [abs_of_pos hT0] at this; exact this
    · have := horiz_bound hRH C32 hC32 A hA (-T) δ (by rw [abs_neg, abs_of_pos hT0]; exact hT3) hδ0
        (fun ρ hρ a b => by rw [sub_neg_eq_add]; exact (hgap ρ hρ a b).2) σ h1 h2
      have e1 : Bu (-T) = Bu T := by simp [Bu]
      rw [e1, abs_neg, abs_of_pos hT0] at this; exact this
  have hgapT : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T ∧ ρ.im ≠ -T := by
    intro ρ hρ a b
    obtain ⟨g1, g2⟩ := hgap ρ hρ a b
    constructor
    · intro h; rw [h, sub_self, abs_zero] at g1; linarith
    · intro h; rw [h, neg_add_cancel, abs_zero] at g2; linarith
  obtain ⟨b1, b2, b3, b4, b5⟩ := log_bounds2 X T X hX hT1 hT2 le_rfl (by linarith)
  rw [← hLdef] at b1 b2 b3 b4 b5
  -- the bound on `MH`
  have hMH : MH ≤ cH * L ^ 2 := by
    have hBu := log_Bu_le T (by rw [abs_of_pos hT0]; exact hT3)
    rw [abs_of_pos hT0] at hBu
    have hδinv : 1 / δ ≤ (64 * A + 4) * L := by
      simp only [δ, one_div_one_div]; nlinarith
    have hLL : L ≤ L ^ 2 := by nlinarith
    have h1 : KL * Real.log (Bu T) ≤ 4 * KL * cB * L ^ 2 := by
      have : Real.log (Bu T) ≤ cB * (4 * L) := hBu.trans (by gcongr)
      calc KL * Real.log (Bu T) ≤ KL * (cB * (4 * L)) := by gcongr
        _ = 4 * KL * cB * L := by ring
        _ ≤ 4 * KL * cB * L ^ 2 := by gcongr
    have h2 : 2 * A * Real.log (T + 3) / δ ≤ 8 * A * (64 * A + 4) * L ^ 2 := by
      rw [div_eq_mul_one_div]
      have hl0 : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
      calc 2 * A * Real.log (T + 3) * (1 / δ) ≤ 2 * A * (4 * L) * ((64 * A + 4) * L) := by
            gcongr
        _ = 8 * A * (64 * A + 4) * L ^ 2 := by ring
    have h3 : C32 ≤ C32 * L ^ 2 := le_mul_of_one_le_right hC320 (by nlinarith)
    have e : cH * L ^ 2 = C32 * L ^ 2 + 4 * KL * cB * L ^ 2 + 8 * A * (64 * A + 4) * L ^ 2 := by
      rw [hcH]; ring
    rw [hMHdef, e]
    linarith
  refine ⟨T, hT1, hT2, fun y hy => ?_⟩
  have hy2 : 2 ≤ y := hy.1
  have hE := explicit_at hRH ML hML0 hML MH T hT3 hgapT hH y hy2
  refine hE.trans ?_
  obtain ⟨c1, c2, c3, c4, c5⟩ := log_bounds_range X T y hX hT1 hT2 (by linarith only [hy.1]) hy.2
  rw [← hLdef] at c1 c2 c3 c4 c5
  have hX10 : 1 ≤ X ^ (1 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hy10 : y ^ (1 / 10 : ℝ) ≤ 3 * X ^ (1 / 10 : ℝ) := by
    calc y ^ (1 / 10 : ℝ) ≤ (3 * X) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by linarith) hy.2 (by norm_num)
      _ = 3 ^ (1 / 10 : ℝ) * X ^ (1 / 10 : ℝ) := Real.mul_rpow (by norm_num) hX0.le
      _ ≤ 3 * X ^ (1 / 10 : ℝ) := by
          have : (3 : ℝ) ^ (1 / 10 : ℝ) ≤ 3 := by
            calc (3 : ℝ) ^ (1 / 10 : ℝ) ≤ 3 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 3 := Real.rpow_one 3
          exact mul_le_mul_of_nonneg_right this (by positivity)
  have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL1]
  set W := X ^ (1 / 10 : ℝ) * L ^ 2 with hW
  have hW1 : 1 ≤ W := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ X ^ (1 / 10 : ℝ) * L ^ 2 := mul_le_mul hX10 hL2 (by norm_num) (by linarith)
  have hL2W : L ^ 2 ≤ W := by
    calc L ^ 2 = 1 * L ^ 2 := by ring
      _ ≤ X ^ (1 / 10 : ℝ) * L ^ 2 := by gcongr
  have hK := KΛ_nonneg
  -- the Perron term
  have hP1 : KΛ * y ^ 2 * (y + 1) / (π * T) ≤ 36 * KΛ / π * W := by
    have hy2' : y ^ 2 ≤ 9 * X ^ 2 := by nlinarith only [hy.1, hy.2, hX]
    have hy1' : y + 1 ≤ 4 * X := by linarith only [hy.2, hX]
    have h36 : y ^ 2 * (y + 1) ≤ 36 * T := by
      calc y ^ 2 * (y + 1) ≤ 9 * X ^ 2 * (4 * X) := by gcongr
        _ = 36 * X ^ 3 := by ring
        _ ≤ 36 * T := by linarith only [hT1]
    calc KΛ * y ^ 2 * (y + 1) / (π * T) = KΛ * (y ^ 2 * (y + 1)) / (π * T) := by ring
      _ ≤ KΛ * (36 * T) / (π * T) := by gcongr
      _ = 36 * KΛ / π := by field_simp
      _ ≤ 36 * KΛ / π * W := le_mul_of_one_le_right (by positivity) hW1
  have hP2 : 2 * Real.log (y + 1) * (1 + 4 * Real.log (T + 1) / π) ≤ (4 + 64 / π) * W := by
    have hl0 : 0 ≤ Real.log (y + 1) := Real.log_nonneg (by linarith only [hy2])
    have hlT : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith only [hT0])
    have hLL : L ≤ L ^ 2 := by nlinarith only [hL1]
    have h1 : 1 + 4 * Real.log (T + 1) / π ≤ 1 + 4 * (4 * L) / π := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c1 (by norm_num : (0 : ℝ) ≤ 4))
        hpi.le
      linarith
    calc 2 * Real.log (y + 1) * (1 + 4 * Real.log (T + 1) / π)
        ≤ 2 * (2 * L) * (1 + 4 * (4 * L) / π) :=
          mul_le_mul (mul_le_mul_of_nonneg_left c5 (by norm_num)) h1 (by positivity) (by positivity)
      _ = 4 * L + 64 / π * (L * L) := by ring
      _ ≤ 4 * L ^ 2 + 64 / π * L ^ 2 := by
          have : L * L = L ^ 2 := by ring
          rw [this]; gcongr
      _ = (4 + 64 / π) * L ^ 2 := by ring
      _ ≤ (4 + 64 / π) * W := by gcongr
  -- the horizontal and left terms
  have hMH0 : 0 ≤ MH := (norm_nonneg _).trans (hH 1 (by norm_num) (by norm_num)).1
  have hQ1 : MH * y ^ 2 / T ≤ 9 * cH * W := by
    have h9 : y ^ 2 / T ≤ 9 := by
      rw [div_le_iff₀ hT0]
      have : y ^ 2 ≤ 9 * X ^ 2 := by nlinarith only [hy.1, hy.2, hX]
      have hx2 : X ^ 2 ≤ X ^ 3 := by nlinarith only [hX]
      linarith only [this, hx2, hT1]
    calc MH * y ^ 2 / T = MH * (y ^ 2 / T) := by ring
      _ ≤ (cH * L ^ 2) * 9 := mul_le_mul hMH h9 (by positivity) (by positivity)
      _ = 9 * cH * L ^ 2 := by ring
      _ ≤ 9 * cH * W := by gcongr
  have hQ2 : ML * Real.log (T + 3) * y ^ (1 / 10 : ℝ) * (2 * Real.log (2 * (T / (1 / 10)) + 1)) ≤
      120 * ML * W := by
    have h0 : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith only [hT0])
    have h0' : 0 ≤ Real.log (2 * (T / (1 / 10)) + 1) := Real.log_nonneg (by
      have : 0 ≤ T / (1 / 10) := by positivity
      linarith only [this])
    calc ML * Real.log (T + 3) * y ^ (1 / 10 : ℝ) * (2 * Real.log (2 * (T / (1 / 10)) + 1))
        ≤ ML * (4 * L) * (3 * X ^ (1 / 10 : ℝ)) * (2 * (5 * L)) := by gcongr
      _ = 120 * ML * W := by rw [hW]; ring
  have hQ : 1 / (2 * π) * (2 * ((19 / 10) * (MH * y ^ 2 / T)) +
        ML * Real.log (T + 3) * y ^ (1 / 10 : ℝ) * (2 * Real.log (2 * (T / (1 / 10)) + 1))) ≤
      (171 / (10 * π) * cH + 60 / π * ML) * W := by
    calc _ ≤ 1 / (2 * π) * (2 * ((19 / 10) * (9 * cH * W)) + 120 * ML * W) := by gcongr
      _ = (171 / (10 * π) * cH + 60 / π * ML) * W := by field_simp; ring
  have e : (36 * KΛ / π + (4 + 64 / π) + 171 / (10 * π) * cH + 60 / π * ML) *
      X ^ (1 / 10 : ℝ) * L ^ 2 = (36 * KΛ / π + (4 + 64 / π) + 171 / (10 * π) * cH + 60 / π * ML) * W := by
    rw [hW]; ring
  rw [e]
  linarith

end

end E4RH

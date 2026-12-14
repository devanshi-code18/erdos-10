import E8.ShiftKernel
import E8.VarianceAssembly

/-! # Section 6: concrete end of the circle-method reduction

The only assumptions here are the actual local analytic estimates and the
bump/scale conditions. No theorem in this file claims that Theorem 6.1 follows
from the five cited literature inputs alone.
-/

namespace E8.Assembly
open ShiftKernel
open MeasureTheory

noncomputable section

/-- The true Fourier coefficient `-2` and the Parseval argument are now supplied
by the section's actual shift construction, not assumed. -/
theorem localVariance_of_paperKernel {k N L d : ℕ} {Y C : ℝ} {w : ℝ → ℝ}
    (hY : 0 < Y) (hk : 1 ≤ k) (hL : 0 < L) (hd : 1 ≤ d)
    (hLong : (longBudget k : ℝ) * (2 : ℝ)^L ≤ Y / 16)
    (hLow : 2 * (2 : ℝ)^blockBits k ≤ Y / 8)
    (hHigh : (2 : ℝ)^d * (2 : ℝ)^blockBits k ≤ Y / 16)
    (hw : ∀ x : ℝ, 3 / 4 ≤ x → x ≤ 2 → w x = 1)
    (low : CircleL2)
    (pieces : WeightedPieces k Y C
      (weightedFull Y w L (longBudget k) (blockBits k) (blockBits k) d - low))
    (hLowCoeff : ∀ n ∈ oddShell (k - 1) N Y, ‖fourierCoeff (⇑low) (n : ℤ)‖ ≤ 1 / 2) :
    LocalVariance k N Y (4 * C) :=
  localVariance_of_weightedPieces _ low pieces
    (weightedFull_coeff_on_oddShell hY hk hL hd hLong hLow hHigh hw) hLowCoeff

/-- Exact shell-level assumptions still needed to apply the checked counting
argument: the retained low-zero coefficient estimate and the weighted error
bounds on the actual circle decomposition. -/
def PaperShellEstimates (w : ℝ → ℝ) (C X₀ : ℝ) (K₀ : ℕ) : Prop :=
  ∀ (X : ℝ) (k N : ℕ), X₀ ≤ X → 0<X → 3≤k → K₀≤k → (k:ℝ)≤Real.log X →
    (N:ℝ)≤X → X^(99/100:ℝ)≤(N:ℝ) →
    let Y := (N:ℝ)/2
    ∃ (L d : ℕ) (low : CircleL2),
      0 < L ∧ 1 ≤ d ∧ (longBudget k : ℝ)*(2:ℝ)^L≤Y/16 ∧
      2*(2:ℝ)^blockBits k≤Y/8 ∧ (2:ℝ)^d*(2:ℝ)^blockBits k≤Y/16 ∧
      Nonempty (WeightedPieces k Y C
        (weightedFull Y w L (longBudget k) (blockBits k) (blockBits k) d - low)) ∧
      ∀ n ∈ oddShell (k-1) N Y, ‖fourierCoeff (⇑low) (n:ℤ)‖ ≤ 1/2

/-- The conclusion of Theorem 6.1 is derived once the explicit local arc
hypotheses above hold. In this theorem neither Parseval nor the value of the
full coefficient at an exception is a hypothesis. -/
theorem exceptional_bound_of_paperShellEstimates {w : ℝ → ℝ} {C X₀ : ℝ}
    (hC : 0≤C) (K₀ : ℕ) (hw : ∀ x : ℝ, 3/4≤x → x≤2 → w x=1)
    (hShell : PaperShellEstimates w C X₀ K₀) :
    ∃ K > 0, ∀ (X : ℝ) (k : ℕ), X₀≤X → 0<X → 3≤k → (k:ℝ)≤Real.log X →
      ((bad k ⌊X⌋₊).card : ℝ) ≤ K * X * Real.exp (-(k:ℝ)/200) := by
  refine ⟨2*(4*(4*C)*Real.exp (1/8)+1)+Real.exp ((K₀:ℝ)/200),by positivity,?_⟩
  apply exceptional_bound_of_localVariance (show 0≤4*C by positivity) K₀
  intro X k N hX₀ hX hk hK hkX hNX hNX'
  obtain ⟨L,d,low,hL,hd,h1,h2,h3,⟨pieces⟩,hcoeff⟩ :=
    hShell X k N hX₀ hX hk hK hkX hNX hNX'
  have hp : 0<(N:ℝ) := lt_of_lt_of_le (by positivity) hNX'
  exact localVariance_of_paperKernel (by positivity) (by omega) hL hd h1 h2 h3 hw low pieces hcoeff

/-- Polylogarithmic loss corollary for the budget `k ≥ 200A log log X`. -/
theorem decay_le_log_rpow {X A : ℝ} {k : ℕ} (hX : 1 < X)
    (hk : 200*A*Real.log (Real.log X) ≤ (k:ℝ)) :
    Real.exp (-(k:ℝ)/200) ≤ (Real.log X)^(-A) := by
  rw [Real.rpow_def_of_pos (Real.log_pos hX),Real.exp_le_exp]
  linarith

/-- Power-saving corollary for the budget `k ≥ a log X`. -/
theorem X_mul_decay_le_power {X a : ℝ} {k : ℕ} (hX : 0 < X)
    (hk : a*Real.log X ≤ (k:ℝ)) :
    X*Real.exp (-(k:ℝ)/200) ≤ X^(1-a/200:ℝ) := by
  rw [Real.rpow_def_of_pos hX]
  conv_lhs => rw [← Real.exp_log hX,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end
end E8.Assembly

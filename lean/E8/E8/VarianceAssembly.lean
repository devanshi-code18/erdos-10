import E8.Assembly
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Weighted L² input to Step 6

The corrected function is the full weighted difference minus the weighted low-zeta correction,
both in complex L² on the unit additive circle. Four supplied squared-energy estimates bound its
norm by triangle inequality and finite Cauchy–Schwarz; the normalized Haar Fourier basis
supplies Parseval. The decomposition, four estimates, and two coefficient facts are hypotheses.
No assertion about Steps 1–5 or the unconditional growing-budget theorem is made.
-/

namespace E8.Assembly

open MeasureTheory
open scoped BigOperators

/-- Complex L² on `ℝ / ℤ` with Haar probability measure, as in Mathlib's Fourier basis. -/
noncomputable abbrev CircleL2 := Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))

/-- Triangle inequality followed by finite Cauchy–Schwarz in an arbitrary seminormed group. -/
lemma norm_finset_sum_sq_le_card_mul_sum_sq {ι E : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (f : ι → E) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)

/-- The four weight/region groups in the corrected Fourier function. The small-energy
piece combines minor arcs, the major-arc remainder, and the Poisson tails; the nonparity
piece combines principal and zero terms at denominators greater than two. -/
structure WeightedPieces (k : ℕ) (Y C : ℝ) (corrected : CircleL2) where
  offHigh : CircleL2
  nonparity : CircleL2
  highZeta : CircleL2
  smallError : CircleL2
  decompose : corrected = offHigh + nonparity + highZeta + smallError
  offHigh_sq : ‖offHigh‖ ^ 2 ≤ C * Y * (1 - (1 : ℝ) / 350) ^ (2 * longBudget k - 2)
  nonparity_sq : ‖nonparity‖ ^ 2 ≤ C * Y * ((2 : ℝ) ^ blockBits k) ^ (-(1 / 4 : ℝ))
  highZeta_sq : ‖highZeta‖ ^ 2 ≤ C * Y * ((2 : ℝ) ^ blockBits k) ^ (-(1 / 2 : ℝ))
  smallError_sq : ‖smallError‖ ^ 2 ≤ C * Y * Y ^ (-(7 / 1000 : ℝ))

/-- Sum the four squared energies without an orthogonality or disjointness assumption. -/
theorem WeightedPieces.norm_sq_le {k : ℕ} {Y C : ℝ} {corrected : CircleL2}
    (P : WeightedPieces k Y C corrected) : ‖corrected‖ ^ 2 ≤ (4 * C) * Y * loss k Y := by
  let f : Fin 4 → CircleL2 := ![P.offHigh, P.nonparity, P.highZeta, P.smallError]
  have hsum : ∑ i : Fin 4, f i = corrected := by
    rw [P.decompose]
    simp [f, Fin.sum_univ_succ, add_assoc]
  have hfour := norm_finset_sum_sq_le_card_mul_sum_sq Finset.univ f
  rw [hsum] at hfour
  have hsq : (∑ i : Fin 4, ‖f i‖ ^ 2) =
      ‖P.offHigh‖ ^ 2 + ‖P.nonparity‖ ^ 2 + ‖P.highZeta‖ ^ 2 + ‖P.smallError‖ ^ 2 := by
    simp [f, Fin.sum_univ_succ, add_assoc]
  rw [hsq, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hfour
  unfold loss
  linarith only [hfour, P.offHigh_sq, P.nonparity_sq, P.highZeta_sq, P.smallError_sq]

/-- Fourier coefficients of L² subtraction, via the linear Fourier basis representation. -/
lemma circle_fourierCoeff_sub (full low : CircleL2) (n : ℤ) :
    fourierCoeff (⇑(full - low)) n = fourierCoeff (⇑full) n - fourierCoeff (⇑low) n := by
  simp only [← fourierBasis_repr, map_sub]
  rfl

/-- Parseval in `Lp` norm form, with no unnormalized interval factor. -/
lemma circle_parseval_norm (f : CircleL2) :
    HasSum (fun i : ℤ => ‖fourierCoeff (⇑f) i‖ ^ 2) (‖f‖ ^ 2) := by
  simp_rw [← fourierBasis_repr]
  have hr : HasSum (fun i : ℤ => ‖fourierBasis.repr f i‖ ^ 2) (‖fourierBasis.repr f‖ ^ 2) := by
    apply_mod_cast lp.hasSum_norm ?_ (fourierBasis.repr f)
    simp
  simpa using hr

/-- Convert an integral estimate in the paper to the squared `Lp` norm. -/
lemma circle_norm_sq_eq_integral (f : CircleL2) :
    ‖f‖ ^ 2 = ∫ t : UnitAddCircle, ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle :=
  (circle_parseval_norm f).unique (hasSum_sq_fourierCoeff f)

/-- Finite Bessel on natural frequencies, directly from Parseval. -/
lemma circle_bessel_nat (f : CircleL2) (s : Finset ℕ) :
    (∑ n ∈ s, ‖fourierCoeff (⇑f) (n : ℤ)‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  let c : ℤ → ℝ := fun i => ‖fourierCoeff (⇑f) i‖ ^ 2
  have h : HasSum c (‖f‖ ^ 2) := circle_parseval_norm f
  calc
    _ = ∑ i ∈ s.map e, c i := by rw [Finset.sum_map]; rfl
    _ ≤ ∑' i, c i := h.summable.sum_le_tsum _ (fun i _ => sq_nonneg _)
    _ = _ := h.tsum_eq

/-- Construct the counting input from genuine circle Fourier coefficients and an L² bound.
Parseval and compatibility with subtraction are proved, not assumed as extra hypotheses. -/
theorem localVariance_of_circleL2 {k N : ℕ} {Y C : ℝ} (full low : CircleL2)
    (hFull : ∀ n ∈ oddShell (k - 1) N Y, fourierCoeff (⇑full) (n : ℤ) = -2)
    (hLow : ∀ n ∈ oddShell (k - 1) N Y, ‖fourierCoeff (⇑low) (n : ℤ)‖ ≤ 1 / 2)
    (hEnergy : ‖full - low‖ ^ 2 ≤ C * Y * loss k Y) : LocalVariance k N Y C := by
  refine ⟨fun n => fourierCoeff (⇑full) n, fun n => fourierCoeff (⇑low) n,
    ‖full - low‖ ^ 2, hFull, hLow, ?_, hEnergy⟩
  simpa only [circle_fourierCoeff_sub] using circle_bessel_nat (full - low) (oddShell (k - 1) N Y)

/-- Assemble the four shell estimates and the two coefficient facts into `LocalVariance`,
with a factor of four and no artificial Parseval hypothesis. -/
theorem localVariance_of_weightedPieces {k N : ℕ} {Y C : ℝ} (full low : CircleL2)
    (P : WeightedPieces k Y C (full - low))
    (hFull : ∀ n ∈ oddShell (k - 1) N Y, fourierCoeff (⇑full) (n : ℤ) = -2)
    (hLow : ∀ n ∈ oddShell (k - 1) N Y, ‖fourierCoeff (⇑low) (n : ℤ)‖ ≤ 1 / 2) :
    LocalVariance k N Y (4 * C) :=
  localVariance_of_circleL2 full low hFull hLow P.norm_sq_le

end E8.Assembly

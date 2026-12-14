import E8.Inputs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cutoff adapter for the character explicit formula

Kedlaya, §11.1 prints the character explicit formula for an integer `x` and a strict height
cutoff, and its displayed formula has no principal main term. We use its
nonprincipal formula only at conductors `r > 1`, and name the separate
conductor-one (zeta) input explicitly. `B` is the negative of the printed
`b(χ)`; no property of that Laurent coefficient is used in the adapter.
Kedlaya 10.1 uses half weight at the integer endpoint, a bounded trivial-zero
term and a nearest-prime-power error. For `2 ≤ T ≤ x`, changing the endpoint
costs at most `log x / 2`, the nearest-prime-power error is at most `log x`,
and `log(xT) ≤ 2 log x`. `hZeta` is the resulting normalized input, not a
proof of Chapter 10. Similarly, `hCount` names the two signed height bands
including a bound at small heights; the quantitative count is not derived here.

The strict-to-inclusive height adapter has no counting hypothesis when `T < x`.
For real abscissae, the unit-height count gives the same error in the range
`T² ≤ t`, which suffices for the paper's window. The rounding argument by
itself leaves a term `O(T log(r(T+2)))` when `T² > t`, so it does not establish
I3 on that remaining range.
-/

namespace E8

open Set
open scoped BigOperators

/-- Kedlaya's strict height cutoff. -/
def strictTruncatedDirichletZeros {r : ℕ+}
    (χ : DirichletCharacter ℂ (r : ℕ)) (T : ℝ) : Set ℂ :=
  {ρ | IsDirichletZero χ ρ ∧ |ρ.im| < T}

/-- The finite sum of zero primitives appearing in the sharp explicit formula. -/
noncomputable def explicitZeroPrimitives {r : ℕ+}
    (χ : DirichletCharacter ℂ (r : ℕ)) (Z : Finset ℂ) (t : ℝ) : ℂ :=
  ∑ ρ ∈ Z, (dirichletZeroMultiplicity χ ρ : ℂ) * Complex.cpow (t : ℂ) ρ / ρ

/-- Main term, negative zero sum, and a constant independent of the cutoffs. -/
noncomputable def sharpExplicitMain {r : ℕ+}
    (χ : DirichletCharacter ℂ (r : ℕ)) (Z : Finset ℂ) (B : ℂ) (t : ℝ) : ℂ :=
  (if (r : ℕ) = 1 then (1 : ℂ) else 0) * (t : ℂ) - explicitZeroPrimitives χ Z t + B

/-- Integer-abscissa, strict-height literature input on a specified conductor
range. At `r ≠ 1` the coefficient of `x` is zero as in Kedlaya §11.1; at `r = 1`
this is a separate von Mangoldt explicit-formula input for ζ (Kedlaya, Theorem 10.1),
not a reading of the displayed formula of §11.1. -/
def StrictIntegerExplicitFormulaOn (allowed : ℕ+ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (r : ℕ+), allowed r → ∀ (χ : DirichletCharacter ℂ (r : ℕ)), χ.IsPrimitive →
      ∃ B : ℂ, ∀ (x : ℕ) (T : ℝ), 2 ≤ T → T ≤ (x : ℝ) →
        ∃ hZ : (strictTruncatedDirichletZeros χ T).Finite,
          ‖characterPsi χ x - sharpExplicitMain χ hZ.toFinset B x‖ ≤
            C * ((x : ℝ) / T) * Real.log (((r : ℕ) : ℝ) * (x : ℝ)) ^ 2

/-- The signed unit-height count, written for absolute heights by adding the
positive and negative bands. Each zero is counted by analytic multiplicity.
Finite subsets suffice for the adapter; the bound includes `j = 0` and uses
`log(r(2+j))` so that it is meaningful also there. This is an explicit input,
not a theorem proved from the integer explicit formula. -/
def DirichletUnitHeightCount : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (r : ℕ+) (χ : DirichletCharacter ℂ (r : ℕ)), χ.IsPrimitive →
      ∀ (j : ℕ) (Z : Finset ℂ),
        (∀ ρ ∈ Z, IsDirichletZero χ ρ ∧ (j : ℝ) ≤ |ρ.im| ∧ |ρ.im| ≤ (j : ℝ) + 1) →
        (∑ ρ ∈ Z, (dirichletZeroMultiplicity χ ρ : ℝ)) ≤
          C * Real.log (((r : ℕ) : ℝ) * (2 + (j : ℝ)))

private theorem exists_strict_height_eq_closed {r : ℕ+}
    (χ : DirichletCharacter ℂ (r : ℕ)) {T X : ℝ} (hTX : T < X)
    (hfin : (strictTruncatedDirichletZeros χ X).Finite) :
    ∃ U : ℝ, T < U ∧ U ≤ X ∧
      strictTruncatedDirichletZeros χ U = truncatedDirichletZeros χ T := by
  classical
  let F := hfin.toFinset.filter (fun ρ : ℂ => T < |ρ.im|)
  have hF (ρ : ℂ) : ρ ∈ F ↔ IsDirichletZero χ ρ ∧ |ρ.im| < X ∧ T < |ρ.im| := by
    change ρ ∈ hfin.toFinset.filter (fun ρ : ℂ => T < |ρ.im|) ↔ _
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    change ((IsDirichletZero χ ρ ∧ |ρ.im| < X) ∧ T < |ρ.im|) ↔ _
    exact and_assoc
  by_cases hne : F.Nonempty
  · obtain ⟨ρ₀, hρ₀, hmin⟩ := F.exists_min_image (fun ρ : ℂ => |ρ.im|) hne
    obtain ⟨_, hρX, hTρ⟩ := (hF _).mp hρ₀
    refine ⟨|ρ₀.im|, hTρ, hρX.le, ?_⟩
    ext ρ
    change (IsDirichletZero χ ρ ∧ |ρ.im| < |ρ₀.im|) ↔ (IsDirichletZero χ ρ ∧ |ρ.im| ≤ T)
    constructor
    · rintro ⟨hz, hlt⟩
      refine ⟨hz, le_of_not_gt fun hgt => ?_⟩
      exact (not_le_of_gt hlt) (hmin _ ((hF _).mpr ⟨hz, hlt.trans hρX, hgt⟩))
    · rintro ⟨hz, hle⟩
      exact ⟨hz, hle.trans_lt hTρ⟩
  · refine ⟨X, hTX, le_rfl, ?_⟩
    ext ρ
    change (IsDirichletZero χ ρ ∧ |ρ.im| < X) ↔ (IsDirichletZero χ ρ ∧ |ρ.im| ≤ T)
    constructor
    · rintro ⟨hz, hlt⟩
      exact ⟨hz, le_of_not_gt fun hgt => hne ⟨ρ, (hF _).mpr ⟨hz, hlt, hgt⟩⟩⟩
    · rintro ⟨hz, hle⟩
      exact ⟨hz, hle.trans_lt hTX⟩

/-- Passing from strict to inclusive height at an integer cutoff strictly larger
than `T`. A finite zero set at height `x` lets us increase the strict cutoff
without picking up any extra zeros. The error constant is unchanged. -/
theorem integer_strict_to_closed_height {r : ℕ+}
    (χ : DirichletCharacter ℂ (r : ℕ)) {C : ℝ} (hC : 0 ≤ C) (B : ℂ)
    (hInt : ∀ (x : ℕ) (U : ℝ), 2 ≤ U → U ≤ (x : ℝ) →
      ∃ hZ : (strictTruncatedDirichletZeros χ U).Finite,
        ‖characterPsi χ x - sharpExplicitMain χ hZ.toFinset B x‖ ≤
          C * ((x : ℝ) / U) * Real.log (((r : ℕ) : ℝ) * (x : ℝ)) ^ 2)
    (x : ℕ) {T : ℝ} (hT : 2 ≤ T) (hTx : T < (x : ℝ)) :
    ∃ hZ : (truncatedDirichletZeros χ T).Finite,
      ‖characterPsi χ x - sharpExplicitMain χ hZ.toFinset B x‖ ≤
        C * ((x : ℝ) / T) * Real.log (((r : ℕ) : ℝ) * (x : ℝ)) ^ 2 := by
  obtain ⟨hfin, _⟩ := hInt x x (hT.trans hTx.le) le_rfl
  obtain ⟨U, hTU, hUx, heq⟩ := exists_strict_height_eq_closed χ hTx hfin
  obtain ⟨hZ, hbound⟩ := hInt x U (hT.trans hTU.le) hUx
  have hfin' : (truncatedDirichletZeros χ T).Finite := heq ▸ hZ
  have hZeq : hZ.toFinset = hfin'.toFinset := by
    ext ρ
    simp only [heq]
  refine ⟨hfin', ?_⟩
  rw [hZeq] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by linarith) hTU.le) hC) (sq_nonneg _))

/-- Summing the independent unit-height input over bins gives a bound for the
multiplicity mass up to `T`. Empty bins and real zeros need no exception. -/
theorem dirichletZeroMass_le_of_unitHeight (hCount : DirichletUnitHeightCount) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ+) (χ : DirichletCharacter ℂ (r : ℕ)), χ.IsPrimitive →
        ∀ (T : ℝ), 0 ≤ T → ∀ (Z : Finset ℂ), (∀ ρ ∈ Z, ρ ∈ truncatedDirichletZeros χ T) →
          (∑ ρ ∈ Z, (dirichletZeroMultiplicity χ ρ : ℝ)) ≤
            C * (T + 1) * Real.log (((r : ℕ) : ℝ) * (T + 2)) := by
  obtain ⟨C, hC, hCount⟩ := hCount
  refine ⟨C, hC, ?_⟩
  intro r χ hχ T hT Z hZ
  classical
  let bin (ρ : ℂ) : ℕ := ⌊|ρ.im|⌋₊
  let J := Finset.range (⌊T⌋₊ + 1)
  let R : ℝ := ((r : ℕ) : ℝ)
  have hR : 1 ≤ R := by
    change (1 : ℝ) ≤ ((r : ℕ) : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt r.pos)
  have hmaps (ρ : ℂ) (hρ : ρ ∈ Z) : bin ρ ∈ J :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor (hZ ρ hρ).2))
  have hbin (j : ℕ) (hj : j ∈ J) :
      (∑ ρ ∈ Z with bin ρ = j, (dirichletZeroMultiplicity χ ρ : ℝ)) ≤
        C * Real.log (R * (T + 2)) := by
    have hbnd (ρ : ℂ) (hρ : ρ ∈ Z.filter (fun ρ => bin ρ = j)) :
        IsDirichletZero χ ρ ∧ (j : ℝ) ≤ |ρ.im| ∧ |ρ.im| ≤ (j : ℝ) + 1 := by
      obtain ⟨hmem, hbin⟩ := Finset.mem_filter.mp hρ
      exact ⟨(hZ ρ hmem).1, by simpa only [← hbin] using Nat.floor_le (abs_nonneg ρ.im),
        by simpa only [← hbin] using (Nat.lt_floor_add_one |ρ.im|).le⟩
    have hjT : (j : ℝ) ≤ T :=
      (Nat.le_floor_iff hT).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    refine (hCount r χ hχ j _ hbnd).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact Real.log_le_log (show 0 < R * (2 + (j : ℝ)) from
      mul_pos (by linarith) (by positivity))
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  calc
    _ = ∑ j ∈ J, ∑ ρ ∈ Z with bin ρ = j, (dirichletZeroMultiplicity χ ρ : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _j ∈ J, C * Real.log (R * (T + 2)) := Finset.sum_le_sum hbin
    _ = (↑⌊T⌋₊ + 1 : ℝ) * (C * Real.log (R * (T + 2))) := by
      simp [J, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hlog : 0 ≤ Real.log (R * (T + 2)) := Real.log_nonneg (by nlinarith)
      rw [mul_comm C (T + 1), mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le hT]) (mul_nonneg hC.le hlog)

private theorem norm_psi_succ_floor_sub {r : ℕ+} (χ : DirichletCharacter ℂ (r : ℕ))
    (t : ℝ) :
    ‖characterPsi χ (↑(⌊t⌋₊ + 1 : ℕ) : ℝ) - characterPsi χ t‖ ≤
      Real.log (↑(⌊t⌋₊ + 1 : ℕ) : ℝ) := by
  let n : ℕ := ⌊t⌋₊ + 1
  have heq : characterPsi χ (n : ℝ) = characterPsi χ t +
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod (r : ℕ)) := by
    unfold characterPsi
    rw [Nat.floor_natCast, Finset.sum_range_succ]
  change ‖characterPsi χ (n : ℝ) - characterPsi χ t‖ ≤ _
  rw [heq, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
    ArithmeticFunction.vonMangoldt_le_log

private theorem norm_zero_primitive_sub_le (m : ℕ) {ρ : ℂ} (hρ : ρ ≠ 0) (hre : ρ.re ≤ 1)
    {t x : ℝ} (ht : 1 ≤ t) (htx : t ≤ x) (hdist : x - t ≤ 1) :
    ‖(m : ℂ) * Complex.cpow (x : ℂ) ρ / ρ - (m : ℂ) * Complex.cpow (t : ℂ) ρ / ρ‖ ≤ m := by
  let f (u : ℝ) := (m : ℂ) * Complex.cpow (u : ℂ) ρ / ρ
  let f' (u : ℝ) := (m : ℂ) * (u : ℂ) ^ (ρ - 1)
  have hD (u : ℝ) (hu : u ∈ Icc t x) : HasDerivWithinAt f (f' u) (Icc t x) u := by
    have hu₀ : 0 < u := zero_lt_one.trans_le (ht.trans hu.1)
    apply HasDerivAt.hasDerivWithinAt
    convert (((hasDerivAt_ofReal_cpow_const hu₀.ne' hρ).const_mul (m : ℂ)).div_const ρ) using 1
    dsimp [f']
    rw [mul_left_comm (m : ℂ), mul_div_cancel_left₀ _ hρ]
  have hB (u : ℝ) (hu : u ∈ Ico t x) : ‖f' u‖ ≤ (m : ℝ) := by
    have hu₁ := ht.trans hu.1
    have hu₀ : 0 < u := zero_lt_one.trans_le hu₁
    dsimp [f']
    rw [norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hu₀]
    apply mul_le_of_le_one_right (by positivity)
    exact Real.rpow_le_one_of_one_le_of_nonpos hu₁ (by simpa using sub_nonpos.mpr hre)
  exact (norm_image_sub_le_of_norm_deriv_le_segment' hD hB x ⟨htx, le_rfl⟩).trans
    (mul_le_of_le_one_right (by positivity) hdist)

private theorem norm_explicitZeroPrimitives_sub_le {r : ℕ+}
    (χ : DirichletCharacter ℂ (r : ℕ)) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, IsDirichletZero χ ρ)
    {t x : ℝ} (ht : 1 ≤ t) (htx : t ≤ x) (hdist : x - t ≤ 1) :
    ‖explicitZeroPrimitives χ Z x - explicitZeroPrimitives χ Z t‖ ≤
      ∑ ρ ∈ Z, (dirichletZeroMultiplicity χ ρ : ℝ) := by
  simp only [explicitZeroPrimitives, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
  have hp := hZ ρ hρ
  have hnz : ρ ≠ 0 := by intro heq; have h := hp.1; simp [heq] at h
  exact norm_zero_primitive_sub_le _ hnz hp.2.1.le ht htx hdist

/-- Paper I3 with the additional small-height guard `T² ≤ t`. This is a
restriction of the range, not a change in the main term, multiplicity,
cutoff convention, or error order. -/
def I3SmallHeight : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (r : ℕ+) (χ : DirichletCharacter ℂ (r : ℕ)), χ.IsPrimitive →
      ∃ B : ℂ, ∀ (t T : ℝ), 2 ≤ T → T ^ 2 ≤ t →
        ∃ hZ : (truncatedDirichletZeros χ T).Finite,
          ‖characterPsi χ t - sharpExplicitMain χ hZ.toFinset B t‖ ≤
            C * (t / T) * Real.log (((r : ℕ) : ℝ) * t) ^ 2

/-- Pass to real `t` by taking the strictly larger integer `⌊t⌋₊+1`. The
character sum changes by at most one von Mangoldt term, the principal term by
at most one, and the zero sum by at most its multiplicity mass. The latter is
absorbed by the paper's error when `T² ≤ t`. The principal and nonprincipal
literature inputs are separate, and the unit-height estimate is explicit. -/
theorem smallHeight_explicitFormula_of_integer
    (hNonprincipal : StrictIntegerExplicitFormulaOn (fun r => (r : ℕ) ≠ 1))
    (hZeta : StrictIntegerExplicitFormulaOn (fun r => (r : ℕ) = 1))
    (hCount : DirichletUnitHeightCount) : I3SmallHeight := by
  obtain ⟨Cₙ, hCₙ, hN⟩ := hNonprincipal
  obtain ⟨Cζ, hCζ, hζ⟩ := hZeta
  obtain ⟨D, hD, hMass⟩ := dirichletZeroMass_le_of_unitHeight hCount
  let C := max Cₙ Cζ
  have hC : 0 < C := hCₙ.trans_le (le_max_left _ _)
  refine ⟨8 * C + 3 + 2 * D, by positivity, ?_⟩
  intro r χ hχ
  have hInt : ∃ B : ℂ, ∀ (x : ℕ) (U : ℝ), 2 ≤ U → U ≤ (x : ℝ) →
      ∃ hZ : (strictTruncatedDirichletZeros χ U).Finite,
        ‖characterPsi χ x - sharpExplicitMain χ hZ.toFinset B x‖ ≤
          C * ((x : ℝ) / U) * Real.log (((r : ℕ) : ℝ) * (x : ℝ)) ^ 2 := by
    have hChoice : ∃ c : ℝ, c ≤ C ∧
        ∃ B : ℂ, ∀ (x : ℕ) (U : ℝ), 2 ≤ U → U ≤ (x : ℝ) →
          ∃ hZ : (strictTruncatedDirichletZeros χ U).Finite,
            ‖characterPsi χ x - sharpExplicitMain χ hZ.toFinset B x‖ ≤
              c * ((x : ℝ) / U) * Real.log (((r : ℕ) : ℝ) * (x : ℝ)) ^ 2 := by
      by_cases hr : (r : ℕ) = 1
      · exact ⟨Cζ, le_max_right _ _, hζ r hr χ hχ⟩
      · exact ⟨Cₙ, le_max_left _ _, hN r hr χ hχ⟩
    obtain ⟨c, hc, B, hB⟩ := hChoice
    refine ⟨B, fun x U hU hUx => ?_⟩
    obtain ⟨hZ, hB⟩ := hB x U hU hUx
    exact ⟨hZ, hB.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (div_nonneg (by positivity) (by linarith))) (sq_nonneg _))⟩
  obtain ⟨B, hInt⟩ := hInt
  refine ⟨B, ?_⟩
  intro t T hT hTsq
  let n : ℕ := ⌊t⌋₊ + 1
  let R : ℝ := ((r : ℕ) : ℝ)
  let L := Real.log (R * t)
  let E := (t / T) * L ^ 2
  have hT₀ : 0 < T := by linarith
  have hRT : T + 2 ≤ t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hT) (show 0 ≤ T + 1 by linarith)]
  have ht₄ : 4 ≤ t := by linarith
  have ht₀ : 0 < t := by linarith
  have htn : t < (n : ℝ) := Nat.lt_succ_floor t
  have hn_t1 : (n : ℝ) ≤ t + 1 := by
    rw [show (n : ℝ) = (⌊t⌋₊ : ℝ) + 1 by simp [n]]
    exact add_le_add_left (Nat.floor_le ht₀.le) 1
  have hn_t2 : (n : ℝ) ≤ 2 * t := by linarith
  have hR : 1 ≤ R := by
    change (1 : ℝ) ≤ ((r : ℕ) : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt r.pos)
  have hR₀ : 0 < R := by linarith
  have hRt : 4 ≤ R * t := by nlinarith
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_three])
  have hD1 : 1 ≤ t / T := (le_div_iff₀ hT₀).mpr (by linarith)
  have hLE : L ≤ E := by
    dsimp [E]
    calc
      L ≤ L ^ 2 := by nlinarith
      _ ≤ (t / T) * L ^ 2 := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hD1 (sq_nonneg L)
  have h1E : 1 ≤ E := hL.trans hLE
  have hLogN : Real.log (R * (n : ℝ)) ≤ 2 * L := by
    have harg : R * (n : ℝ) ≤ (R * t) ^ (2 : ℕ) := by
      calc
        _ ≤ R * (2 * t) := mul_le_mul_of_nonneg_left hn_t2 hR₀.le
        _ ≤ _ := by nlinarith
    simpa only [Real.log_pow, Nat.cast_ofNat, L] using
      Real.log_le_log (mul_pos hR₀ (ht₀.trans htn)) harg
  obtain ⟨hZ, hbase⟩ := integer_strict_to_closed_height χ hC.le B hInt n hT
    (lt_of_le_of_lt (by linarith) htn)
  refine ⟨hZ, ?_⟩
  have hbase' : ‖characterPsi χ (n : ℝ) - sharpExplicitMain χ hZ.toFinset B (n : ℝ)‖ ≤ 8 * C * E := by
    have hscale : (n : ℝ) / T ≤ 2 * (t / T) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hn_t2 hT₀.le
    have hlog₀ : 0 ≤ Real.log (R * (n : ℝ)) :=
      Real.log_nonneg (by nlinarith)
    calc
      _ ≤ C * ((n : ℝ) / T) * Real.log (R * (n : ℝ)) ^ 2 := hbase
      _ ≤ C * (2 * (t / T)) * (2 * L) ^ 2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hscale hC.le)
          (pow_le_pow_left₀ hlog₀ hLogN 2) (sq_nonneg _) (by positivity)
      _ = 8 * C * E := by dsimp [E]; ring
  have hmass : (∑ ρ ∈ hZ.toFinset, (dirichletZeroMultiplicity χ ρ : ℝ)) ≤ 2 * D * E := by
    have hlog : Real.log (R * (T + 2)) ≤ L :=
      Real.log_le_log (mul_pos hR₀ (by linarith)) (mul_le_mul_of_nonneg_left hRT hR₀.le)
    have hTval : T + 1 ≤ 2 * (t / T) := by
      rw [← mul_div_assoc, le_div_iff₀ hT₀]
      nlinarith
    calc
      _ ≤ D * (T + 1) * Real.log (R * (T + 2)) :=
        hMass r χ hχ T hT₀.le hZ.toFinset (fun _ h => hZ.mem_toFinset.mp h)
      _ ≤ D * (2 * (t / T)) * L := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hTval hD.le) hlog
        · exact Real.log_nonneg (by nlinarith)
        · positivity
      _ = 2 * D * ((t / T) * L) := by ring
      _ ≤ 2 * D * E := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hzero : ‖explicitZeroPrimitives χ hZ.toFinset (n : ℝ) -
      explicitZeroPrimitives χ hZ.toFinset t‖ ≤ 2 * D * E :=
    (norm_explicitZeroPrimitives_sub_le χ hZ.toFinset
      (fun ρ h => (hZ.mem_toFinset.mp h).1) (by linarith) htn.le (by linarith)).trans hmass
  have hψ : ‖characterPsi χ t - characterPsi χ (n : ℝ)‖ ≤ 2 * E := by
    rw [norm_sub_rev]
    refine (norm_psi_succ_floor_sub χ t).trans ?_
    have hlog := Real.log_le_log (ht₀.trans htn)
      (show (n : ℝ) ≤ R * (n : ℝ) from by nlinarith)
    exact (hlog.trans hLogN).trans (mul_le_mul_of_nonneg_left hLE (by norm_num))
  have hMain : ‖sharpExplicitMain χ hZ.toFinset B (n : ℝ) -
      sharpExplicitMain χ hZ.toFinset B t‖ ≤ E + 2 * D * E := by
    let δ : ℂ := if (r : ℕ) = 1 then 1 else 0
    have hδ : ‖δ‖ ≤ 1 := by by_cases h : (r : ℕ) = 1 <;> simp [δ, h]
    have hdiff : ‖((n : ℝ) : ℂ) - (t : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr htn.le)]
      linarith
    have heq : sharpExplicitMain χ hZ.toFinset B (n : ℝ) -
        sharpExplicitMain χ hZ.toFinset B t =
          δ * (((n : ℝ) : ℂ) - (t : ℂ)) -
            (explicitZeroPrimitives χ hZ.toFinset (n : ℝ) -
              explicitZeroPrimitives χ hZ.toFinset t) := by
      unfold sharpExplicitMain δ
      ring
    rw [heq]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hzero)
    rw [norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hδ).trans hdiff).trans h1E
  have heq : characterPsi χ t - sharpExplicitMain χ hZ.toFinset B t =
      (characterPsi χ t - characterPsi χ (n : ℝ)) +
      ((characterPsi χ (n : ℝ) - sharpExplicitMain χ hZ.toFinset B (n : ℝ)) +
        (sharpExplicitMain χ hZ.toFinset B (n : ℝ) - sharpExplicitMain χ hZ.toFinset B t)) := by ring
  rw [heq]
  calc
    _ ≤ 2 * E + (8 * C * E + (E + 2 * D * E)) :=
      (norm_add_le _ _).trans (add_le_add hψ ((norm_add_le _ _).trans (add_le_add hbase' hMain)))
    _ = _ := by dsimp [E, L]; ring

/-- The paper's choice of `T` satisfies the adapter's small-height guard on the
whole window `[Y/2, 3Y]`. The explicit threshold `Y ≥ 128` also gives `T ≥ 2`. -/
theorem paper_window_smallHeight {Y t : ℝ} (hY : 128 ≤ Y) (ht : Y / 2 ≤ t) :
    2 ≤ Y ^ (79 / 500 : ℝ) ∧ (Y ^ (79 / 500 : ℝ)) ^ (2 : ℕ) ≤ t := by
  have hY₁ : 1 ≤ Y := (by norm_num : (1 : ℝ) ≤ 128).trans hY
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY₁
  have hroot : 2 ≤ Y ^ (1 / 7 : ℝ) := by
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (7 : ℕ)) ^ (1 / 7 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show ((7 : ℕ) : ℝ) * (1 / 7) = 1 by norm_num, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by norm_num; exact hY) (by norm_num)
  have hT : 2 ≤ Y ^ (79 / 500 : ℝ) :=
    hroot.trans (Real.rpow_le_rpow_of_exponent_le hY₁ (by norm_num))
  have hgap : 2 ≤ Y ^ (1 - (79 / 500 : ℝ) * 2) :=
    hroot.trans (Real.rpow_le_rpow_of_exponent_le hY₁ (by norm_num))
  have hprod : 2 * (Y ^ (79 / 500 : ℝ)) ^ (2 : ℕ) ≤ Y := by
    calc
      _ ≤ Y ^ (1 - (79 / 500 : ℝ) * 2) * (Y ^ (79 / 500 : ℝ)) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right hgap (sq_nonneg _)
      _ = Y := by
        rw [← Real.rpow_two, ← Real.rpow_mul hY₀.le, ← Real.rpow_add hY₀]
        rw [show 1 - (79 / 500 : ℝ) * 2 + (79 / 500 : ℝ) * 2 = 1 by ring, Real.rpow_one]
  exact ⟨hT, (show (Y ^ (79 / 500 : ℝ)) ^ (2 : ℕ) ≤ Y / 2 by linarith).trans ht⟩

/-- (I6) Classical local zero count for primitive Dirichlet L-functions:
`N(T+1,χ) − N(T,χ) ≪ log(r(|T|+2))` (Kedlaya, *Notes on analytic number theory*,
Lemma 11.1; Davenport, *Multiplicative Number Theory*, Chapter 16; Montgomery–Vaughan, *Multiplicative Number Theory I*,
Theorem 10.17; compare Thorner–Zaman, Lemma 3.8). The signed unit-height
bands are combined, with multiplicities and closed endpoints.
This is used in the paper's Step 3 remainder, but is not part of its
displayed I3 formula. It is a proposition, not an additional Lean axiom. -/
abbrev I6 : Prop := DirichletUnitHeightCount

end E8

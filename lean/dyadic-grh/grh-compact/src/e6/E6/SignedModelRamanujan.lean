import E6.SignedPrimeModel
import E6.SignedParseval
import E6.GRH

/-! # Finite Ramanujan expansion of the frozen dyadic moment

The index set is the canonical reduced residue set modulo each denominator,
not the arc-cell centers on the closed unit interval. In particular `q = 1`
contributes only `b = 0`.
-/

namespace Erdos10.Explicit.Signed

open Finset Erdos10.Uncond
open scoped Classical

noncomputable section

/-- Canonical residues count the denominator-one center exactly once. -/
lemma cop_one_eq_singleton : Erdos10.GRH.cop 1 = {0} := by
  simp [Erdos10.GRH.cop]

private lemma phase_eq_grh_ee (x : ℝ) : phase x = Erdos10.GRH.ee x := by
  unfold phase Erdos10.GRH.ee
  congr 1
  push_cast
  ring

/-- The complex sum at signed displacement `h` is the real Ramanujan sum at `|h|`. -/
lemma sum_cop_phase_int (q : ℕ) (h : ℤ) :
    (∑ b ∈ Erdos10.GRH.cop q, phase ((h : ℝ) * ((b : ℝ) / q))) =
      (Erdos10.Explicit.ramanujanSum q h.natAbs : ℂ) := by
  have hnat (m : ℕ) : (∑ b ∈ Erdos10.GRH.cop q, phase ((m : ℝ) * ((b : ℝ) / q))) =
      (Erdos10.Explicit.ramanujanSum q m : ℂ) := by
    simpa only [phase_eq_grh_ee] using Erdos10.GRH.ramanujan_complex q m
  have habs : (h.natAbs : ℝ) = |(h : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  by_cases hh : (0 : ℝ) ≤ h
  · have hc : (h : ℝ) = (h.natAbs : ℝ) := by rw [habs, abs_of_nonneg hh]
    rw [hc, hnat]
  · have hc : (h : ℝ) = -(h.natAbs : ℝ) := by rw [habs, abs_of_neg (lt_of_not_ge hh), neg_neg]
    rw [hc]
    simp_rw [neg_mul, phase_eq_ex, ← conj_ex]
    rw [← map_sum]
    simp only [← phase_eq_ex, hnat, Complex.conj_ofReal]

/-- The same identity in the `sumUnits` API, using canonical representatives. -/
lemma sumUnits_phase_int (q : ℕ) (h : ℤ) :
    Erdos10.Variance.sumUnits q (fun x => phase ((h : ℝ) * ((x.val : ℝ) / q))) =
      (Erdos10.Explicit.ramanujanSum q h.natAbs : ℂ) := by
  rw [← sum_cop_phase_int]
  unfold Erdos10.Variance.sumUnits Erdos10.GRH.cop
  apply Finset.sum_congr rfl
  intro b hb
  dsimp only
  rw [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1)]

private lemma sum_cop_phase_re (q : ℕ) (h : ℤ) :
    (∑ b ∈ Erdos10.GRH.cop q, (phase ((h : ℝ) * ((b : ℝ) / q))).re) =
      Erdos10.Explicit.ramanujanSum q h.natAbs := by
  simpa only [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re (sum_cop_phase_int q h)

/-- The discretized full set of rational centers, with squared major-model weights. -/
def discreteMoment (Q L j : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ‖arcCoeff q‖ ^ 2 *
    ∑ b ∈ Erdos10.GRH.cop q, ‖dyadic L ((b : ℝ) / q)‖ ^ (2 * j)

/-- Finite, all-denominator Ramanujan kernel, with no parity restriction on `q`. -/
def modelRamanujanKernel (Q : ℕ) (h : ℤ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ‖arcCoeff q‖ ^ 2 * Erdos10.Explicit.ramanujanSum q h.natAbs

private lemma dyadic_pow_norm_eq (L j : ℕ) (θ : ℝ) :
    ‖dyadic L θ‖ ^ (2 * j) =
      (∑ u : Fin j → Fin L, ∑ v : Fin j → Fin L,
        (phase ((((sa u : ℤ) - sa v : ℤ) : ℝ) * θ)).re) / (L : ℝ) ^ (2 * j) := by
  calc
    _ = ‖dyadic L θ ^ j‖ ^ 2 := by rw [norm_pow, ← pow_mul, mul_comm j 2]
    _ = _ := by
      rw [dyadic_pow, norm_div, div_pow, norm_pow, Complex.norm_natCast, ← pow_mul, mul_comm j 2]
      congr 1
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
        ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
      simp only [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      rw [phase_eq_ex, phase_eq_ex, conj_ex, ← ex_add, phase_eq_ex, Int.cast_sub]
      push_cast
      congr 2
      ring

/-- Exact finite expansion after freezing the dyadic factor at the rational center. -/
theorem discreteMoment_eq_ramanujan (Q L j : ℕ) :
    discreteMoment Q L j =
      (∑ u : Fin j → Fin L, ∑ v : Fin j → Fin L,
        modelRamanujanKernel Q ((sa u : ℤ) - sa v)) / (L : ℝ) ^ (2 * j) := by
  unfold discreteMoment
  simp_rw [dyadic_pow_norm_eq, ← Finset.sum_div, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  have hq (q : ℕ) :
      (∑ b ∈ Erdos10.GRH.cop q, ∑ u : Fin j → Fin L, ∑ v : Fin j → Fin L,
        (phase ((((sa u : ℤ) - sa v : ℤ) : ℝ) * ((b : ℝ) / q))).re) =
      ∑ u : Fin j → Fin L, ∑ v : Fin j → Fin L,
        Erdos10.Explicit.ramanujanSum q ((sa u : ℤ) - sa v).natAbs := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun v _ => sum_cop_phase_re _ _)
  simp only [← mul_div_assoc] at hq
  simp only [hq, Finset.mul_sum]
  unfold modelRamanujanKernel
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]

/-- The exact zero-frequency weight at a single positive denominator. -/
lemma arcCoeff_sq_mul_totient (q : ℕ) (hq : 0 < q) :
    ‖arcCoeff q‖ ^ 2 * (Nat.totient q : ℝ) =
      (ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) := by
  have hφ : (Nat.totient q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  unfold arcCoeff
  rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
  field_simp

private lemma ramanujanSum_zero_eq_totient (q : ℕ) :
    Erdos10.Explicit.ramanujanSum q 0 = Nat.totient q := by
  unfold Erdos10.Explicit.ramanujanSum
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  congr 1
  unfold Nat.totient
  congr 1
  ext a
  simp only [mem_filter]
  exact and_congr_right (fun _ => Nat.coprime_comm)

/-- The diagonal kernel is the finite sum of `μ(q)² / φ(q)`. -/
theorem modelRamanujanKernel_zero_eq (Q : ℕ) : modelRamanujanKernel Q 0 =
    ∑ q ∈ Icc 1 Q, (ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) := by
  unfold modelRamanujanKernel
  apply Finset.sum_congr rfl
  intro q hq
  rw [show (0 : ℤ).natAbs = 0 from rfl, ramanujanSum_zero_eq_totient]
  exact arcCoeff_sq_mul_totient q (mem_Icc.mp hq).1

/-- Ordered tuple-pair count at displacement zero, including collisions of distinct tuples. -/
def shiftCollisionCount (L j : ℕ) : ℕ :=
  ∑ u : Fin j → Fin L, ∑ v : Fin j → Fin L, if sa u = sa v then 1 else 0

/-- Off-diagonal numerator, without dyadic normalization. -/
def discreteOffdiag (Q L j : ℕ) : ℝ :=
  ∑ u : Fin j → Fin L, ∑ v : Fin j → Fin L,
    if sa u = sa v then 0 else modelRamanujanKernel Q ((sa u : ℤ) - sa v)

/-- Exact diagonal/off-diagonal split. The diagonal means equal shift sums, not equal tuples. -/
theorem discreteMoment_eq_diag_add_offdiag (Q L j : ℕ) : discreteMoment Q L j =
    ((shiftCollisionCount L j : ℝ) *
      (∑ q ∈ Icc 1 Q, (ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ)) +
      discreteOffdiag Q L j) / (L : ℝ) ^ (2 * j) := by
  rw [discreteMoment_eq_ramanujan, ← modelRamanujanKernel_zero_eq]
  congr 1
  have hpart (u v : Fin j → Fin L) :
      modelRamanujanKernel Q ((sa u : ℤ) - sa v) =
        (if sa u = sa v then modelRamanujanKernel Q 0 else 0) +
          (if sa u = sa v then 0 else modelRamanujanKernel Q ((sa u : ℤ) - sa v)) := by
    by_cases h : sa u = sa v <;> simp [h]
  calc
    _ = ∑ u : Fin j → Fin L, ∑ v : Fin j → Fin L,
        ((if sa u = sa v then modelRamanujanKernel Q 0 else 0) +
          (if sa u = sa v then 0 else modelRamanujanKernel Q ((sa u : ℤ) - sa v))) :=
      Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hpart u v))
    _ = _ := by
      simp only [Finset.sum_add_distrib, discreteOffdiag, shiftCollisionCount]
      congr 1
      simp only [Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : sa u = sa v <;> simp [h]

/-- At degree one the shift map is injective, so the zero-displacement count is exactly `L`. -/
theorem shiftCollisionCount_one (L : ℕ) : shiftCollisionCount L 1 = L := by
  let e := Equiv.funUnique (Fin 1) (Fin L)
  have hpow (u : Fin 1 → Fin L) : sa u = 2 ^ ((e u : ℕ) + 1) := by
    simp [sa, e, Equiv.funUnique]
  have hinj : Function.Injective (@sa 1 L) := by
    intro u v h
    rw [hpow, hpow] at h
    exact e.injective (Fin.ext (Nat.add_right_cancel (Nat.pow_right_injective (by decide) h)))
  unfold shiftCollisionCount
  simp only [hinj.eq_iff, Finset.sum_ite_eq, mem_univ, ite_true, Finset.sum_const,
    nsmul_eq_mul, mul_one, card_univ]
  exact Fintype.card_congr e |>.trans (Fintype.card_fin L)

/-- Degree one, with the diagonal written as `Σ μ(q)²/φ(q) / L`. -/
theorem discreteMoment_one_eq (Q L : ℕ) : discreteMoment Q L 1 =
    (∑ q ∈ Icc 1 Q, (ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ)) / (L : ℝ) +
      discreteOffdiag Q L 1 / (L : ℝ) ^ 2 := by
  rw [discreteMoment_eq_diag_add_offdiag, shiftCollisionCount_one, mul_one, add_div]
  by_cases hL : (L : ℝ) = 0
  · simp [hL]
  · congr 1
    field_simp

end
end Erdos10.Explicit.Signed

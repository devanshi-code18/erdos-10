import E6.SignedPrimeModel
import E6.SignedParseval

/-! # Exact full-period moments of the prime-window model

The two ordered dyadic tuples contribute a translate of the model interval each.
Full-period Fourier orthogonality counts their overlap, retaining the phase at the arc center.
-/

namespace Erdos10.Explicit.Signed

open Finset MeasureTheory Erdos10.Uncond
open scoped Classical

noncomputable section

/-- Number of points in the overlap of two translates of a consecutive interval
with displacement `h`. The subtraction is truncated in `ℕ`. -/
def modelOverlap (I : Finset ℕ) (h : ℤ) : ℕ := I.card - h.natAbs

lemma modelOverlap_eq_max (I : Finset ℕ) (h : ℤ) :
    (modelOverlap I h : ℝ) = max 0 ((I.card : ℝ) - |(h : ℝ)|) := by
  have habs : (h.natAbs : ℝ) = |(h : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← habs, modelOverlap]
  by_cases hd : h.natAbs ≤ I.card
  · rw [Nat.cast_sub hd, max_eq_right (sub_nonneg.mpr (by exact_mod_cast hd))]
  · have hle : I.card ≤ h.natAbs := by omega
    rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero,
      max_eq_left (sub_nonpos.mpr (by exact_mod_cast hle))]

private lemma card_translate_pairs_Icc (lo hi s t : ℕ) :
    (((Icc lo hi) ×ˢ (Icc lo hi)).filter (fun p : ℕ × ℕ => p.1 + s = p.2 + t)).card =
      modelOverlap (Icc lo hi) ((s : ℤ) - t) := by
  calc
    _ = (Icc (max (lo + s) (lo + t)) (min (hi + s) (hi + t))).card := by
      refine Finset.card_bij (fun p _ => p.1 + s) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_product, mem_Icc] at hp
        simp only [mem_Icc, max_le_iff, le_min_iff]
        omega
      · intro p hp p' hp' heq
        simp only [mem_filter] at hp hp'
        apply Prod.ext <;> omega
      · intro b hb
        simp only [mem_Icc, max_le_iff, le_min_iff] at hb
        refine ⟨(b - s, b - t), ?_, by dsimp; omega⟩
        simp only [mem_filter, mem_product, mem_Icc]
        omega
    _ = _ := by
      unfold modelOverlap
      rw [Nat.card_Icc, Nat.card_Icc]
      rcases le_total s t with h | h
      · rw [min_eq_left (by omega), max_eq_right (by omega)]
        have hd : (↑((s : ℤ) - t).natAbs : ℤ) = (t : ℤ) - s := by
          rw [← Int.natAbs_neg, neg_sub, Int.natAbs_of_nonneg (by omega)]
        omega
      · rw [min_eq_right (by omega), max_eq_left (by omega)]
        have hd : (↑((s : ℤ) - t).natAbs : ℤ) = (s : ℤ) - t :=
          Int.natAbs_of_nonneg (by omega)
        omega

private lemma modelRange_consecutive (w : Layout) (X : ℝ) :
    ∃ lo hi : ℕ, modelRange w X = Icc lo hi := by
  cases w
  · refine ⟨⌊X - 10 * ((2 ^ bitLength X : ℕ) : ℝ)⌋₊ + 1, ⌊2 * X⌋₊, ?_⟩
    ext n
    simp only [modelRange, mem_Ioc, mem_Icc, Nat.succ_le_iff]
  · exact ⟨1, ⌊X⌋₊, rfl⟩

private lemma sum_translate_pairs (w : Layout) (X : ℝ) (s t : ℕ) (c : ℂ) :
    (∑ n ∈ modelRange w X, ∑ m ∈ modelRange w X, if n + s = m + t then c else 0) =
      (modelOverlap (modelRange w X) ((s : ℤ) - t) : ℂ) * c := by
  obtain ⟨lo, hi, hI⟩ := modelRange_consecutive w X
  rw [hI, ← Finset.sum_product (f := fun p : ℕ × ℕ => if p.1 + s = p.2 + t then c else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_translate_pairs_Icc]

/-- The finite convolution-pair numerator, without dyadic normalization. -/
def modelPairSum (I : Finset ℕ) (L j k : ℕ) (θ : ℝ) : ℂ :=
  ∑ u : Fin j → Fin L, ∑ v : Fin k → Fin L,
    (modelOverlap I ((sa u : ℤ) - sa v) : ℂ) * phase (((sa u : ℝ) - sa v) * θ)

private theorem integral_sum_mul_conj {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (c : ι → ℂ) (d : κ → ℂ) (f : ι → ℤ) (g : κ → ℤ) :
    (∫ β in (0 : ℝ)..1,
      (∑ i ∈ A, c i * ex ((f i : ℝ) * β)) *
        (starRingEnd ℂ) (∑ v ∈ B, d v * ex ((g v : ℝ) * β))) =
      ∑ i ∈ A, ∑ v ∈ B, if f i = g v then c i * (starRingEnd ℂ) (d v) else 0 := by
  have hterm (i : ι) (v : κ) (β : ℝ) :
      (c i * ex ((f i : ℝ) * β)) * (starRingEnd ℂ) (d v * ex ((g v : ℝ) * β)) =
        (c i * (starRingEnd ℂ) (d v)) * ex (((f i - g v : ℤ) : ℝ) * β) := by
    rw [map_mul, conj_ex, mul_mul_mul_comm, ← ex_add]
    push_cast
    congr 2
    ring
  simp_rw [map_sum, Finset.sum_mul_sum, hterm]
  let K (i : ι) (v : κ) (β : ℝ) :=
    c i * (starRingEnd ℂ) (d v) * ex (((f i - g v : ℤ) : ℝ) * β)
  have hK (i : ι) (v : κ) : Continuous (K i v) :=
    continuous_const.mul (continuous_ex _)
  change (∫ β in (0 : ℝ)..1, ∑ i ∈ A, ∑ v ∈ B, K i v β) = _
  rw [intervalIntegral.integral_finsetSum (f := fun i β => ∑ v ∈ B, K i v β)
    (fun i _ => (continuous_finsetSum B (fun v _ => hK i v)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (f := K i) (fun v _ => (hK i v).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro v _
  unfold K
  rw [intervalIntegral.integral_const_mul, integral_ex_int]
  by_cases h : f i = g v <;> simp [sub_eq_zero, h]

private lemma model_expand (w : Layout) (X : ℝ) (L j : ℕ) (θ β : ℝ) :
    V w X β * dyadic L (θ + β) ^ j =
      (∑ p ∈ (univ : Finset (Fin j → Fin L)) ×ˢ modelRange w X,
        ex ((sa p.1 : ℝ) * θ) * ex ((((p.2 + sa p.1 : ℕ) : ℤ) : ℝ) * β)) /
        (L : ℂ) ^ j := by
  rw [dyadic_pow, ← mul_div_assoc]
  congr 1
  rw [V, mul_comm, Finset.sum_mul, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [phase_eq_ex, ← ex_add]
  congr 1
  push_cast
  ring

/-- Mixed degrees of the translated dyadic model on a full period. The center `θ`
can be any real number; in the explicit major-arc model it is `a/q`. -/
theorem integral_model_mixed_eq (w : Layout) (X : ℝ) (L j k : ℕ) (θ : ℝ) :
    (∫ β in (0 : ℝ)..1,
      (V w X β * dyadic L (θ + β) ^ j) *
        (starRingEnd ℂ) (V w X β * dyadic L (θ + β) ^ k)) =
      modelPairSum (modelRange w X) L j k θ / (L : ℂ) ^ (j + k) := by
  simp only [model_expand, map_div₀, map_pow, map_natCast, div_mul_div_comm, ← pow_add]
  rw [intervalIntegral.integral_div, integral_sum_mul_conj]
  congr 1
  unfold modelPairSum
  simp only [Finset.sum_product, Int.natCast_inj]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm (s := modelRange w X) (t := (univ : Finset (Fin k → Fin L)))]
  apply Finset.sum_congr rfl
  intro v _
  rw [sum_translate_pairs, conj_ex, ← ex_add, phase_eq_ex]
  congr 2
  ring

/-- Exact full-period degree-`j` moment for either model layout. `L = bitLength X`.
The two index families are ordered tuples of exponents in `1,…,L`; pairs with the
same sum still retain their full multiplicity. -/
theorem integral_model_pow_eq (w : Layout) (X : ℝ) (j : ℕ) (θ : ℝ) :
    (∫ β in (0 : ℝ)..1, ‖V w X β‖ ^ 2 * ‖z X (θ + β)‖ ^ (2 * j)) =
      (∑ u : Fin j → Fin (bitLength X), ∑ v : Fin j → Fin (bitLength X),
        max 0 (((modelRange w X).card : ℝ) - |(sa u : ℝ) - sa v|) *
          (phase (((sa u : ℝ) - sa v) * θ)).re) / (bitLength X : ℝ) ^ (2 * j) := by
  let F : ℝ → ℂ := fun β => V w X β * z X (θ + β) ^ j
  have hF : Continuous F := by
    unfold F V z dyadic phase
    fun_prop
  have hβ (β : ℝ) : ‖V w X β‖ ^ 2 * ‖z X (θ + β)‖ ^ (2 * j) =
      (F β * (starRingEnd ℂ) (F β)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp [F, norm_pow, mul_pow, ← pow_mul, mul_comm j 2]
  simp_rw [hβ]
  have hp : (∫ β in (0 : ℝ)..1, (F β * (starRingEnd ℂ) (F β)).re) =
      (∫ β in (0 : ℝ)..1, F β * (starRingEnd ℂ) (F β)).re :=
    Complex.reCLM.intervalIntegral_comp_comm
      ((hF.mul (Complex.continuous_conj.comp hF)).intervalIntegrable _ _)
  rw [hp]
  change (∫ β in (0 : ℝ)..1,
    (V w X β * dyadic (bitLength X) (θ + β) ^ j) *
      (starRingEnd ℂ) (V w X β * dyadic (bitLength X) (θ + β) ^ j)).re = _
  rw [integral_model_mixed_eq, ← two_mul,
    ← Complex.ofReal_natCast (bitLength X), ← Complex.ofReal_pow, Complex.div_ofReal_re]
  congr 1
  unfold modelPairSum
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [← Complex.ofReal_natCast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, modelOverlap_eq_max, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

/-- Rational-center form with the same sign convention as `PrimeAdditiveEstimate`. -/
theorem integral_model_pow_eq_rat (w : Layout) (X : ℝ) (j : ℕ) (a : ℤ) (q : ℕ) :
    (∫ β in (0 : ℝ)..1, ‖V w X β‖ ^ 2 * ‖z X ((a : ℝ) / q + β)‖ ^ (2 * j)) =
      (∑ u : Fin j → Fin (bitLength X), ∑ v : Fin j → Fin (bitLength X),
        max 0 (((modelRange w X).card : ℝ) - |(sa u : ℝ) - sa v|) *
          (phase (((sa u : ℝ) - sa v) * ((a : ℝ) / q))).re) / (bitLength X : ℝ) ^ (2 * j) :=
  integral_model_pow_eq w X j ((a : ℝ) / q)

/-- For degree one the two indices can be written directly as exponents, without tuples. -/
theorem integral_model_one_eq (w : Layout) (X θ : ℝ) :
    (∫ β in (0 : ℝ)..1, ‖V w X β‖ ^ 2 * ‖z X (θ + β)‖ ^ 2) =
      (∑ u : Fin (bitLength X), ∑ v : Fin (bitLength X),
        let h := ((2 ^ ((u : ℕ) + 1) : ℕ) : ℝ) - ((2 ^ ((v : ℕ) + 1) : ℕ) : ℝ)
        max 0 (((modelRange w X).card : ℝ) - |h|) * (phase (h * θ)).re) / (bitLength X : ℝ) ^ 2 := by
  have h := integral_model_pow_eq w X 1 θ
  rw [mul_one] at h
  rw [h]
  let e := Equiv.funUnique (Fin 1) (Fin (bitLength X))
  have hs (u : Fin 1 → Fin (bitLength X)) : sa u = 2 ^ ((e u : ℕ) + 1) := by
    simp [sa, e, Equiv.funUnique]
  simp_rw [hs]
  congr 1
  let c (u v : Fin (bitLength X)) :=
    let h := ((2 ^ ((u : ℕ) + 1) : ℕ) : ℝ) - ((2 ^ ((v : ℕ) + 1) : ℕ) : ℝ)
    max 0 (((modelRange w X).card : ℝ) - |h|) * (phase (h * θ)).re
  change (∑ u : Fin 1 → Fin (bitLength X), ∑ v : Fin 1 → Fin (bitLength X), c (e u) (e v)) = _
  rw [← e.sum_comp (fun u => ∑ v, c u v)]
  exact Finset.sum_congr rfl (fun u _ => e.sum_comp (c (e u)))

/-- Exact full-period moment of the signed major model, including the mixed `10,9` term.
No arc restriction or approximation is involved. -/
theorem integral_model_signed_eq (w : Layout) (X θ : ℝ) :
    let L := bitLength X
    let K := fun j k : ℕ => (modelPairSum (modelRange w X) L j k θ / (L : ℂ) ^ (j + k)).re
    (∫ β in (0 : ℝ)..1, ‖V w X β‖ ^ 2 * ‖signedPoly (z X (θ + β))‖ ^ 2) =
      (K 10 10 + correction ^ 2 * K 9 9 - 2 * correction * K 10 9) / (1 - correction) ^ 2 := by
  dsimp only
  let F (j : ℕ) (β : ℝ) := V w X β * z X (θ + β) ^ j
  let R (j k : ℕ) (β : ℝ) := (F j β * (starRingEnd ℂ) (F k β)).re
  have hF (j : ℕ) : Continuous (F j) := by
    unfold F V z dyadic phase
    fun_prop
  have hFk (j k : ℕ) : Continuous (fun β => F j β * (starRingEnd ℂ) (F k β)) :=
    (hF j).mul (Complex.continuous_conj.comp (hF k))
  have hR (j k : ℕ) : Continuous (R j k) := Complex.continuous_re.comp (hFk j k)
  have hint (j k : ℕ) : (∫ β in (0 : ℝ)..1, R j k β) =
      (modelPairSum (modelRange w X) (bitLength X) j k θ / (bitLength X : ℂ) ^ (j + k)).re := by
    calc
      _ = (∫ β in (0 : ℝ)..1, F j β * (starRingEnd ℂ) (F k β)).re :=
        Complex.reCLM.intervalIntegral_comp_comm ((hFk j k).intervalIntegrable _ _)
      _ = _ := congrArg Complex.re (integral_model_mixed_eq w X (bitLength X) j k θ)
  have hsplit (β : ℝ) : ‖V w X β‖ ^ 2 * ‖signedPoly (z X (θ + β))‖ ^ 2 =
      (R 10 10 β + correction ^ 2 * R 9 9 β - 2 * correction * R 10 9 β) / (1 - correction) ^ 2 := by
    have hpoly (z' : ℂ) : signedPoly z' =
        (z' ^ 10 - (correction : ℂ) * z' ^ 9) / ((1 - correction : ℝ) : ℂ) := by
      push_cast
      unfold signedPoly
      ring
    have hcross : (F 10 β * (starRingEnd ℂ) ((correction : ℂ) * F 9 β)).re =
        correction * R 10 9 β := by
      rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hdiag (j : ℕ) : R j j β = Complex.normSq (F j β) := by
      unfold R
      rw [Complex.mul_conj, Complex.ofReal_re]
    rw [← mul_pow, ← norm_mul, ← Complex.normSq_eq_norm_sq, hpoly, ← mul_div_assoc, mul_sub,
      mul_left_comm (V w X β) (correction : ℂ)]
    change Complex.normSq ((F 10 β - (correction : ℂ) * F 9 β) / ((1 - correction : ℝ) : ℂ)) = _
    rw [Complex.normSq_div, Complex.normSq_sub, Complex.normSq_mul (correction : ℂ) (F 9 β),
      Complex.normSq_ofReal correction, Complex.normSq_ofReal (1 - correction),
      hcross, ← hdiag 10, ← hdiag 9]
    simp only [pow_two, mul_assoc]
  simp_rw [hsplit]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (f := fun β => R 10 10 β + correction ^ 2 * R 9 9 β)
      (g := fun β => 2 * correction * R 10 9 β)
      (((hR 10 10).add (continuous_const.mul (hR 9 9))).intervalIntegrable _ _)
      ((continuous_const.mul (hR 10 9)).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := R 10 10) (g := fun β => correction ^ 2 * R 9 9 β)
      ((hR 10 10).intervalIntegrable _ _) ((continuous_const.mul (hR 9 9)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint, hint, hint]

end
end Erdos10.Explicit.Signed

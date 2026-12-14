import E3.HeadSandwichFormula
import E3.HeadSandwichAlgebra

/-! # The finite head sandwich, with explicit coefficient and period budgets -/

namespace E3.HeadSandwich

open Finset

/-- A finite periodic bracket for an actual congruence-sieve head. -/
structure HeadBracket (K M : ℕ) (P : Finset ℕ) (t : ℕ → ℕ) (D : ℕ) (B ε : ℝ) where
  lower : CellPolynomial K
  upper : CellPolynomial K
  sandwich : ∀ x, lower.eval x ≤ avoidI P t x ∧ avoidI P t x ≤ upper.eval x
  lower_mass : lower.mass ≤ B
  upper_mass : upper.mass ≤ B
  lower_mod : ∀ i j, lower.modulus i j ≤ D ∧ lower.modulus i j ∣ M
  upper_mod : ∀ i j, upper.modulus i j ≤ D ∧ upper.modulus i j ∣ M
  complete_gap : MS.cplxMean K M (fun x => upper.eval x - lower.eval x) ≤ ε

/-- Lift a Walsh polynomial to bounded functions of coordinatewise residues. -/
noncomputable def liftPoly {K M k : ℕ} (hM : 0 < M) (d : ℝ)
    (c : LowSets (BitPositions (headWords K M)) k → ℝ) : CellPolynomial K := by
  classical
  let Q := LowSets (BitPositions (headWords K M)) k
  let e : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
  exact
    { n := Fintype.card Q
      coeff := fun i => mergedCoeff d c (e i)
      value := fun i => headChar (e i).val
      modulus := fun i => charMod (e i).val
      modulus_pos := fun i j => charMod_pos hM (e i).val j
      bounded := fun i => headChar_bound (e i).val
      periodic := fun i => headChar_periodic (e i).val }

lemma liftPoly_eval {K M k : ℕ} (hM : 0 < M) (d : ℝ)
    (c : LowSets (BitPositions (headWords K M)) k → ℝ) (x : Fin K → ℕ) :
    (liftPoly hM d c).eval x = liftValue (headDecode K M) (headPoints x) (lowPoly d c) := by
  classical
  unfold CellPolynomial.eval liftPoly
  rw [show lowPoly d c = (fun y => ∑ s, mergedCoeff d c s * walsh s.val y) from
    funext (lowPoly_eq_merged d c), liftValue_sum]
  exact Fintype.sum_equiv (Fintype.equivFin (LowSets (BitPositions (headWords K M)) k)).symm _ _
    (fun _ => rfl)

lemma liftPoly_mass {K M k : ℕ} (hM : 0 < M) (d : ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (c : LowSets (BitPositions (headWords K M)) k → ℝ)
    (hc : ∀ s, |mergedCoeff d c s| ≤ 1 + ε) :
    (liftPoly hM d c).mass ≤ (1 + ε) * ((Fintype.card (BitPositions (headWords K M)) : ℝ) + 1) ^ k := by
  classical
  unfold CellPolynomial.mass liftPoly
  refine (Finset.sum_le_sum (g := fun _ => 1 + ε) (fun i _ => hc _)).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  have h := E3.card_finset_le_pow (ι := BitPositions (headWords K M)) k
  have h' : (Fintype.card (LowSets (BitPositions (headWords K M)) k) : ℝ) ≤
      ((Fintype.card (BitPositions (headWords K M)) : ℝ) + 1) ^ k := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ 1 + ε by linarith)]

lemma liftPoly_mod {K M k Z : ℕ} (hM : 0 < M) (d : ℝ)
    (c : LowSets (BitPositions (headWords K M)) k → ℝ) (hZ : 1 ≤ Z)
    (hD : ∀ i : HeadBlock K M, blockD i ≤ Z) :
    ∀ i j, (liftPoly hM d c).modulus i j ≤ Z ^ k ∧ (liftPoly hM d c).modulus i j ∣ M := by
  classical
  intro i j
  let e := (Fintype.equivFin (LowSets (BitPositions (headWords K M)) k)).symm
  change charMod (e i).val j ≤ Z ^ k ∧ charMod (e i).val j ∣ M
  exact ⟨(charMod_le hZ hD (e i).val j).trans (pow_le_pow_right₀ hZ (e i).property), charMod_dvd _ _⟩

/-- The DNF sandwich produced by finite duality lifts to the exact head, with a factor two in
measure loss and explicitly bounded coefficient mass, without any distributional approximation. -/
theorem finiteHeadBracket {K M k Z : ℕ} (hM : 0 < M) (P : Finset ℕ) (t : ℕ → ℕ)
    (hord : ∀ p ∈ P, ord2 p ∣ M) (hZ : 1 ≤ Z) (hD : ∀ i : HeadBlock K M, blockD i ≤ Z)
    (A : DNF (BitPositions (headWords K M)))
    (hA : ∀ x, 1 - dnfValue A x = avoidI P t (decodeTuple K M hM x))
    (ε₀ ε : ℝ) (hε : ε₀ < ε) (hε0 : 0 ≤ ε)
    (hfool : ∀ μ : Bits (BitPositions (headWords K M)) → ℝ,
      μ ∈ stdSimplex ℝ (Bits (BitPositions (headWords K M))) → KWiseFair k μ →
      |expectation μ (dnfValue A) - expectation fair (dnfValue A)| ≤ ε₀) :
    Nonempty (HeadBracket K M P t (Z ^ k)
      ((1 + ε) * ((Fintype.card (BitPositions (headWords K M)) : ℝ) + 1) ^ k) (4 * ε)) := by
  classical
  obtain ⟨dm, dp, cm, cp, hpoint, hm, hp⟩ := sandwich_of_fools A k ε₀ ε hε hfool
  let L := liftPoly hM dm cm
  let U := liftPoly hM dp cp
  let F := fun x => 1 - dnfValue A x
  have hFn : ∀ x, 0 ≤ F x ∧ F x ≤ 1 := by intro x; unfold F dnfValue; split_ifs <;> norm_num
  have hLM := liftPoly_mass hM dm ε hε0 cm (abs_coeff_of_lower F hFn (fun x => (hpoint x).1) hm)
  have hUM := liftPoly_mass hM dp ε hε0 cp (abs_coeff_of_upper F hFn (fun x => (hpoint x).2) hp)
  refine ⟨⟨L, U, ?_, hLM, hUM, liftPoly_mod hM dm cm hZ hD, liftPoly_mod hM dp cp hZ hD, ?_⟩⟩
  · intro a
    have hconst : liftValue (headDecode K M) (headPoints a) F = avoidI P t a := by
      apply liftValue_const_on_fiber _ _ _ _ (fun i => headDecode_fiber_nonempty i _)
      intro x hx
      rw [show F x = avoidI P t (decodeTuple K M hM x) from hA x]
      have hpEq : headPoints (M := M) (decodeTuple K M hM x) = headPoints a := by
        rw [headPoints_decodeTuple]
        exact funext hx
      have hEq : ∀ j, decodeTuple K M hM x j % M = a j % M := by
        apply (tuples_mod_iff_prefixes hM hM (dvd_refl M) _ _).2
        intro i _
        rw [hpEq]
      unfold avoidI
      exact prod_congr rfl (fun p hp => by rw [periodic_hitI (hord p hp) t _ _ (funext hEq)])
    have hL := liftValue_mono (headDecode K M) (headPoints a) (fun x => (hpoint x).1)
    have hU := liftValue_mono (headDecode K M) (headPoints a) (fun x => (hpoint x).2)
    rw [hconst] at hL hU
    simpa only [L, U, liftPoly_eval] using And.intro hL hU
  · simp only [U, L, liftPoly_eval, ← liftValue_sub]
    rw [cplxMean_headPoints hM (fun u => liftValue (headDecode K M) u (fun x => lowPoly dp cp x - lowPoly dm cm x))]
    have h := headDecode_averaged_lift (K := K) (M := M) (fun x => lowPoly dp cp x - lowPoly dm cm x)
      (fun x => sub_nonneg.mpr ((hpoint x).1.trans (hpoint x).2))
    have he := expectation_sub fair (lowPoly dp cp) (lowPoly dm cm)
    rw [expectation_sub] at hm hp
    linarith

end E3.HeadSandwich

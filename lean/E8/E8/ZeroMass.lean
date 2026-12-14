import E8.Inputs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Log-free weighted zero sum

The unit-interval decomposition used in Step 3 of `sections/growing.tex`.
Only I4 is used as a literature hypothesis.
-/

namespace E8

open scoped BigOperators

/-- The part of a finite family with `x a ≤ u`. -/
noncomputable def sublevel {α : Type*} (S : Finset α) (x : α → ℝ) (u : ℝ) : Finset α := by
  classical
  exact S.filter (fun a => x a ≤ u)

@[simp] theorem mem_sublevel {α : Type*} {S : Finset α} {x : α → ℝ} {u : ℝ} {a : α} :
    a ∈ sublevel S x u ↔ a ∈ S ∧ x a ≤ u := by
  classical
  simp [sublevel]

/-- Nonnegative locations with cumulative count at most `C exp(η u)` have
bounded `exp(-x)` mass when `η < 1`. The proof bins by natural floor and sums
the resulting geometric majorant. No bound on the size of `S` is needed. -/
theorem sum_exp_neg_le_of_cumulative {α : Type*} (S : Finset α) (x : α → ℝ)
    {C η : ℝ} (hC : 0 ≤ C) (hη : η < 1)
    (hx : ∀ a ∈ S, 0 ≤ x a)
    (hcount : ∀ u : ℝ, 0 ≤ u → ((sublevel S x u).card : ℝ) ≤ C * Real.exp (η * u)) :
    (∑ a ∈ S, Real.exp (-x a)) ≤ C * Real.exp η * (1 - Real.exp (η - 1))⁻¹ := by
  classical
  let bin (a : α) : ℕ := ⌊x a⌋₊
  have hbin (k : ℕ) :
      (∑ a ∈ S with bin a = k, Real.exp (-x a)) ≤
        (C * Real.exp η) * Real.exp (η - 1) ^ k := by
    have hsub : S.filter (fun a => bin a = k) ⊆ sublevel S x ((k : ℝ) + 1) := by
      intro a ha
      obtain ⟨haS, hk⟩ := Finset.mem_filter.mp ha
      refine mem_sublevel.mpr ⟨haS, ?_⟩
      exact le_of_lt (by simpa only [← hk] using Nat.lt_floor_add_one (x a))
    calc
      _ ≤ ∑ _a ∈ S with bin _a = k, Real.exp (-(k : ℝ)) := by
        refine Finset.sum_le_sum fun a ha => Real.exp_le_exp.mpr (neg_le_neg ?_)
        obtain ⟨haS, hk⟩ := Finset.mem_filter.mp ha
        simpa only [← hk] using Nat.floor_le (hx a haS)
      _ = (((S.filter (fun a => bin a = k)).card : ℝ) * Real.exp (-(k : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C * Real.exp (η * ((k : ℝ) + 1)) * Real.exp (-(k : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hcount _ (by positivity))
      _ = (C * Real.exp η) * Real.exp (η - 1) ^ k := by
        rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hr0 : 0 ≤ Real.exp (η - 1) := (Real.exp_pos _).le
  have hr1 : Real.exp (η - 1) < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hη)
  calc
    _ = ∑ k ∈ S.image bin, ∑ a ∈ S with bin a = k, Real.exp (-x a) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun a ha => Finset.mem_image.mpr ⟨a, ha, rfl⟩) (fun a => Real.exp (-x a))
    _ ≤ ∑ k ∈ S.image bin, (C * Real.exp η) * Real.exp (η - 1) ^ k :=
      Finset.sum_le_sum fun k _ => hbin k
    _ = (C * Real.exp η) * (∑ k ∈ S.image bin, Real.exp (η - 1) ^ k) := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (Real.exp_pos _).le)
      rw [← tsum_geometric_of_lt_one hr0 hr1]
      exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun _ _ => by positivity)

/-- Real part of the location in a zero occurrence. -/
def occurrenceRealPart (z : DirichletZeroOccurrence) : ℝ := z.2.2.1.re

/-- Exactly the Step 3 retained zero occurrences. The final coordinate implements
multiplicity without restricting the sign of the imaginary part or excluding real zeros. -/
def retainedZeroOccurrences (P T : ℝ) : Set DirichletZeroOccurrence :=
  {z | ((z.1 : ℕ) : ℝ) ≤ P ∧ z.2.1.IsPrimitive ∧ IsDirichletZero z.2.1 z.2.2.1 ∧
    (4 / 5 : ℝ) < occurrenceRealPart z ∧ |z.2.2.1.im| ≤ T ∧
    z.2.2.2 < dirichletZeroMultiplicity z.2.1 z.2.2.1}

/-- The Step 3 cumulative bound with exponent `122/125`. For a nonempty sublevel
set choose the smallest real part of a member as the density threshold, so that
the threshold is always strictly greater than `4/5`. -/
theorem retainedZero_cumulative (hI4 : I4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Y P T Q : ℝ}, 1 < Y → P ≤ Q → T ≤ Q → 3 ≤ Q → Q ≤ Y ^ (4 / 25 : ℝ) →
        ∀ (S : Finset DirichletZeroOccurrence), (↑S : Set DirichletZeroOccurrence) ⊆
          retainedZeroOccurrences P T →
        ∀ u : ℝ, 0 ≤ u →
          ((sublevel S (fun z => (1 - occurrenceRealPart z) * Real.log Y) u).card : ℝ) ≤
            C * Real.exp ((122 / 125 : ℝ) * u) := by
  obtain ⟨C, hC, hden⟩ := hI4 (1 / 10) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro Y P T Q hY hPQ hTQ hQ hQY S hS u hu
  let A := sublevel S (fun z => (1 - occurrenceRealPart z) * Real.log Y) u
  change (A.card : ℝ) ≤ _
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha, hmin⟩ := A.exists_min_image occurrenceRealPart hA
    let σ := occurrenceRealPart a
    have haS := mem_sublevel.mp ha
    obtain ⟨_, _, haZ, haσ, _, _⟩ := hS haS.1
    have hσ : (4 / 5 : ℝ) < σ := haσ
    have hσ1 : σ < 1 := haZ.2.1
    have huσ : (1 - σ) * Real.log Y ≤ u := haS.2
    have hsub : (↑A : Set DirichletZeroOccurrence) ⊆ densityZeroOccurrences σ Q := by
      intro z hz
      obtain ⟨hzP, hzχ, hzZ, _, hzT, hzM⟩ := hS (mem_sublevel.mp hz).1
      exact ⟨hzP.trans hPQ, hzχ, hzZ, hmin z hz, hzT.trans hTQ, hzM⟩
    have hcardEN := (Set.encard_mono hsub).trans (hden σ Q hσ hQ)
    rw [Set.encard_coe_eq_coe_finsetCard] at hcardEN
    have hcard := ENat.natCast_le_natCast.mp hcardEN
    have hpow : Q ^ ((6 + 1 / 10) * (1 - σ)) ≤ Real.exp ((122 / 125 : ℝ) * u) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < Q)]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log Q ≤ (4 / 25 : ℝ) * Real.log Y := by
        simpa only [Real.log_rpow (by linarith : 0 < Y)] using
          Real.log_le_log (by linarith : 0 < Q) hQY
      calc
        _ ≤ ((4 / 25 : ℝ) * Real.log Y) * ((6 + 1 / 10) * (1 - σ)) :=
          mul_le_mul_of_nonneg_right hlog (mul_nonneg (by norm_num) (sub_nonneg.mpr hσ1.le))
        _ = (122 / 125 : ℝ) * ((1 - σ) * Real.log Y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left huσ (by norm_num)
    exact ((Nat.le_floor_iff (mul_nonneg hC.le (by positivity))).mp hcard).trans
      (mul_le_mul_of_nonneg_left hpow hC.le)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- Step 3's weighted bound, for every finite family of retained zero occurrences.
The conditions are the size inequalities used in the paper; no analytic input
besides I4 is required. -/
theorem retainedZero_weighted (hI4 : I4) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {Y P T Q : ℝ}, 1 < Y → P ≤ Q → T ≤ Q → 3 ≤ Q → Q ≤ Y ^ (4 / 25 : ℝ) →
        ∀ (S : Finset DirichletZeroOccurrence), (↑S : Set DirichletZeroOccurrence) ⊆
          retainedZeroOccurrences P T →
          (∑ z ∈ S, Y ^ (occurrenceRealPart z - 1)) ≤ C₁ := by
  obtain ⟨C, hC, hcount⟩ := retainedZero_cumulative hI4
  have hratio : Real.exp ((122 / 125 : ℝ) - 1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨C * Real.exp (122 / 125 : ℝ) * (1 - Real.exp ((122 / 125 : ℝ) - 1))⁻¹,
    mul_pos (mul_pos hC (Real.exp_pos _)) (inv_pos.mpr (sub_pos.mpr hratio)), ?_⟩
  intro Y P T Q hY hPQ hTQ hQ hQY S hS
  let x (z : DirichletZeroOccurrence) := (1 - occurrenceRealPart z) * Real.log Y
  have hx (z : DirichletZeroOccurrence) (hz : z ∈ S) : 0 ≤ x z :=
    mul_nonneg (sub_nonneg.mpr (hS hz).2.2.1.2.1.le) (Real.log_pos hY).le
  have heq (z : DirichletZeroOccurrence) :
      Y ^ (occurrenceRealPart z - 1) = Real.exp (-x z) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < Y)]
    congr 1
    dsimp [x]
    ring
  simp only [heq]
  exact sum_exp_neg_le_of_cumulative S x hC.le (by norm_num) hx
    (hcount hY hPQ hTQ hQ hQY S hS)

/-- The entire retained family, not just each finite subfamily, is finite. Choose
`u = (1/5) log Y`, which contains every retained occurrence. The cumulative bound
then rules out arbitrarily large finite subsets, still without invoking I4 at
`σ = 4/5`. -/
theorem retainedZeroOccurrences_finite (hI4 : I4) {Y P T Q : ℝ}
    (hY : 1 < Y) (hPQ : P ≤ Q) (hTQ : T ≤ Q) (hQ : 3 ≤ Q)
    (hQY : Q ≤ Y ^ (4 / 25 : ℝ)) : (retainedZeroOccurrences P T).Finite := by
  classical
  obtain ⟨C, _, hcount⟩ := retainedZero_cumulative hI4
  let x (z : DirichletZeroOccurrence) := (1 - occurrenceRealPart z) * Real.log Y
  let u : ℝ := (1 / 5) * Real.log Y
  let B := C * Real.exp ((122 / 125 : ℝ) * u)
  have hlog : 0 ≤ Real.log Y := (Real.log_pos hY).le
  have hu : 0 ≤ u := by dsimp [u]; positivity
  by_contra hinf
  obtain ⟨S, hS, hSCard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊B⌋₊ + 1)
  have hlevels : sublevel S x u = S := by
    ext z
    rw [mem_sublevel]
    refine ⟨And.left, fun hz => ⟨hz, ?_⟩⟩
    apply mul_le_mul_of_nonneg_right _ hlog
    have hzσ := (hS hz).2.2.2.1
    linarith
  have hbound : ((sublevel S x u).card : ℝ) ≤ B := hcount hY hPQ hTQ hQ hQY S hS u hu
  rw [hlevels, hSCard, Nat.cast_add, Nat.cast_one] at hbound
  exact (Nat.lt_floor_add_one B).not_ge hbound

/-- Equation `growing-logfree`: the ordinary finite sum over all retained zero
occurrences, with one constant independent of the paper's parameters. -/
theorem step3_logFree_zeroMass (hI4 : I4) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {Y P T Q : ℝ}, 1 < Y → P ≤ Q → T ≤ Q → 3 ≤ Q → Q ≤ Y ^ (4 / 25 : ℝ) →
        ∃ hfin : (retainedZeroOccurrences P T).Finite,
          (∑ z ∈ hfin.toFinset, Y ^ (occurrenceRealPart z - 1)) ≤ C₁ := by
  obtain ⟨C₁, hpos, hbound⟩ := retainedZero_weighted hI4
  refine ⟨C₁, hpos, ?_⟩
  intro Y P T Q hY hPQ hTQ hQ hQY
  have hfin := retainedZeroOccurrences_finite hI4 hY hPQ hTQ hQ hQY
  exact ⟨hfin, hbound hY hPQ hTQ hQ hQY hfin.toFinset (fun _ hz => hfin.mem_toFinset.mp hz)⟩

/-- Instance at the paper's `P = Y^(3/50)`, `T = Y^(79/500)` and `Q = ⌈2T⌉`.
The crude concrete threshold `3^500` is sufficient for all required inequalities. -/
theorem step3_logFree_zeroMass_paperParameters (hI4 : I4) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ Y : ℝ, (3 : ℝ) ^ (500 : ℕ) ≤ Y →
        ∃ hfin : (retainedZeroOccurrences (Y ^ (3 / 50 : ℝ)) (Y ^ (79 / 500 : ℝ))).Finite,
          (∑ z ∈ hfin.toFinset, Y ^ (occurrenceRealPart z - 1)) ≤ C₁ := by
  obtain ⟨C₁, hpos, hmass⟩ := step3_logFree_zeroMass hI4
  refine ⟨C₁, hpos, ?_⟩
  intro Y hYbig
  have hY : 1 < Y := lt_of_lt_of_le (one_lt_pow₀ (by norm_num) (by decide)) hYbig
  have hYpos : 0 < Y := lt_trans zero_lt_one hY
  let P := Y ^ (3 / 50 : ℝ)
  let T := Y ^ (79 / 500 : ℝ)
  let Q : ℝ := ⌈2 * T⌉₊
  have hPT : P ≤ T := Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)
  have hroot : 3 ≤ Y ^ (1 / 500 : ℝ) := by
    calc
      (3 : ℝ) = ((3 : ℝ) ^ (500 : ℕ)) ^ (1 / 500 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show ((500 : ℕ) : ℝ) * (1 / 500) = 1 by norm_num, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hYbig (by norm_num)
  have hT3 : 3 ≤ T :=
    hroot.trans (Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num))
  have hTQ : T ≤ Q := le_trans (by linarith) (Nat.le_ceil (2 * T))
  have hQY : Q ≤ Y ^ (4 / 25 : ℝ) := by
    calc
      Q ≤ 2 * T + 1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * T)).le
      _ ≤ T * 3 := by linarith
      _ ≤ T * Y ^ (1 / 500 : ℝ) := mul_le_mul_of_nonneg_left hroot (by linarith)
      _ = Y ^ (4 / 25 : ℝ) := by
        dsimp [T]
        rw [← Real.rpow_add hYpos]
        congr 1
        norm_num
  exact hmass hY (hPT.trans hTQ) hTQ (hT3.trans hTQ) hQY

end E8

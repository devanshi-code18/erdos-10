import E7.MaskIn3

/-!
# E7 / masked primes, inputs clause (4): concentration of one linear form (modulo McDiarmid)

`conc_Pm`: for primes `S ⊆ [1, x]` and `|a_p| ≤ A`,
`P(|Σ_{p∈S} a_p (b(p) − 1)| ≥ s) ≤ 2 exp(−2s²/V)`, `V = 2 A² e^w BX² (log₂ x + 1)|S| + 2`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace E7.Mask

/-- the linear form in the weights -/
noncomputable def Glin (w : ℝ) (x : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (y : Ix x → Bool) : ℝ :=
  ∑ p ∈ S, a p * (bF w x y p - 1)

/-- the variance proxy -/
noncomputable def Vx (w : ℝ) (x : ℕ) (S : Finset ℕ) (A : ℝ) : ℝ :=
  2 * (A ^ 2 * Real.exp w * BX x ^ 2 * (Nat.log 2 x + 1) * S.card) + 2

lemma Vx_pos (w : ℝ) (x : ℕ) (S : Finset ℕ) (A : ℝ) : 0 < Vx w x S A := by
  unfold Vx
  have : 0 ≤ BX x := by unfold BX; positivity
  positivity

/-- one tail, for a function with mean zero and the bounded differences of a linear form -/
theorem tail_generic (hMc : McDiarmidProd) (w : ℝ) (x : ℕ) (S : Finset ℕ) (A : ℝ) (hA0 : 0 ≤ A)
    (f : (Ix x → Bool) → ℝ) (hint : ∫ y, f y ∂(lawX w x) = 0)
    (hbd : ∀ y i b, |f (Function.update y i b) - f y| ≤ A * Real.exp (w / 2) * nhit x S i)
    (s : ℝ) (hs : 0 < s) :
    lawX w x {y | f y ≤ -s} ≤ ENNReal.ofReal (Real.exp (-2 * s ^ 2 / Vx w x S A)) := by
  classical
  rcases isEmpty_or_nonempty (Ix x) with hE | hNE
  · -- a single configuration: `f` is its mean, `0`
    have hconst : ∀ y, f y = 0 := by
      intro y
      have hf : f = fun _ => f y := funext (fun z => congrArg f (Subsingleton.elim z y))
      rw [← hint, hf, integral_const, probReal_univ, one_smul]
    have : {y | f y ≤ -s} = ∅ := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le, hconst y]; linarith
    rw [this, measure_empty]; exact zero_le
  · set n := Fintype.card (Ix x)
    have hn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
    set κ : ℝ := 1 / n
    set c : Ix x → ℝ := fun i => A * Real.exp (w / 2) * nhit x S i + κ
    have hκ : 0 < κ := by positivity
    have hbd' : ∀ y i b, |f (Function.update y i b) - f y| ≤ c i := fun y i b => (hbd y i b).trans (by simp [c, hκ.le])
    have hM := hMc (Ix x) (fun i => bernM (tm w i.1.1)) f c hbd' s hs
    rw [← lawX, hint, zero_sub] at hM
    refine hM.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    -- `0 < Σ c² ≤ V`
    have hc2pos : 0 < ∑ i, c i ^ 2 := by
      obtain ⟨i⟩ := hNE
      apply lt_of_lt_of_le _ (single_le_sum (f := fun i => c i ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))
      have : 0 < c i := by simp only [c]; have := Real.exp_pos (w / 2); positivity
      positivity
    have hc2le : ∑ i, c i ^ 2 ≤ Vx w x S A := by
      have h1 : ∀ i, c i ^ 2 ≤ 2 * (A * Real.exp (w / 2) * nhit x S i) ^ 2 + 2 * κ ^ 2 := by
        intro i; simp only [c]; nlinarith [sq_nonneg (A * Real.exp (w / 2) * nhit x S i - κ)]
      have h2 := sum_c_sq w x S A hA0
      calc ∑ i, c i ^ 2 ≤ ∑ i, (2 * (A * Real.exp (w / 2) * nhit x S i) ^ 2 + 2 * κ ^ 2) := sum_le_sum (fun i _ => h1 i)
        _ = 2 * ∑ i, (A * Real.exp (w / 2) * nhit x S i) ^ 2 + 2 * (n * κ ^ 2) := by
            rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]; ring
        _ ≤ 2 * (A ^ 2 * Real.exp w * BX x ^ 2 * (Nat.log 2 x + 1) * S.card) + 2 := by
            have : (n : ℝ) * κ ^ 2 ≤ 1 := by
              simp only [κ]; rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
              have : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
              nlinarith
            linarith
        _ = Vx w x S A := rfl
    have hV := Vx_pos w x S A
    have hs2 : 0 ≤ 2 * s ^ 2 := by positivity
    rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hs2 hc2pos hc2le

/-- **concentration of one linear form in the model** -/
theorem conc_Pm (hMc : McDiarmidProd) (w : ℝ) (hw : 0 ≤ w) (x : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ≤ x ∧ p.Prime) (a : ℕ → ℝ) (A : ℝ) (hA0 : 0 ≤ A) (hA : ∀ p ∈ S, |a p| ≤ A)
    (s : ℝ) (hs : 0 < s) :
    Pm w {ω | s ≤ |∑ p ∈ S, a p * (bw w ω p - 1)|} ≤
      2 * ENNReal.ofReal (Real.exp (-2 * s ^ 2 / Vx w x S A)) := by
  set E : Set (Ix x → Bool) := {y | s ≤ |Glin w x S a y|}
  have hpre : {ω | s ≤ |∑ p ∈ S, a p * (bw w ω p - 1)|} = proj x ⁻¹' E := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, E, Glin]
    rw [sum_congr rfl (fun p hp => by rw [bw_eq w x p (hS p hp).1 ω])]
  rw [hpre, ← Measure.map_apply (measurable_proj x) (measurableSet_fin x E), map_proj]
  have hsub : E ⊆ {y | Glin w x S a y ≤ -s} ∪ {y | (fun y => -Glin w x S a y) y ≤ -s} := by
    intro y hy
    simp only [E, Set.mem_setOf_eq] at hy
    simp only [Set.mem_union, Set.mem_setOf_eq]
    rcases le_abs'.mp hy with h | h
    · left; linarith
    · right; linarith
  have hint : ∫ y, Glin w x S a y ∂(lawX w x) = 0 := integral_lin w hw x S hS a
  have hbd : ∀ y i b, |Glin w x S a (Function.update y i b) - Glin w x S a y| ≤ A * Real.exp (w / 2) * nhit x S i :=
    fun y i b => bdd_lin w hw x S a A hA y i b
  have t1 := tail_generic hMc w x S A hA0 (Glin w x S a) hint hbd s hs
  have t2 := tail_generic hMc w x S A hA0 (fun y => -Glin w x S a y) (by rw [integral_neg, hint, neg_zero])
    (fun y i b => by rw [show -Glin w x S a (Function.update y i b) - -Glin w x S a y =
      -(Glin w x S a (Function.update y i b) - Glin w x S a y) by ring, abs_neg]; exact hbd y i b) s hs
  calc lawX w x E ≤ lawX w x ({y | Glin w x S a y ≤ -s} ∪ {y | (fun y => -Glin w x S a y) y ≤ -s}) :=
        measure_mono hsub
    _ ≤ lawX w x {y | Glin w x S a y ≤ -s} + lawX w x {y | (fun y => -Glin w x S a y) y ≤ -s} :=
        measure_union_le _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add t1 t2

end E7.Mask

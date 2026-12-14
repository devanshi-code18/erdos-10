import E7.MaskB1

/-!
# E7 / masked primes (b), part 2: the pair moment `E[b(m) b(m')]`

In the finite model `lawX w x` (all masks relevant up to `x`), for primes `m, m' ≤ x`:
* `integral_pair`: `E[b(m) b(m')] = exp(Σ_i 1[i hits m and m'] μ_i/B_i)` (`∏(1−t)^{−|C(m) ∩ C(m')|}`);
* `pair_ge_one`: `E[b(m) b(m')] ≥ 1`;
* `pair_ge_band`: if `m, m'` share the band of mask `(k, j)`, `2k ≤ r` and `m' − m ∈ B_{2k}` there,
  `E[b(m) b(m')] ≥ 1 + μ_k e^{−28k}`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal

namespace E7.Mask

open Classical in
lemma pair_set (x m m' : ℕ) :
    {y : Ix x → Bool | ¬ delF x y m ∧ ¬ delF x y m'} =
      Set.pi Set.univ (fun i => if hits x m i ∨ hits x m' i then {false} else Set.univ) := by
  ext y
  simp only [Set.mem_setOf_eq, delF_iff, not_exists, not_and, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨h1, h2⟩ i
    split_ifs with hi
    · rcases hi with hi | hi
      · simpa using h1 i hi
      · simpa using h2 i hi
    · trivial
  · intro h
    constructor
    · intro i hi hy
      have := h i; rw [if_pos (Or.inl hi), Set.mem_singleton_iff] at this
      rw [this] at hy; exact Bool.false_ne_true hy
    · intro i hi hy
      have := h i; rw [if_pos (Or.inr hi), Set.mem_singleton_iff] at this
      rw [this] at hy; exact Bool.false_ne_true hy

open Classical in
lemma meas_pair (w : ℝ) (hw : 0 ≤ w) (x m m' : ℕ) :
    lawX w x {y | ¬ delF x y m ∧ ¬ delF x y m'} =
      ENNReal.ofReal (Real.exp (∑ i : Ix x, if hits x m i ∨ hits x m' i then -(muk w i.1.1.1 / Bm i.1.1) else 0)) := by
  rw [pair_set, lawX, Measure.pi_pi, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs
  · rw [bernM_false _ (tm_nonneg w hw _) (tm_le_one w _), one_sub_tm]
  · rw [measure_univ, Real.exp_zero, ENNReal.ofReal_one]

open Classical in
lemma aw_exp (w : ℝ) (hw : 0 ≤ w) (x m : ℕ) (hm : m ≤ x) :
    aw w m = Real.exp (∑ i : Ix x, if hits x m i then -(muk w i.1.1.1 / Bm i.1.1) else 0) := by
  have h1 := meas_survive w hw x m hm
  rw [survive_prod w hw x m, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum] at h1
  exact ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (aw_pos w m).le).mp h1).symm

open Classical in
/-- **the pair moment** -/
theorem integral_pair (w : ℝ) (hw : 0 ≤ w) (x m m' : ℕ) (hm : m ≤ x) (hm' : m' ≤ x) (hp : m.Prime) (hp' : m'.Prime) :
    ∫ y, bF w x y m * bF w x y m' ∂(lawX w x) =
      Real.exp (∑ i : Ix x, if hits x m i ∧ hits x m' i then muk w i.1.1.1 / Bm i.1.1 else 0) := by
  have e : (fun y => bF w x y m * bF w x y m') =
      fun y => (1 / aw w m * (1 / aw w m')) * Set.indicator {y | ¬ delF x y m ∧ ¬ delF x y m'} 1 y := by
    funext y
    unfold bF
    by_cases h1 : delF x y m
    · rw [if_neg (by tauto), Set.indicator_of_notMem (by simp [h1])]; ring
    · by_cases h2 : delF x y m'
      · rw [if_neg (show ¬ (m'.Prime ∧ ¬ delF x y m') by tauto), Set.indicator_of_notMem (by simp [h2])]; ring
      · rw [if_pos ⟨hp, h1⟩, if_pos ⟨hp', h2⟩, Set.indicator_of_mem (show y ∈ {y | ¬ delF x y m ∧ ¬ delF x y m'} from ⟨h1, h2⟩)]
        simp
  rw [e, integral_const_mul, integral_indicator_one (measurableSet_fin x _), measureReal_def,
    meas_pair w hw x m m', ENNReal.toReal_ofReal (Real.exp_pos _).le, aw_exp w hw x m hm, aw_exp w hw x m' hm']
  rw [one_div, one_div, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro i _
  by_cases h1 : hits x m i <;> by_cases h2 : hits x m' i <;> simp [h1, h2]

open Classical in
lemma pair_exp_nonneg (w : ℝ) (hw : 0 ≤ w) (x m m' : ℕ) :
    0 ≤ ∑ i : Ix x, (if hits x m i ∧ hits x m' i then muk w i.1.1.1 / Bm i.1.1 else 0 : ℝ) := by
  classical
  apply sum_nonneg; intro i _
  split_ifs
  · have : (0 : ℝ) < Bm i.1.1 := by exact_mod_cast Bm_pos _
    unfold muk; positivity
  · exact le_rfl

open Classical in
theorem pair_ge_one (w : ℝ) (hw : 0 ≤ w) (x m m' : ℕ) (hm : m ≤ x) (hm' : m' ≤ x) (hp : m.Prime) (hp' : m'.Prime) :
    1 ≤ ∫ y, bF w x y m * bF w x y m' ∂(lawX w x) := by
  classical
  rw [integral_pair w hw x m m' hm hm' hp hp']
  exact Real.one_le_exp (pair_exp_nonneg w hw x m m')

/-- **the pair excess in a common band** -/
theorem pair_ge_band (w : ℝ) (hw : 0 ≤ w) (x m m' : ℕ) (hm : m ≤ x) (hm' : m' ≤ x) (hp : m.Prime) (hp' : m'.Prime)
    (k j : ℕ) (hb : inBand (k, j) m) (hb' : inBand (k, j) m') (hr : 2 * k ≤ rm (k, j))
    (hd : ((m' : ZMod (Nm (k, j))) - m) ∈ B (Nm (k, j)) (Lm (k, j)) (2 * k)) :
    1 + muk w k * Real.exp (-(28 * (k : ℝ))) ≤ ∫ y, bF w x y m * bF w x y m' ∂(lawX w x) := by
  classical
  rw [integral_pair w hw x m m' hm hm' hp hp']
  set mm : Fx x := ⟨(k, j), mem_Fx_of_band hb hm⟩
  set f : Ix x → ℝ := fun i => if hits x m i ∧ hits x m' i then muk w i.1.1.1 / Bm i.1.1 else 0
  have hf0 : ∀ i, 0 ≤ f i := by
    intro i; simp only [f]; split_ifs
    · have : (0 : ℝ) < Bm i.1.1 := by exact_mod_cast Bm_pos _
      unfold muk; positivity
    · exact le_rfl
  have hBpos : (0 : ℝ) < Bm (k, j) := by exact_mod_cast Bm_pos _
  have hmu : 0 ≤ muk w k := by unfold muk; positivity
  -- the component of mask `(k, j)`
  have hcomp : ((B (Nm (k, j)) (Lm (k, j)) (rm (k, j) - 2 * k)).card : ℝ) * (muk w k / Bm (k, j)) ≤ ∑ i, f i := by
    rw [Fintype.sum_sigma]
    set S := (univ : Finset (ZMod (Nm (k, j)))).filter (fun c => ((m : ZMod (Nm (k, j))) - c) ∈
      B (Nm (k, j)) (Lm (k, j)) (rm (k, j) - 2 * k))
    have h1 : ∀ c ∈ S, f ⟨mm, c⟩ = muk w k / Bm (k, j) := by
      intro c hc
      rw [mem_filter] at hc
      obtain ⟨o1, o2⟩ := pair_overlap (Nm (k, j)) (Lm (k, j)) (rm (k, j)) k hr (m : ZMod (Nm (k, j))) m' c hd hc.2
      simp only [f]
      rw [if_pos (show hits x m ⟨mm, c⟩ ∧ hits x m' ⟨mm, c⟩ from ⟨⟨hb, o1⟩, ⟨hb', o2⟩⟩)]
    calc ((B (Nm (k, j)) (Lm (k, j)) (rm (k, j) - 2 * k)).card : ℝ) * (muk w k / Bm (k, j))
        = (S.card : ℝ) * (muk w k / Bm (k, j)) := by rw [card_ballR (k, j) (rm (k, j) - 2 * k) m]
      _ = ∑ c ∈ S, muk w k / Bm (k, j) := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ c ∈ S, f ⟨mm, c⟩ := (sum_congr rfl h1).symm
      _ ≤ ∑ c : ZMod (Nm mm.1), f ⟨mm, c⟩ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hf0 _)
      _ ≤ ∑ m0 : Fx x, ∑ c : ZMod (Nm m0.1), f ⟨m0, c⟩ :=
          single_le_sum (f := fun m0 : Fx x => ∑ c : ZMod (Nm m0.1), f ⟨m0, c⟩)
            (fun m0 _ => sum_nonneg (fun c _ => hf0 _)) (mem_univ mm)
  -- the inner-ball ratio
  have hinner := rad_inner (Nm (k, j)) (Lm (k, j)) (2 * k) hr
  have hratio : Real.exp (-(28 * (k : ℝ))) ≤ ((B (Nm (k, j)) (Lm (k, j)) (rm (k, j) - 2 * k)).card : ℝ) / Bm (k, j) := by
    have e : Real.exp (-(28 * (k : ℝ))) = Real.exp (-(14 * ((2 * k : ℕ) : ℝ))) := by push_cast; ring_nf
    rw [e]; unfold Bm rm; exact hinner
  have hy : muk w k * Real.exp (-(28 * (k : ℝ))) ≤ ∑ i, f i := by
    refine le_trans ?_ hcomp
    calc muk w k * Real.exp (-(28 * (k : ℝ))) ≤ muk w k * (((B (Nm (k, j)) (Lm (k, j)) (rm (k, j) - 2 * k)).card : ℝ) / Bm (k, j)) :=
          mul_le_mul_of_nonneg_left hratio hmu
      _ = _ := by field_simp
  linarith [Real.add_one_le_exp (∑ i, f i)]

end E7.Mask

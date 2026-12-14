import E7.MaskIn7

/-!
# E7 / masked primes (c), part 1: counts of inner points of one mask

For a mask `m`, a radius `ρ` and a set `T ⊆ [0, N_m)`:
`GT m ρ T x = #{n ∈ T : n − c ∈ B_ρ for a chosen centre c}`.
* `meas_not_innerR`: `P(n ∉ inner_ρ) = e^{−μ|B_ρ|/B}`; `integral_GT`: `E GT = |T| (1 − e^{−μ|B_ρ|/B})`;
* `GT_bdd`: flipping centre `c` changes `GT` by at most `h_c = #{n ∈ T : n − c ∈ B_ρ}`;
  `sum_h`: `Σ_c h_c = |T||B_ρ|`, `h_le`: `h_c ≤ |B_ρ|`;
* `conc_GT` (McDiarmid): `P(|GT − E GT| ≥ s) ≤ 2 exp(−2s²/(2|B_ρ|²|T| + 2))`, and `conc_GT_Pm` in the model.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace E7.Mask

/-- `n` lies within radius `ρ` of a chosen centre of mask `m` -/
def innerR (m : ℕ × ℕ) (ρ : ℕ) (x : ZMod (Nm m) → Bool) (n : ℕ) : Prop :=
  ∃ c, x c = true ∧ ((n : ZMod (Nm m)) - c) ∈ B (Nm m) (Lm m) ρ

open Classical in
/-- the count of inner points in `T` -/
noncomputable def GT (m : ℕ × ℕ) (ρ : ℕ) (T : Finset ℕ) (x : ZMod (Nm m) → Bool) : ℝ :=
  ((T.filter (fun n => innerR m ρ x n)).card : ℝ)

lemma meas_not_innerR (w : ℝ) (hw : 0 ≤ w) (m : ℕ × ℕ) (ρ n : ℕ) :
    maskLaw w m {x | ¬ innerR m ρ x n} =
      ENNReal.ofReal (Real.exp (-(muk w m.1 / Bm m)) ^ (B (Nm m) (Lm m) ρ).card) := by
  classical
  set B' := B (Nm m) (Lm m) ρ
  set S := B'.image (fun b => (n : ZMod (Nm m)) - b)
  have hS : S.card = B'.card := card_image_of_injective _ (fun a b h => by simpa using h)
  have hset : {x : ZMod (Nm m) → Bool | ¬ innerR m ρ x n} =
      Set.pi Set.univ (fun c => if c ∈ S then ({false} : Set Bool) else Set.univ) := by
    ext x
    simp only [Set.mem_setOf_eq, innerR, not_exists, not_and, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h c
      split_ifs with hc
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hc
        simp only [Set.mem_singleton_iff]
        by_contra hx
        have hx' : x ((n : ZMod (Nm m)) - b) = true := by simpa using hx
        exact h _ hx' (by simpa using hb)
      · trivial
    · intro h c hc hB
      have hcS : c ∈ S := mem_image.mpr ⟨(n : ZMod (Nm m)) - c, hB, by ring⟩
      have := h c
      rw [if_pos hcS] at this
      simp only [Set.mem_singleton_iff] at this
      rw [this] at hc; exact Bool.false_ne_true hc
  rw [hset, maskLaw, Measure.pi_pi]
  have : ∀ c, bernM (tm w m) (if c ∈ S then ({false} : Set Bool) else Set.univ) =
      if c ∈ S then ENNReal.ofReal (1 - tm w m) else 1 := by
    intro c; split_ifs
    · exact bernM_false _ (tm_nonneg w hw m) (tm_le_one w m)
    · exact measure_univ
  simp_rw [this]
  rw [prod_ite_mem univ S, univ_inter, prod_const, hS, ← ENNReal.ofReal_pow (by linarith [tm_le_one w m])]
  congr 1; unfold tm; ring_nf

/-- the inclusion probability `p_ρ = 1 − e^{−μ|B_ρ|/B}` -/
noncomputable def pIn (w : ℝ) (m : ℕ × ℕ) (ρ : ℕ) : ℝ :=
  1 - Real.exp (-(muk w m.1 * ((B (Nm m) (Lm m) ρ).card / Bm m)))

lemma meas_innerR (w : ℝ) (hw : 0 ≤ w) (m : ℕ × ℕ) (ρ n : ℕ) :
    (maskLaw w m).real {x | innerR m ρ x n} = pIn w m ρ := by
  classical
  have hc : maskLaw w m {x | innerR m ρ x n} = 1 - maskLaw w m {x | ¬ innerR m ρ x n} := by
    rw [← prob_compl_eq_one_sub (measurableSet_any _)]; congr 1; ext x; simp
  have hBpos : (0 : ℝ) < Bm m := by exact_mod_cast Bm_pos m
  have hexp : Real.exp (-(muk w m.1 / Bm m)) ^ (B (Nm m) (Lm m) ρ).card =
      Real.exp (-(muk w m.1 * ((B (Nm m) (Lm m) ρ).card / Bm m))) := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hmu : 0 ≤ muk w m.1 := by unfold muk; positivity
  have hle1 : Real.exp (-(muk w m.1 * ((B (Nm m) (Lm m) ρ).card / Bm m))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; positivity
  rw [measureReal_def, hc, meas_not_innerR w hw m ρ n, hexp,
    ENNReal.toReal_sub_of_le (by rw [ENNReal.ofReal_le_one]; exact hle1) ENNReal.one_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one]
  rfl

open Classical in
/-- **the mean count** -/
theorem integral_GT (w : ℝ) (hw : 0 ≤ w) (m : ℕ × ℕ) (ρ : ℕ) (T : Finset ℕ) :
    ∫ x, GT m ρ T x ∂(maskLaw w m) = T.card * pIn w m ρ := by
  have e : (fun x => GT m ρ T x) = fun x => ∑ n ∈ T, Set.indicator {y | innerR m ρ y n} (1 : (ZMod (Nm m) → Bool) → ℝ) x := by
    funext x
    unfold GT
    rw [card_filter, Nat.cast_sum]
    apply sum_congr rfl; intro n _
    by_cases h : innerR m ρ x n
    · rw [Set.indicator_of_mem (show x ∈ {y | innerR m ρ y n} from h)]; simp [h]
    · rw [Set.indicator_of_notMem (show x ∉ {y | innerR m ρ y n} from h)]; simp [h]
  rw [e, integral_finsetSum T (f := fun n x => Set.indicator {y | innerR m ρ y n} (1 : (ZMod (Nm m) → Bool) → ℝ) x)
    (fun n _ => (integrable_const (1 : ℝ)).indicator (measurableSet_any _))]
  simp_rw [integral_indicator_one (measurableSet_any _), meas_innerR w hw m ρ]
  rw [sum_const, nsmul_eq_mul]

open Classical in
/-- the number of points of `T` centre `c` can make inner -/
noncomputable def hcnt (m : ℕ × ℕ) (ρ : ℕ) (T : Finset ℕ) (c : ZMod (Nm m)) : ℕ :=
  (T.filter (fun n : ℕ => ((n : ZMod (Nm m)) - c) ∈ B (Nm m) (Lm m) ρ)).card

lemma innerR_update (m : ℕ × ℕ) (ρ : ℕ) (x : ZMod (Nm m) → Bool) (c : ZMod (Nm m)) (b : Bool) (n : ℕ)
    (h : ((n : ZMod (Nm m)) - c) ∉ B (Nm m) (Lm m) ρ) :
    innerR m ρ (Function.update x c b) n ↔ innerR m ρ x n := by
  constructor
  · rintro ⟨c', hc', hB⟩
    have hne : c' ≠ c := by rintro rfl; exact h hB
    exact ⟨c', by rwa [Function.update_of_ne hne] at hc', hB⟩
  · rintro ⟨c', hc', hB⟩
    have hne : c' ≠ c := by rintro rfl; exact h hB
    exact ⟨c', by rwa [Function.update_of_ne hne], hB⟩

open Classical in
/-- **bounded differences** -/
theorem GT_bdd (m : ℕ × ℕ) (ρ : ℕ) (T : Finset ℕ) (x : ZMod (Nm m) → Bool) (c : ZMod (Nm m)) (b : Bool) :
    |GT m ρ T (Function.update x c b) - GT m ρ T x| ≤ hcnt m ρ T c := by
  set A := T.filter (fun n : ℕ => ((n : ZMod (Nm m)) - c) ∈ B (Nm m) (Lm m) ρ)
  have key : ∀ (x₁ x₂ : ZMod (Nm m) → Bool), (∀ c', c' ≠ c → x₁ c' = x₂ c') →
      T.filter (fun n => innerR m ρ x₁ n) ⊆ T.filter (fun n => innerR m ρ x₂ n) ∪ A := by
    intro x₁ x₂ hx n hn
    rw [mem_filter] at hn
    rw [mem_union, mem_filter, mem_filter]
    by_cases hnA : ((n : ZMod (Nm m)) - c) ∈ B (Nm m) (Lm m) ρ
    · exact Or.inr ⟨hn.1, hnA⟩
    · left
      refine ⟨hn.1, ?_⟩
      obtain ⟨c', hc', hB⟩ := hn.2
      have hne : c' ≠ c := by rintro rfl; exact hnA hB
      exact ⟨c', by rw [← hx c' hne]; exact hc', hB⟩
  have h1 := card_le_card (key (Function.update x c b) x (fun c' hc' => Function.update_of_ne hc' _ _))
  have h2 := card_le_card (key x (Function.update x c b) (fun c' hc' => (Function.update_of_ne hc' _ _).symm))
  have u1 := card_union_le (T.filter (fun n => innerR m ρ x n)) A
  have u2 := card_union_le (T.filter (fun n => innerR m ρ (Function.update x c b) n)) A
  unfold GT hcnt
  rw [abs_le]
  constructor
  · have : ((T.filter (fun n => innerR m ρ x n)).card : ℝ) ≤
        (T.filter (fun n => innerR m ρ (Function.update x c b) n)).card + A.card := by
      exact_mod_cast h2.trans u2
    linarith
  · have : ((T.filter (fun n => innerR m ρ (Function.update x c b) n)).card : ℝ) ≤
        (T.filter (fun n => innerR m ρ x n)).card + A.card := by
      exact_mod_cast h1.trans u1
    linarith

lemma hcnt_le (m : ℕ × ℕ) (ρ : ℕ) (T : Finset ℕ) (hT : ∀ n ∈ T, n < Nm m) (c : ZMod (Nm m)) :
    hcnt m ρ T c ≤ (B (Nm m) (Lm m) ρ).card := by
  classical
  unfold hcnt
  apply card_le_card_of_injOn (fun n : ℕ => ((n : ZMod (Nm m)) - c))
  · intro n hn; rw [mem_coe, mem_filter] at hn; exact hn.2
  · intro n hn n' hn' h
    rw [mem_coe, mem_filter] at hn hn'
    simp only [sub_left_inj] at h
    exact cast_inj_lt (hT n hn.1) (hT n' hn'.1) h

lemma card_ballR (m : ℕ × ℕ) (ρ n : ℕ) :
    (univ.filter (fun c : ZMod (Nm m) => ((n : ZMod (Nm m)) - c) ∈ B (Nm m) (Lm m) ρ)).card =
      (B (Nm m) (Lm m) ρ).card := by
  classical
  apply card_bij (fun c _ => (n : ZMod (Nm m)) - c)
  · intro c hc; rw [mem_filter] at hc; exact hc.2
  · intro c _ c' _ h; simpa using h
  · intro b hb
    exact ⟨(n : ZMod (Nm m)) - b, by rw [mem_filter]; exact ⟨mem_univ _, by simpa using hb⟩, by ring⟩

lemma sum_hcnt (m : ℕ × ℕ) (ρ : ℕ) (T : Finset ℕ) :
    ∑ c, (hcnt m ρ T c : ℝ) = T.card * (B (Nm m) (Lm m) ρ).card := by
  classical
  have e1 : ∀ c, (hcnt m ρ T c : ℝ) =
      ∑ n ∈ T, (if ((n : ZMod (Nm m)) - c) ∈ B (Nm m) (Lm m) ρ then (1 : ℝ) else 0) := by
    intro c; unfold hcnt; rw [card_filter, Nat.cast_sum]
    apply sum_congr rfl; intro n _; split_ifs <;> simp
  simp_rw [e1]
  rw [sum_comm]
  have e2 : ∀ n ∈ T, ∑ c : ZMod (Nm m), (if ((n : ZMod (Nm m)) - c) ∈ B (Nm m) (Lm m) ρ then (1 : ℝ) else 0) =
      (B (Nm m) (Lm m) ρ).card := by
    intro n _
    rw [← card_ballR m ρ n, card_filter, Nat.cast_sum]
    apply sum_congr rfl; intro c _; split_ifs <;> simp
  rw [sum_congr rfl e2, sum_const, nsmul_eq_mul]

/-- **two-sided concentration of the count** (McDiarmid) -/
theorem conc_GT (hMc : McDiarmidProd) (w : ℝ) (hw : 0 ≤ w) (m : ℕ × ℕ) (ρ : ℕ) (T : Finset ℕ)
    (hT : ∀ n ∈ T, n < Nm m) (s : ℝ) (hs : 0 < s) :
    maskLaw w m {x | s ≤ |GT m ρ T x - T.card * pIn w m ρ|} ≤
      2 * ENNReal.ofReal (Real.exp (-2 * s ^ 2 / (2 * ((B (Nm m) (Lm m) ρ).card : ℝ) ^ 2 * T.card + 2))) := by
  classical
  set n := Fintype.card (ZMod (Nm m))
  have hn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  set κ : ℝ := 1 / n
  have hκ : 0 < κ := by positivity
  set c : ZMod (Nm m) → ℝ := fun c => hcnt m ρ T c + κ
  set V := 2 * ((B (Nm m) (Lm m) ρ).card : ℝ) ^ 2 * T.card + 2
  have hc2pos : 0 < ∑ i, c i ^ 2 := by
    apply lt_of_lt_of_le _ (single_le_sum (f := fun i => c i ^ 2) (fun j _ => sq_nonneg _) (mem_univ 0))
    have : 0 < c 0 := by simp only [c]; positivity
    positivity
  have hc2le : ∑ i, c i ^ 2 ≤ V := by
    have hBc := fun i => (show (hcnt m ρ T i : ℝ) ≤ (B (Nm m) (Lm m) ρ).card by exact_mod_cast hcnt_le m ρ T hT i)
    have h1 : ∀ i, c i ^ 2 ≤ 2 * ((B (Nm m) (Lm m) ρ).card : ℝ) * hcnt m ρ T i + 2 * κ ^ 2 := by
      intro i; simp only [c]
      have h0 : (0 : ℝ) ≤ hcnt m ρ T i := Nat.cast_nonneg _
      nlinarith [sq_nonneg ((hcnt m ρ T i : ℝ) - κ), hBc i]
    calc ∑ i, c i ^ 2 ≤ ∑ i, (2 * ((B (Nm m) (Lm m) ρ).card : ℝ) * hcnt m ρ T i + 2 * κ ^ 2) :=
          sum_le_sum (fun i _ => h1 i)
      _ = 2 * ((B (Nm m) (Lm m) ρ).card : ℝ) * ∑ i, (hcnt m ρ T i : ℝ) + 2 * (n * κ ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]; ring
      _ ≤ V := by
          rw [sum_hcnt]
          have : (n : ℝ) * κ ^ 2 ≤ 1 := by
            simp only [κ]; rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
            have : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
            nlinarith
          simp only [V]; nlinarith
  have hint := integral_GT w hw m ρ T
  have hbd : ∀ y i b, |GT m ρ T (Function.update y i b) - GT m ρ T y| ≤ c i :=
    fun y i b => (GT_bdd m ρ T y i b).trans (by simp [c, hκ.le])
  have hexp : Real.exp (-2 * s ^ 2 / ∑ i, c i ^ 2) ≤ Real.exp (-2 * s ^ 2 / V) := by
    apply Real.exp_le_exp.mpr
    have hV : 0 < V := by simp only [V]; positivity
    rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hc2pos hc2le
  -- lower tail of `GT` and of `−GT`
  have t1 := hMc (ZMod (Nm m)) (fun _ => bernM (tm w m)) (GT m ρ T) c hbd s hs
  have t2 := hMc (ZMod (Nm m)) (fun _ => bernM (tm w m)) (fun y => -GT m ρ T y) c
    (fun y i b => by rw [show -GT m ρ T (Function.update y i b) - -GT m ρ T y =
      -(GT m ρ T (Function.update y i b) - GT m ρ T y) by ring, abs_neg]; exact hbd y i b) s hs
  rw [← maskLaw, hint] at t1
  rw [← maskLaw, integral_neg, hint] at t2
  have hsub : {x | s ≤ |GT m ρ T x - T.card * pIn w m ρ|} ⊆
      {x | GT m ρ T x ≤ T.card * pIn w m ρ - s} ∪ {x | (fun y => -GT m ρ T y) x ≤ -(T.card * pIn w m ρ) - s} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [Set.mem_union, Set.mem_setOf_eq]
    rcases le_abs'.mp hx with h | h
    · left; linarith
    · right; linarith
  calc maskLaw w m {x | s ≤ |GT m ρ T x - T.card * pIn w m ρ|}
      ≤ maskLaw w m ({x | GT m ρ T x ≤ T.card * pIn w m ρ - s} ∪
          {x | (fun y => -GT m ρ T y) x ≤ -(T.card * pIn w m ρ) - s}) := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-2 * s ^ 2 / ∑ i, c i ^ 2)) + ENNReal.ofReal (Real.exp (-2 * s ^ 2 / ∑ i, c i ^ 2)) :=
        add_le_add t1 t2
    _ ≤ _ := by rw [two_mul]; exact add_le_add (ENNReal.ofReal_le_ofReal hexp) (ENNReal.ofReal_le_ofReal hexp)

/-- **in the model** -/
theorem conc_GT_Pm (hMc : McDiarmidProd) (w : ℝ) (hw : 0 ≤ w) (m : ℕ × ℕ) (ρ : ℕ) (T : Finset ℕ)
    (hT : ∀ n ∈ T, n < Nm m) (s : ℝ) (hs : 0 < s) :
    Pm w {ω | s ≤ |GT m ρ T (ω m) - T.card * pIn w m ρ|} ≤
      2 * ENNReal.ofReal (Real.exp (-2 * s ^ 2 / (2 * ((B (Nm m) (Lm m) ρ).card : ℝ) ^ 2 * T.card + 2))) := by
  have hmp := measurePreserving_eval_infinitePi (μ := fun m => maskLaw w m) m
  have := hmp.measure_preimage (s := {x | s ≤ |GT m ρ T x - T.card * pIn w m ρ|}) (measurableSet_any _).nullMeasurableSet
  unfold Pm
  rw [show {ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool | s ≤ |GT m ρ T (ω m) - T.card * pIn w m ρ|} =
    Function.eval m ⁻¹' {x | s ≤ |GT m ρ T x - T.card * pIn w m ρ|} from rfl, this]
  exact conc_GT hMc w hw m ρ T hT s hs

end E7.Mask

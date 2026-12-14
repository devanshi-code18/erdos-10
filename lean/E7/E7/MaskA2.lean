import E7.MaskA1

/-!
# E7 / Proposition `prop:barriers-maskedprimes` (a): the random mask model

Masks `m = (k, j)`: `L_m = 2^k + (k+3) j`, `N_m = 2^{L_m} = 2^{2^k} (2^{k+3})^j`, radius `r_m = rad N_m L_m`,
`B_m = |B_{r_m}|`, centre probability `t_m = 1 − e^{−μ_k/B_m}`, `μ_k = ω 2^{−k−1}` (`ω ∈ (0,1]`).
The model is the infinite product (`Measure.infinitePi`) over all masks of the product Bernoulli laws on
`ℤ/N_mℤ → Bool`. A prime `p` is deleted if for some mask with `k, j ≥ 1` it lies in the band `[N_m/2^{k+3}, N_m)`
and its residue lies in the radius-`r_m` ball of a chosen centre.
Here: the expected number of inner-ball points of the top interval.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace E7.Mask

/-- the mask exponent `L_m` -/
def Lm (m : ℕ × ℕ) : ℕ := 2 ^ m.1 + (m.1 + 3) * m.2

/-- the mask modulus `N_m = 2^{L_m}` -/
abbrev Nm (m : ℕ × ℕ) : ℕ := 2 ^ Lm m

/-- the radius -/
noncomputable def rm (m : ℕ × ℕ) : ℕ := rad (Nm m) (Lm m)

/-- `B_m = |B_{r_m}|` -/
noncomputable def Bm (m : ℕ × ℕ) : ℕ := (B (Nm m) (Lm m) (rm m)).card

lemma Bm_pos (m : ℕ × ℕ) : 0 < Bm m := card_B_pos _ _ _

/-- `μ_k = ω/2^{k+1}` -/
noncomputable def muk (w : ℝ) (k : ℕ) : ℝ := w / 2 ^ (k + 1)

/-- the centre probability -/
noncomputable def tm (w : ℝ) (m : ℕ × ℕ) : ℝ := 1 - Real.exp (-(muk w m.1 / Bm m))

/-- Bernoulli law on `Bool` -/
noncomputable def bernM (t : ℝ) : Measure Bool := (PMF.bernoulli (min 1 t.toNNReal) (min_le_left _ _)).toMeasure

instance (t : ℝ) : IsProbabilityMeasure (bernM t) := by unfold bernM; infer_instance

lemma bernM_false (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : bernM t {false} = ENNReal.ofReal (1 - t) := by
  unfold bernM
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.bernoulli_apply]
  simp only [cond_false]
  have : min 1 t.toNNReal = t.toNNReal := min_eq_right (by
    rw [Real.toNNReal_le_one]; exact h1)
  rw [this, ENNReal.ofReal]
  congr 1; apply NNReal.eq
  rw [NNReal.coe_sub (by rw [Real.toNNReal_le_one]; exact h1), NNReal.coe_one, Real.coe_toNNReal t h0,
    Real.coe_toNNReal (1 - t) (by linarith)]

/-- the law of one mask -/
noncomputable def maskLaw (w : ℝ) (m : ℕ × ℕ) : Measure (ZMod (Nm m) → Bool) :=
  Measure.pi (fun _ => bernM (tm w m))

instance (w : ℝ) (m : ℕ × ℕ) : IsProbabilityMeasure (maskLaw w m) := by unfold maskLaw; infer_instance

/-- **the model** -/
noncomputable def Pm (w : ℝ) : Measure (∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) :=
  Measure.infinitePi (fun m => maskLaw w m)

/-- `p` lies in the band of mask `m = (k, j)` (`k, j ≥ 1`, as in the paper) -/
def inBand (m : ℕ × ℕ) (p : ℕ) : Prop := 1 ≤ m.1 ∧ 1 ≤ m.2 ∧ Nm m / 2 ^ (m.1 + 3) ≤ p ∧ p < Nm m

/-- `p` is deleted by some mask -/
def deleted (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) (p : ℕ) : Prop :=
  ∃ m, inBand m p ∧ ∃ c, ω m c = true ∧ ((p : ZMod (Nm m)) - c) ∈ B (Nm m) (Lm m) (rm m)

/-- the surviving primes `𝒫'` -/
def Psurv (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) : Set ℕ := {p | p.Prime ∧ ¬ deleted ω p}

open Classical in
/-- `E_k^{𝒫'}(x) = #{2 ≤ n ≤ x : no p ∈ 𝒫', p ≤ n, wt(n − p) ≤ k}` -/
noncomputable def Eexc (P' : Set ℕ) (k x : ℕ) : ℕ :=
  ((Icc 2 x).filter (fun n => ¬ ∃ p ∈ P', p ≤ n ∧ wt (n - p) ≤ k)).card

/-- the top interval `[N − N/2^{k+2}, N)` -/
def Itop (m : ℕ × ℕ) : Finset ℕ := Ico (Nm m - Nm m / 2 ^ (m.1 + 2)) (Nm m)

/-- `n` lies in an inner ball (radius `r − k`) of a chosen centre -/
def inner (m : ℕ × ℕ) (x : ZMod (Nm m) → Bool) (n : ℕ) : Prop :=
  ∃ c, x c = true ∧ ((n : ZMod (Nm m)) - c) ∈ B (Nm m) (Lm m) (rm m - m.1)

/-- the inner count -/
noncomputable def cnt (m : ℕ × ℕ) (x : ZMod (Nm m) → Bool) : ℝ :=
  ∑ n ∈ Itop m, Set.indicator {y | inner m y n} 1 x

open Classical in
lemma cnt_eq (m : ℕ × ℕ) (x : ZMod (Nm m) → Bool) : cnt m x = ((Itop m).filter (fun n => inner m x n)).card := by
  unfold cnt
  rw [card_filter, Nat.cast_sum]
  apply sum_congr rfl; intro n _
  by_cases h : inner m x n
  · rw [Set.indicator_of_mem (show x ∈ {y | inner m y n} from h)]; simp [h]
  · rw [Set.indicator_of_notMem (show x ∉ {y | inner m y n} from h)]; simp [h]

/-! ### the expectation -/

lemma tm_nonneg (w : ℝ) (hw : 0 ≤ w) (m : ℕ × ℕ) : 0 ≤ tm w m := by
  unfold tm; rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
  unfold muk; have := Bm_pos m; positivity

lemma tm_le_one (w : ℝ) (m : ℕ × ℕ) : tm w m ≤ 1 := by
  unfold tm; have := Real.exp_pos (-(muk w m.1 / Bm m)); linarith

lemma meas_not_inner (w : ℝ) (hw : 0 ≤ w) (m : ℕ × ℕ) (n : ℕ) :
    maskLaw w m {x | ¬ inner m x n} =
      ENNReal.ofReal (Real.exp (-(muk w m.1 / Bm m)) ^ (B (Nm m) (Lm m) (rm m - m.1)).card) := by
  classical
  set B' := B (Nm m) (Lm m) (rm m - m.1)
  set S := B'.image (fun b => (n : ZMod (Nm m)) - b)
  have hS : S.card = B'.card := card_image_of_injective _ (fun a b h => by simpa using h)
  have hset : {x : ZMod (Nm m) → Bool | ¬ inner m x n} =
      Set.pi Set.univ (fun c => if c ∈ S then ({false} : Set Bool) else Set.univ) := by
    ext x
    simp only [Set.mem_setOf_eq, inner, not_exists, not_and, Set.mem_pi, Set.mem_univ, true_implies]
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

lemma measurableSet_any {N : ℕ} [NeZero N] (s : Set (ZMod N → Bool)) : MeasurableSet s :=
  (Set.toFinite s).measurableSet

lemma one_sub_exp_neg_ge (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) : y / 2 ≤ 1 - Real.exp (-y) := by
  have h := Real.add_one_le_exp y
  have hpos := Real.exp_pos y
  have : Real.exp (-y) = 1 / Real.exp y := by rw [Real.exp_neg]; ring
  rw [this, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hpos]
  nlinarith

/-- **the expectation**: `E(cnt) ≥ |I| μ_k e^{−14k}/2` -/
theorem expect_cnt (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (m : ℕ × ℕ) (hk : m.1 ≤ rm m) :
    ((Itop m).card : ℝ) * (muk w m.1 * Real.exp (-(14 * m.1))) / 2 ≤ ∫ x, cnt m x ∂(maskLaw w m) := by
  set y := muk w m.1 * Real.exp (-(14 * m.1))
  have hmu0 : 0 ≤ muk w m.1 := by unfold muk; positivity
  have hmu1 : muk w m.1 ≤ 1 := by
    unfold muk; rw [div_le_one (by positivity)]
    calc w ≤ 1 := hw1
      _ ≤ 2 ^ (m.1 + 1) := one_le_pow₀ (by norm_num)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by
    have : Real.exp (-(14 * (m.1 : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by have : (0:ℝ) ≤ m.1 := Nat.cast_nonneg _; linarith)
    calc y ≤ muk w m.1 * 1 := mul_le_mul_of_nonneg_left this hmu0
      _ ≤ 1 := by linarith
  unfold cnt
  rw [integral_finsetSum (Itop m) (f := fun n x => Set.indicator {y | inner m y n} (1 : (ZMod (Nm m) → Bool) → ℝ) x)
    (fun n _ => (integrable_const (1 : ℝ)).indicator (measurableSet_any _))]
  rw [show ((Itop m).card : ℝ) * y / 2 = ∑ _n ∈ Itop m, y / 2 by rw [sum_const, nsmul_eq_mul]; ring]
  apply sum_le_sum; intro n _
  rw [integral_indicator_one (measurableSet_any _)]
  -- `P(inner) = 1 − e^{−μ|B'|/B}`
  have hc : maskLaw w m {x | inner m x n} = 1 - maskLaw w m {x | ¬ inner m x n} := by
    rw [← prob_compl_eq_one_sub (measurableSet_any _)]; congr 1; ext x; simp
  have hB' := rad_inner (Nm m) (Lm m) m.1 hk
  set b' := ((B (Nm m) (Lm m) (rm m - m.1)).card : ℝ)
  have hBpos : (0 : ℝ) < Bm m := by exact_mod_cast Bm_pos m
  have hexp : Real.exp (-(muk w m.1 / Bm m)) ^ (B (Nm m) (Lm m) (rm m - m.1)).card =
      Real.exp (-(muk w m.1 * (b' / Bm m))) := by
    rw [← Real.exp_nat_mul]; congr 1; simp only [b']; field_simp
  rw [measureReal_def, hc, meas_not_inner w hw0 m n, hexp]
  have hle1 : Real.exp (-(muk w m.1 * (b' / Bm m))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; have : 0 ≤ b' := Nat.cast_nonneg _; positivity
  rw [ENNReal.toReal_sub_of_le (by rw [ENNReal.ofReal_le_one]; exact hle1) ENNReal.one_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one]
  have hmono : Real.exp (-(muk w m.1 * (b' / Bm m))) ≤ Real.exp (-y) := by
    apply Real.exp_le_exp.mpr
    have : Real.exp (-(14 * (m.1 : ℝ))) ≤ b' / Bm m := by
      have := hB'; unfold rm Bm at *; push_cast at this ⊢; exact this
    simp only [y]; nlinarith
  linarith [one_sub_exp_neg_ge y hy0 hy1]

end E7.Mask

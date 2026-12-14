import E7.MaskIn1

/-!
# E7 / masked primes, inputs clause (2): survival probabilities and `E b(p) = 1`

* `hits x p i`: centre `i` can delete `p`; `delF_iff`;
* `card_hits`: each relevant mask has exactly `|B_{r}|` centres that can delete `p`;
* `sum_band_mu`: `Σ_{m ∈ Fx x, p ∈ band m} μ_{k(m)} = Σ_{k ≥ 1, 2^{2^k} ≤ p} μ_k` for `p ≤ x`;
* `meas_survive`: `P(p survives) = a(p)`; `integral_bF`: `E b(p) = 1` for primes `p ≤ x`;
* `integral_lin`: linear forms `Σ_{p∈S} a_p (b(p) − 1)` over primes `p ≤ x` have mean `0`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace E7.Mask

/-- centre `i` can delete `p` -/
def hits (x p : ℕ) (i : Ix x) : Prop :=
  inBand i.1.1 p ∧ ((p : ZMod (Nm i.1.1)) - i.2) ∈ B (Nm i.1.1) (Lm i.1.1) (rm i.1.1)

lemma delF_iff (x : ℕ) (y : Ix x → Bool) (p : ℕ) : delF x y p ↔ ∃ i, hits x p i ∧ y i = true := by
  constructor
  · rintro ⟨m, hb, c, hc, hB⟩; exact ⟨⟨m, c⟩, ⟨hb, hB⟩, hc⟩
  · rintro ⟨⟨m, c⟩, ⟨hb, hB⟩, hc⟩; exact ⟨m, hb, c, hc, hB⟩

open Classical in
lemma survive_set (x p : ℕ) :
    {y : Ix x → Bool | ¬ delF x y p} = Set.pi Set.univ (fun i => if hits x p i then {false} else Set.univ) := by
  ext y
  simp only [Set.mem_setOf_eq, delF_iff, not_exists, not_and, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h i
    split_ifs with hi
    · simpa using h i hi
    · trivial
  · intro h i hi hy
    have := h i
    rw [if_pos hi] at this
    rw [Set.mem_singleton_iff] at this
    rw [this] at hy; exact Bool.false_ne_true hy

/-- the number of centres of mask `m` that can delete `p` -/
lemma card_hits (m : ℕ × ℕ) (p : ℕ) :
    (univ.filter (fun c : ZMod (Nm m) => ((p : ZMod (Nm m)) - c) ∈ B (Nm m) (Lm m) (rm m))).card = Bm m := by
  classical
  unfold Bm
  apply card_bij (fun c _ => (p : ZMod (Nm m)) - c)
  · intro c hc; rw [mem_filter] at hc; exact hc.2
  · intro c _ c' _ h; simpa using h
  · intro b hb
    exact ⟨(p : ZMod (Nm m)) - b, by rw [mem_filter]; exact ⟨mem_univ _, by simpa using hb⟩, by ring⟩

open Classical in
/-- the masks deleting-able for `p` correspond to the levels `k ≥ 1` with `2^{2^k} ≤ p` -/
theorem sum_band_mu (w : ℝ) (x p : ℕ) (hp : p ≤ x) :
    ∑ m ∈ Fx x, (if inBand m p then muk w m.1 else 0) =
      ∑ k ∈ range (p + 1), (if 1 ≤ k ∧ 2 ^ (2 ^ k) ≤ p then muk w k else 0) := by
  classical
  rw [← sum_filter, ← sum_filter]
  apply sum_nbij (fun m => m.1)
  · intro m hm
    rw [mem_filter] at hm ⊢
    have h1 := band_level_le hm.2
    have h2 : m.1 < 2 ^ m.1 := Nat.lt_two_pow_self
    have h3 : 2 ^ m.1 < 2 ^ (2 ^ m.1) := Nat.lt_two_pow_self
    exact ⟨mem_range.mpr (by omega), hm.2.1, h1⟩
  · intro m hm m' hm' h
    rw [mem_coe, mem_filter] at hm hm'
    obtain ⟨k, j⟩ := m
    obtain ⟨k', j'⟩ := m'
    simp only at h
    subst h
    have := band_unique k j j' p hm.2 hm'.2
    rw [this]
  · intro k hk
    rw [mem_coe, mem_filter] at hk
    refine ⟨(k, jOf k p), ?_, rfl⟩
    have hb := band_exists k p hk.2.1 hk.2.2
    rw [mem_coe, mem_filter]
    exact ⟨mem_Fx_of_band hb hp, hb⟩
  · intro m _; rfl

lemma one_sub_tm (w : ℝ) (m : ℕ × ℕ) : 1 - tm w m = Real.exp (-(muk w m.1 / Bm m)) := by
  unfold tm; ring

open Classical in
lemma survive_prod (w : ℝ) (hw : 0 ≤ w) (x p : ℕ) :
    lawX w x {y | ¬ delF x y p} =
      ∏ i : Ix x, ENNReal.ofReal (Real.exp (if hits x p i then -(muk w i.1.1.1 / Bm i.1.1) else 0)) := by
  rw [survive_set, lawX, Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs
  · rw [bernM_false _ (tm_nonneg w hw _) (tm_le_one w _), one_sub_tm]
  · rw [measure_univ, Real.exp_zero, ENNReal.ofReal_one]

open Classical in
lemma inner_hits (w : ℝ) (x p : ℕ) (m : Fx x) :
    ∑ c : ZMod (Nm m.1), (if hits x p ⟨m, c⟩ then -(muk w m.1.1 / Bm m.1) else 0) =
      -(if inBand m.1 p then muk w m.1.1 else 0) := by
  unfold hits
  by_cases hb : inBand m.1 p
  · simp only [hb, true_and, if_true]
    rw [← sum_filter, sum_const, card_hits, nsmul_eq_mul]
    have : (0 : ℝ) < Bm m.1 := by exact_mod_cast Bm_pos m.1
    field_simp
  · simp [hb]

open Classical in
/-- **survival probability**: `P(p survives) = a(p)` -/
theorem meas_survive (w : ℝ) (hw : 0 ≤ w) (x p : ℕ) (hp : p ≤ x) :
    lawX w x {y | ¬ delF x y p} = ENNReal.ofReal (aw w p) := by
  rw [survive_prod w hw x p, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
  unfold aw
  congr 2
  rw [Fintype.sum_sigma]
  simp_rw [inner_hits w x p]
  rw [sum_neg_distrib, neg_inj, ← sum_band_mu w x p hp]
  exact Finset.sum_coe_sort (Fx x) (fun m => if inBand m p then muk w m.1 else 0)

lemma integrable_fin (w : ℝ) (x : ℕ) (f : (Ix x → Bool) → ℝ) : Integrable f (lawX w x) :=
  Integrable.of_finite

open Classical in
/-- **`E b(p) = 1`** for primes `p ≤ x` -/
theorem integral_bF (w : ℝ) (hw : 0 ≤ w) (x p : ℕ) (hp : p ≤ x) (hpp : p.Prime) :
    ∫ y, bF w x y p ∂(lawX w x) = 1 := by
  have e : (fun y => bF w x y p) = fun y => (1 / aw w p) * Set.indicator {y | ¬ delF x y p} 1 y := by
    funext y
    unfold bF
    by_cases h : delF x y p
    · rw [if_neg (by tauto), Set.indicator_of_notMem (by simpa using h)]; ring
    · rw [if_pos ⟨hpp, h⟩, Set.indicator_of_mem (by simpa using h)]; simp
  rw [e, integral_const_mul, integral_indicator_one (measurableSet_fin x _), measureReal_def,
    meas_survive w hw x p hp, ENNReal.toReal_ofReal (aw_pos w p).le]
  have := aw_pos w p
  field_simp

/-- linear forms over primes `≤ x` in `b(p) − 1` have mean zero -/
theorem integral_lin (w : ℝ) (hw : 0 ≤ w) (x : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p ≤ x ∧ p.Prime)
    (a : ℕ → ℝ) : ∫ y, ∑ p ∈ S, a p * (bF w x y p - 1) ∂(lawX w x) = 0 := by
  rw [integral_finsetSum _ (fun p _ => integrable_fin w x _)]
  apply sum_eq_zero; intro p hp
  rw [integral_const_mul, integral_sub (integrable_fin w x _) (integrable_fin w x _),
    integral_bF w hw x p (hS p hp).1 (hS p hp).2, integral_const, probReal_univ]
  simp

end E7.Mask

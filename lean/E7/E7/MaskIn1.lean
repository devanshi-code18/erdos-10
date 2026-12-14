import E7.MaskRest

/-!
# E7 / masked primes, inputs clause (1): the masks relevant up to `x`, as a finite product

* `Fx x`: the masks `(k, j)` (`k, j ≥ 1`) whose band meets `[1, x]`; `mem_Fx_of_band`;
* `Ix x = Σ m : Fx x, ℤ/N_mℤ` (the centres of these masks), `proj x`, `lawX w x` (product Bernoulli law);
* `map_proj`: the image of the model `Pm w` under `proj x` is `lawX w x`;
* `delF`, `bF`: deletion and weights read through `proj x`; `bw_eq`: `b(p) = bF(proj ω, p)` for `p ≤ x`;
* band arithmetic: `inBand_iff_log`, `band_unique`, `band_exists`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace E7.Mask

/-! ### band arithmetic -/

lemma Lm_eq (k j : ℕ) : Lm (k, j) = 2 ^ k + (k + 3) * j := rfl

lemma Nm_div_eq (k j : ℕ) (hj : 1 ≤ j) : Nm (k, j) / 2 ^ (k + 3) = 2 ^ (2 ^ k + (k + 3) * (j - 1)) := by
  have h1 : k + 3 ≤ (k + 3) * j := Nat.le_mul_of_pos_right _ hj
  unfold Nm
  rw [Lm_eq, Nat.pow_div (h1.trans (Nat.le_add_left _ _)) (by norm_num)]
  congr 1
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e : (k + 3) * (i + 1) = (k + 3) * i + (k + 3) := by ring
  rw [e, ← add_assoc, Nat.add_sub_cancel]

/-- `p ∈ band (k, j)` in terms of `⌊log₂ p⌋` -/
theorem inBand_iff_log (k j p : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j) (hp : p ≠ 0) :
    inBand (k, j) p ↔ 2 ^ k + (k + 3) * (j - 1) ≤ Nat.log 2 p ∧ Nat.log 2 p < 2 ^ k + (k + 3) * j := by
  unfold inBand
  simp only
  rw [Nm_div_eq k j hj, ← Nat.le_log_iff_pow_le (by norm_num) hp]
  unfold Nm
  rw [Lm_eq, ← Nat.log_lt_iff_lt_pow (by norm_num) hp]
  constructor
  · rintro ⟨_, _, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨hk, hj, h1, h2⟩

lemma inBand_pos {m : ℕ × ℕ} {p : ℕ} (h : inBand m p) : p ≠ 0 := by
  obtain ⟨hk, hj, h1, _⟩ := h
  obtain ⟨k, j⟩ := m
  simp only at hk hj h1
  rw [Nm_div_eq k j hj] at h1
  exact (lt_of_lt_of_le (Nat.two_pow_pos _) h1).ne'

/-- each `p` lies in at most one band of a given `k` -/
theorem band_unique (k j j' p : ℕ) (h : inBand (k, j) p) (h' : inBand (k, j') p) : j = j' := by
  have hp := inBand_pos h
  have hk := h.1; have hj := h.2.1; have hj' := h'.2.1
  simp only at hk hj hj'
  rw [inBand_iff_log k j p hk hj hp] at h
  rw [inBand_iff_log k j' p hk hj' hp] at h'
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · have : (k + 3) * j ≤ (k + 3) * (j' - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  · exact heq
  · have : (k + 3) * j' ≤ (k + 3) * (j - 1) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- the band index of `p` at level `k` -/
def jOf (k p : ℕ) : ℕ := (Nat.log 2 p - 2 ^ k) / (k + 3) + 1

theorem band_exists (k p : ℕ) (hk : 1 ≤ k) (hp : 2 ^ (2 ^ k) ≤ p) : inBand (k, jOf k p) p := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos _) hp).ne'
  rw [inBand_iff_log k _ p hk (by unfold jOf; exact Nat.le_add_left 1 _) hp0]
  have hl : 2 ^ k ≤ Nat.log 2 p := (Nat.le_log_iff_pow_le (by norm_num) hp0).mpr hp
  unfold jOf
  simp only [Nat.add_sub_cancel]
  set ℓ := Nat.log 2 p
  have h1 := Nat.div_mul_le_self (ℓ - 2 ^ k) (k + 3)
  have h2 := Nat.lt_div_mul_add (a := ℓ - 2 ^ k) (show 0 < k + 3 by omega)
  constructor
  · rw [mul_comm]; omega
  · have : (k + 3) * ((ℓ - 2 ^ k) / (k + 3) + 1) = (ℓ - 2 ^ k) / (k + 3) * (k + 3) + (k + 3) := by ring
    rw [this]; omega

/-- a band of level `k` meets `[1, x]` only if `2^{2^k} ≤ x` -/
lemma band_level_le {m : ℕ × ℕ} {p : ℕ} (h : inBand m p) : 2 ^ (2 ^ m.1) ≤ p := by
  obtain ⟨k, j⟩ := m
  have hj := h.2.1
  have h1 := h.2.2.1
  simp only at hj h1 ⊢
  rw [Nm_div_eq k j hj] at h1
  exact le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)) h1

/-! ### the relevant masks -/

/-- the masks whose band meets `[1, x]` -/
def Fx (x : ℕ) : Finset (ℕ × ℕ) :=
  ((range (Nat.log 2 x + 1)) ×ˢ (Icc 1 (Nat.log 2 x + 1))).filter
    (fun m => 1 ≤ m.1 ∧ Nm m / 2 ^ (m.1 + 3) ≤ x)

theorem mem_Fx_of_band {m : ℕ × ℕ} {p x : ℕ} (h : inBand m p) (hpx : p ≤ x) : m ∈ Fx x := by
  obtain ⟨k, j⟩ := m
  obtain ⟨hk, hj, h1, _⟩ := h
  simp only at hk hj h1
  have hx0 : x ≠ 0 := by
    rw [Nm_div_eq k j hj] at h1
    exact (lt_of_lt_of_le (Nat.two_pow_pos _) (h1.trans hpx)).ne'
  have hE : 2 ^ k + (k + 3) * (j - 1) ≤ Nat.log 2 x := by
    rw [Nat.le_log_iff_pow_le (by norm_num) hx0, ← Nm_div_eq k j hj]; omega
  have hk' : k < 2 ^ k := Nat.lt_two_pow_self
  have hj' : j - 1 ≤ (k + 3) * (j - 1) := Nat.le_mul_of_pos_left _ (by omega)
  unfold Fx
  simp only [mem_filter, mem_product, mem_range, mem_Icc]
  exact ⟨⟨by omega, hj, by omega⟩, hk, by omega⟩

lemma Fx_band (x : ℕ) {m : ℕ × ℕ} (hm : m ∈ Fx x) : 1 ≤ m.1 ∧ 1 ≤ m.2 ∧ Nm m / 2 ^ (m.1 + 3) ≤ x := by
  unfold Fx at hm; simp only [mem_filter, mem_product, mem_Icc] at hm
  exact ⟨hm.2.1, hm.1.2.1, hm.2.2⟩

/-- the centres of the relevant masks -/
abbrev Ix (x : ℕ) := Σ m : (Fx x), ZMod (Nm m.1)

/-- reading the relevant centres -/
def proj (x : ℕ) (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) : Ix x → Bool := fun i => ω i.1.1 i.2

/-- the product Bernoulli law on the relevant centres -/
noncomputable def lawX (w : ℝ) (x : ℕ) : Measure (Ix x → Bool) := Measure.pi (fun i => bernM (tm w i.1.1))

instance (w : ℝ) (x : ℕ) : IsProbabilityMeasure (lawX w x) := by unfold lawX; infer_instance

theorem measurable_proj (x : ℕ) : Measurable (proj x) := by
  apply measurable_pi_lambda; intro i
  exact (measurable_pi_apply i.2).comp (measurable_pi_apply i.1.1)

lemma measurableSet_fin (x : ℕ) (s : Set (Ix x → Bool)) : MeasurableSet s := (Set.toFinite s).measurableSet

lemma measurableSet_mask (m : ℕ × ℕ) (s : Set (ZMod (Nm m) → Bool)) : MeasurableSet s :=
  (Set.toFinite s).measurableSet

/-- **the finite-dimensional reduction** -/
theorem map_proj (w : ℝ) (x : ℕ) : (Pm w).map (proj x) = lawX w x := by
  classical
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (measurable_proj x) (measurableSet_singleton y)]
  have hpre : proj x ⁻¹' {y} = Set.pi (↑(Fx x))
      (fun m => if h : m ∈ Fx x then ({fun c => y ⟨⟨m, h⟩, c⟩} : Set (ZMod (Nm m) → Bool)) else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe]
    constructor
    · rintro rfl m hm
      rw [dif_pos hm]; rfl
    · intro h; funext i
      have h1 := h i.1.1 i.1.2
      rw [dif_pos i.1.2] at h1
      have h2 := congrFun (Set.mem_singleton_iff.mp h1) i.2
      exact h2
  rw [hpre, Pm, Measure.infinitePi_pi (fun m => maskLaw w m) (fun m _ => measurableSet_mask m _)]
  rw [lawX, ← Set.univ_pi_singleton y, Measure.pi_pi, Fintype.prod_sigma, ← Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro m _
  rw [dif_pos m.2, maskLaw]
  have e : ({fun c => y ⟨⟨m.1, m.2⟩, c⟩} : Set (ZMod (Nm m.1) → Bool)) =
      Set.pi Set.univ (fun c => {y ⟨m, c⟩}) := (Set.univ_pi_singleton _).symm
  rw [e, Measure.pi_pi]

/-! ### deletion and weights through `proj` -/

/-- deletion seen through the relevant centres -/
def delF (x : ℕ) (y : Ix x → Bool) (p : ℕ) : Prop :=
  ∃ m : Fx x, inBand m.1 p ∧ ∃ c : ZMod (Nm m.1), y ⟨m, c⟩ = true ∧
    ((p : ZMod (Nm m.1)) - c) ∈ B (Nm m.1) (Lm m.1) (rm m.1)

theorem deleted_iff (x p : ℕ) (hp : p ≤ x) (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) :
    deleted ω p ↔ delF x (proj x ω) p := by
  constructor
  · rintro ⟨m, hb, c, hc, hB⟩
    exact ⟨⟨m, mem_Fx_of_band hb hp⟩, hb, c, hc, hB⟩
  · rintro ⟨m, hb, c, hc, hB⟩
    exact ⟨m.1, hb, c, hc, hB⟩

open Classical in
/-- the weights through `proj` -/
noncomputable def bF (w : ℝ) (x : ℕ) (y : Ix x → Bool) (p : ℕ) : ℝ :=
  if p.Prime ∧ ¬ delF x y p then 1 / aw w p else 0

theorem bw_eq (w : ℝ) (x p : ℕ) (hp : p ≤ x) (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) :
    bw w ω p = bF w x (proj x ω) p := by
  classical
  unfold bw bF Psurv
  simp only [Set.mem_setOf_eq, deleted_iff x p hp ω]

/-! ### bounds on the activation weight -/

lemma sum_mu_le (w : ℝ) (hw : 0 ≤ w) (p : ℕ) :
    ∑ k ∈ range (p + 1), (if 1 ≤ k ∧ 2 ^ (2 ^ k) ≤ p then muk w k else 0) ≤ w / 2 := by
  have h1 : ∀ k ∈ range (p + 1), (if 1 ≤ k ∧ 2 ^ (2 ^ k) ≤ p then muk w k else 0) ≤
      w * (1 / 2 : ℝ) ^ (k + 1) - (if k = 0 then w / 2 else 0) := by
    intro k _
    unfold muk
    by_cases hk : k = 0
    · subst hk; simp [div_eq_mul_inv]
    · rw [if_neg hk, sub_zero]
      split_ifs
      · rw [div_eq_mul_inv, one_div_pow, one_div]
      · positivity
  refine (sum_le_sum h1).trans ?_
  rw [sum_sub_distrib, sum_ite_eq' (range (p + 1)) 0 (fun _ => w / 2), if_pos (by simp), ← mul_sum]
  have h2 : ∑ k ∈ range (p + 1), (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
    have := sum_geometric_two_le (p + 1)
    have e : ∑ k ∈ range (p + 1), (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) * ∑ k ∈ range (p + 1), (1 / 2 : ℝ) ^ k := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    rw [e]; linarith
  nlinarith

lemma aw_pos (w : ℝ) (p : ℕ) : 0 < aw w p := Real.exp_pos _

lemma aw_le_one (w : ℝ) (hw : 0 ≤ w) (p : ℕ) : aw w p ≤ 1 := by
  unfold aw; rw [Real.exp_le_one_iff, neg_nonpos]
  apply sum_nonneg; intro k _; split_ifs
  · unfold muk; positivity
  · exact le_rfl

lemma inv_aw_le (w : ℝ) (hw : 0 ≤ w) (p : ℕ) : 1 / aw w p ≤ Real.exp (w / 2) := by
  unfold aw
  rw [one_div, ← Real.exp_neg, neg_neg]
  exact Real.exp_le_exp.mpr (sum_mu_le w hw p)

lemma one_le_inv_aw (w : ℝ) (hw : 0 ≤ w) (p : ℕ) : 1 ≤ 1 / aw w p := by
  rw [le_div_iff₀ (aw_pos w p), one_mul]; exact aw_le_one w hw p

lemma bF_nonneg (w : ℝ) (x : ℕ) (y : Ix x → Bool) (p : ℕ) : 0 ≤ bF w x y p := by
  unfold bF; split_ifs
  · exact le_of_lt (div_pos one_pos (aw_pos w p))
  · exact le_rfl

lemma bF_le (w : ℝ) (hw : 0 ≤ w) (x : ℕ) (y : Ix x → Bool) (p : ℕ) : bF w x y p ≤ Real.exp (w / 2) := by
  unfold bF; split_ifs
  · exact inv_aw_le w hw p
  · exact (Real.exp_pos _).le

end E7.Mask

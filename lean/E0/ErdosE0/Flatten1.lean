import ErdosE0.L2

/-!
# Lemma 9.1, sparse case: Steps 1–2 (truncation and the approximate group)

`ν` is a probability density on `ZMod p` with `L = ‖ν‖₂^{-2}`; `e > 1` plays the role of `d^δ`.
Thresholds `lo = ‖ν‖₂² / e⁴ = 1/(e⁴L)` and `hi = e⁴ ‖ν‖₂² = e⁴/L`; `U = {lo ≤ ν ≤ hi}`.

* `step1`: if `‖ν * ν‖₂ ≥ ‖ν‖₂ / e` and `e ≥ 8`, then `‖ν_mid * ν_mid‖₂ ≥ ‖ν‖₂ / (2e)`.
* `step2`: then `E(U) ≥ L³/(4e¹⁸)`, `|U| ≤ e⁴ L`, `|U| ≥ L/(4e⁶)` and `|U|³ ≤ 4e³⁰ E(U)`.
-/

namespace Erdos10.E0

open Finset

variable {p : ℕ} [NeZero p]

/-- Lower threshold `‖ν‖₂²/e⁴`. -/
noncomputable def lo (ν : ZMod p → ℝ) (e : ℝ) : ℝ := l2sq ν / e ^ 4
/-- Upper threshold `e⁴ ‖ν‖₂²`. -/
noncomputable def hi (ν : ZMod p → ℝ) (e : ℝ) : ℝ := e ^ 4 * l2sq ν

noncomputable def νlow (ν : ZMod p → ℝ) (e : ℝ) (x : ZMod p) : ℝ := if ν x < lo ν e then ν x else 0
noncomputable def νmid (ν : ZMod p → ℝ) (e : ℝ) (x : ZMod p) : ℝ :=
  if lo ν e ≤ ν x ∧ ν x ≤ hi ν e then ν x else 0
noncomputable def νhigh (ν : ZMod p → ℝ) (e : ℝ) (x : ZMod p) : ℝ := if hi ν e < ν x then ν x else 0

/-- The level set `U = {x : lo ≤ ν x ≤ hi}`. -/
noncomputable def Uset (ν : ZMod p → ℝ) (e : ℝ) : Finset (ZMod p) :=
  Finset.univ.filter (fun x => lo ν e ≤ ν x ∧ ν x ≤ hi ν e)

theorem lo_le_hi (ν : ZMod p → ℝ) {e : ℝ} (he : 1 ≤ e) : lo ν e ≤ hi ν e := by
  unfold lo hi
  have h0 := l2sq_nonneg ν
  have he4 : 1 ≤ e ^ 4 := one_le_pow₀ he
  rw [div_le_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ e ^ 4 * e ^ 4 := by nlinarith
  have := mul_le_mul_of_nonneg_left h1 h0
  nlinarith

theorem split3 (ν : ZMod p → ℝ) {e : ℝ} (he : 1 ≤ e) :
    ν = νlow ν e + νmid ν e + νhigh ν e := by
  funext x
  have hlh := lo_le_hi ν he
  simp only [Pi.add_apply, νlow, νmid, νhigh]
  by_cases h1 : ν x < lo ν e
  · have h2 : ¬ (lo ν e ≤ ν x ∧ ν x ≤ hi ν e) := fun h => absurd h.1 (not_le.2 h1)
    have h3 : ¬ hi ν e < ν x := fun h => by linarith
    simp [h1, h2, h3]
  · by_cases h3 : hi ν e < ν x
    · have h2 : ¬ (lo ν e ≤ ν x ∧ ν x ≤ hi ν e) := fun h => absurd h.2 (not_le.2 h3)
      simp [h1, h2, h3]
    · have h2 : lo ν e ≤ ν x ∧ ν x ≤ hi ν e := ⟨not_lt.1 h1, not_lt.1 h3⟩
      simp [h1, h2, h3]

theorem conv_add_left (f g h : ZMod p → ℝ) : conv (f + g) h = conv f h + conv g h := by
  funext x; simp [conv, add_mul, Finset.sum_add_distrib]

theorem conv_add_right (f g h : ZMod p → ℝ) : conv f (g + h) = conv f g + conv f h := by
  funext x; simp [conv, mul_add, Finset.sum_add_distrib]

section Bounds

variable (ν : ZMod p → ℝ) (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1)
include hν0 hν1

theorem l2sq_pos : 0 < l2sq ν := by
  by_contra h
  push_neg at h
  have h0 : l2sq ν = 0 := le_antisymm h (l2sq_nonneg ν)
  have : ∀ x, ν x = 0 := by
    intro x
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (ν y))).1 h0 x
      (Finset.mem_univ x)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  simp [this] at hν1

theorem l2sq_le_one : l2sq ν ≤ 1 := by
  have hle : ∀ x, ν x ≤ 1 := fun x => by
    rw [← hν1]
    exact Finset.single_le_sum (fun y _ => hν0 y) (Finset.mem_univ x)
  calc l2sq ν = ∑ x, ν x * ν x := by unfold l2sq; simp [sq]
    _ ≤ ∑ x, ν x * 1 := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hle x) (hν0 x)
    _ = 1 := by simp [hν1]

theorem l1_eq_one : l1 ν = 1 := by rw [l1_eq_sum_of_nonneg hν0, hν1]

theorem l2sq_low_le {e : ℝ} : l2sq (νlow ν e) ≤ lo ν e := by
  unfold l2sq νlow
  calc ∑ x, (if ν x < lo ν e then ν x else 0) ^ 2 ≤ ∑ x, lo ν e * ν x := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with h
        · rw [sq]; exact mul_le_mul_of_nonneg_right h.le (hν0 x)
        · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          have : 0 ≤ lo ν e := by unfold lo; have := l2sq_nonneg ν; positivity
          exact mul_nonneg this (hν0 x)
    _ = lo ν e := by rw [← Finset.mul_sum, hν1, mul_one]

theorem l1_high_le {e : ℝ} (he : 1 ≤ e) : l1 (νhigh ν e) ≤ 1 / e ^ 4 := by
  have hpos := l2sq_pos ν hν0 hν1
  have hhi : 0 < hi ν e := by unfold hi; positivity
  have hnn : ∀ x, 0 ≤ νhigh ν e x := fun x => by unfold νhigh; split_ifs <;> simp [hν0 x]
  rw [l1_eq_sum_of_nonneg hnn]
  calc ∑ x, νhigh ν e x ≤ ∑ x, ν x ^ 2 / hi ν e := by
        refine Finset.sum_le_sum fun x _ => ?_
        unfold νhigh
        split_ifs with h
        · rw [le_div_iff₀ hhi, sq]; exact mul_le_mul_of_nonneg_left h.le (hν0 x)
        · positivity
    _ = 1 / e ^ 4 := by
        rw [← Finset.sum_div]
        change l2sq ν / hi ν e = _
        unfold hi
        field_simp

theorem mid_nonneg {e : ℝ} (x : ZMod p) : 0 ≤ νmid ν e x := by
  unfold νmid; split_ifs <;> simp [hν0 x]

theorem l1_mid_le {e : ℝ} : l1 (νmid ν e) ≤ 1 := by
  rw [l1_eq_sum_of_nonneg (mid_nonneg ν hν0 hν1), ← hν1]
  exact Finset.sum_le_sum fun x _ => by unfold νmid; split_ifs <;> simp [hν0 x]

theorem l2_mid_le {e : ℝ} : l2 (νmid ν e) ≤ l2 ν := by
  unfold l2
  apply Real.sqrt_le_sqrt
  unfold l2sq
  exact Finset.sum_le_sum fun x _ => by unfold νmid; split_ifs <;> simp [sq_nonneg]

/-- **Step 1** (truncation). -/
theorem step1 {e : ℝ} (he : 8 ≤ e) (hneg : l2 ν / e ≤ l2 (conv ν ν)) :
    l2 ν / (2 * e) ≤ l2 (conv (νmid ν e) (νmid ν e)) := by
  have he1 : 1 ≤ e := by linarith
  have hsplit := split3 ν he1
  set a := νlow ν e
  set m := νmid ν e
  set h := νhigh ν e
  have hd1 : conv ν ν = conv a ν + conv m ν + conv h ν := by
    nth_rewrite 1 [hsplit]
    rw [conv_add_left, conv_add_left]
  have hd2 : conv m ν = conv m a + conv m m + conv m h := by
    rw [hsplit, conv_add_right, conv_add_right]
  have hl2 := l2_nonneg ν
  have hlow : l2 a ≤ l2 ν / e ^ 2 := by
    unfold l2
    rw [show Real.sqrt (l2sq ν) / e ^ 2 = Real.sqrt (l2sq ν / e ^ 4) by
      rw [Real.sqrt_div' _ (by positivity), show (e ^ 4 : ℝ) = (e ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (l2sq_low_le ν hν0 hν1)
  have hhigh := l1_high_le ν hν0 hν1 he1
  have hl1 := l1_eq_one ν hν0 hν1
  have hmid1 := l1_mid_le ν hν0 hν1 (e := e)
  have hmid2 := l2_mid_le ν hν0 hν1 (e := e)
  have e1 : l2 (conv a ν) ≤ l2 ν / e ^ 2 :=
    (l2_conv_le' a ν).trans (by rw [hl1, mul_one]; exact hlow)
  have e2 : l2 (conv h ν) ≤ l2 ν / e ^ 4 :=
    (l2_conv_le h ν).trans (by
      calc l1 h * l2 ν ≤ (1 / e ^ 4) * l2 ν := by gcongr
        _ = l2 ν / e ^ 4 := by ring)
  have hl1h : 0 ≤ l1 h := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e3 : l2 (conv m a) ≤ l2 ν / e ^ 2 :=
    (l2_conv_le m a).trans (by
      calc l1 m * l2 a ≤ 1 * (l2 ν / e ^ 2) :=
            mul_le_mul hmid1 hlow (l2_nonneg _) zero_le_one
        _ = _ := one_mul _)
  have e4 : l2 (conv m h) ≤ l2 ν / e ^ 4 :=
    (l2_conv_le' m h).trans (by
      calc l2 m * l1 h ≤ l2 ν * (1 / e ^ 4) := mul_le_mul hmid2 hhigh hl1h hl2
        _ = l2 ν / e ^ 4 := by ring)
  have htri : l2 (conv ν ν) ≤ l2 (conv m m) + (l2 ν / e ^ 2 + l2 ν / e ^ 4 + l2 ν / e ^ 2 +
      l2 ν / e ^ 4) := by
    rw [hd1, hd2]
    have t1 := l2_add_le (conv a ν + (conv m a + conv m m + conv m h)) (conv h ν)
    have t2 := l2_add_le (conv a ν) (conv m a + conv m m + conv m h)
    have t3 := l2_add_le (conv m a + conv m m) (conv m h)
    have t4 := l2_add_le (conv m a) (conv m m)
    linarith
  have he2 : l2 ν / e ^ 4 ≤ l2 ν / e ^ 2 := by
    apply div_le_div_of_nonneg_left hl2 (by positivity)
    exact pow_le_pow_right₀ he1 (by norm_num)
  have hkey : l2 ν / e ≤ l2 (conv m m) + 4 * (l2 ν / e ^ 2) := by linarith
  have hepos : 0 < e := by linarith
  have hq : 4 / e ^ 2 ≤ 1 / (2 * e) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have : l2 ν / (2 * e) + 4 * (l2 ν / e ^ 2) ≤ l2 ν / e := by
    calc l2 ν / (2 * e) + 4 * (l2 ν / e ^ 2) = l2 ν * (1 / (2 * e) + 4 / e ^ 2) := by ring
      _ ≤ l2 ν * (1 / (2 * e) + 1 / (2 * e)) := by gcongr
      _ = l2 ν / e := by field_simp; ring
  linarith

end Bounds

end Erdos10.E0

namespace Erdos10.E0

open Finset

variable {p : ℕ} [NeZero p]

/-- Indicator of a finset. -/
noncomputable def ind (U : Finset (ZMod p)) (x : ZMod p) : ℝ := if x ∈ U then 1 else 0

theorem conv_ind (U : Finset (ZMod p)) (x : ZMod p) :
    conv (ind U) (ind U) x = ((U ×ˢ U).filter (fun xy => xy.1 + xy.2 = x)).card := by
  classical
  have e1 : conv (ind U) (ind U) x = ((Finset.univ.filter (fun y => y ∈ U ∧ x - y ∈ U)).card : ℝ) := by
    unfold conv ind
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : y ∈ U <;> by_cases h2 : x - y ∈ U <;> simp [h1, h2]
  rw [e1]
  congr 1
  apply Finset.card_nbij' (fun y => (y, x - y)) (fun xy => xy.1)
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq]
    exact ⟨⟨hy.1, hy.2⟩, by ring⟩
  · intro xy hxy
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    refine ⟨hxy.1.1, ?_⟩
    have : x - xy.1 = xy.2 := by rw [← hxy.2]; ring
    rw [this]; exact hxy.1.2
  · intro y _; rfl
  · intro xy hxy
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hxy
    ext
    · rfl
    · simp only; rw [← hxy.2]; ring

theorem l2sq_conv_ind (U : Finset (ZMod p)) :
    l2sq (conv (ind U) (ind U)) = Finset.addEnergy U U := by
  rw [Finset.addEnergy_eq_sum_sq, Nat.cast_sum]
  unfold l2sq
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conv_ind]; push_cast; rfl

theorem addEnergy_le_cube (U : Finset (ZMod p)) : Finset.addEnergy U U ≤ U.card ^ 3 := by
  classical
  rw [Finset.addEnergy_eq_card_filter]
  calc _ ≤ ((U ×ˢ U) ×ˢ U).card := by
        apply Finset.card_le_card_of_injOn (fun q => ((q.1.1, q.1.2), q.2.1))
        · intro q hq
          simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hq
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
          exact ⟨⟨hq.1.1.1, hq.1.1.2⟩, hq.1.2.1⟩
        · intro q hq r hr hqr
          simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hq hr
          simp only [Prod.mk.injEq] at hqr
          obtain ⟨⟨h1, h2⟩, h3⟩ := hqr
          have h4 : q.2.2 = r.2.2 := by
            have e1 := hq.2; have e2 := hr.2
            rw [h1, h2, h3] at e1
            linear_combination e2 - e1
          ext <;> simp_all
    _ = U.card ^ 3 := by rw [Finset.card_product, Finset.card_product]; ring

section Step2

variable (ν : ZMod p → ℝ) (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1)
include hν0 hν1

theorem mid_le_ind {e : ℝ} (x : ZMod p) : νmid ν e x ≤ hi ν e * ind (Uset ν e) x := by
  unfold νmid ind Uset
  split_ifs with h1 h2 h2
  · rw [mul_one]; exact h1.2
  · exfalso; apply h2; simp [h1]
  · exfalso; simp at h2; exact h1 h2
  · simp

theorem l2sq_conv_mid_le {e : ℝ} :
    l2sq (conv (νmid ν e) (νmid ν e)) ≤ hi ν e ^ 4 * Finset.addEnergy (Uset ν e) (Uset ν e) := by
  have hhi : 0 ≤ hi ν e := by unfold hi; have := l2sq_nonneg ν; positivity
  have hpt : ∀ x, 0 ≤ conv (νmid ν e) (νmid ν e) x ∧
      conv (νmid ν e) (νmid ν e) x ≤ hi ν e ^ 2 * conv (ind (Uset ν e)) (ind (Uset ν e)) x := by
    intro x
    refine ⟨conv_nonneg (mid_nonneg ν hν0 hν1) (mid_nonneg ν hν0 hν1) x, ?_⟩
    unfold conv
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have h1 := mid_le_ind ν hν0 hν1 (e := e) y
    have h2 := mid_le_ind ν hν0 hν1 (e := e) (x - y)
    have h3 := mid_nonneg ν hν0 hν1 (e := e) y
    have h4 := mid_nonneg ν hν0 hν1 (e := e) (x - y)
    calc νmid ν e y * νmid ν e (x - y) ≤ (hi ν e * ind (Uset ν e) y) * (hi ν e * ind (Uset ν e) (x - y)) :=
          mul_le_mul h1 h2 h4 (le_trans h3 h1)
      _ = hi ν e ^ 2 * (ind (Uset ν e) y * ind (Uset ν e) (x - y)) := by ring
  rw [← l2sq_conv_ind]
  unfold l2sq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  obtain ⟨h0, h1⟩ := hpt x
  calc conv (νmid ν e) (νmid ν e) x ^ 2 ≤ (hi ν e ^ 2 * conv (ind (Uset ν e)) (ind (Uset ν e)) x) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ = hi ν e ^ 4 * conv (ind (Uset ν e)) (ind (Uset ν e)) x ^ 2 := by ring

theorem card_Uset_le {e : ℝ} (he : 1 ≤ e) : ((Uset ν e).card : ℝ) ≤ e ^ 4 / l2sq ν := by
  have hpos := l2sq_pos ν hν0 hν1
  have hlo : 0 < lo ν e := by unfold lo; positivity
  have : ((Uset ν e).card : ℝ) * lo ν e ≤ 1 := by
    calc ((Uset ν e).card : ℝ) * lo ν e = ∑ x ∈ Uset ν e, lo ν e := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Uset ν e, ν x := Finset.sum_le_sum fun x hx => by
          simp only [Uset, Finset.mem_filter] at hx; exact hx.2.1
      _ ≤ ∑ x, ν x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => hν0 x)
      _ = 1 := hν1
  unfold lo at this hlo
  rw [le_div_iff₀ hpos]
  have h2 : ((Uset ν e).card : ℝ) * (l2sq ν / e ^ 4) * e ^ 4 ≤ 1 * e ^ 4 :=
    mul_le_mul_of_nonneg_right this (by positivity)
  field_simp at h2
  linarith

/-- **Step 2** (the approximate group): energy and size bounds for `U`. -/
theorem step2 {e : ℝ} (he : 8 ≤ e)
    (h1 : l2 ν / (2 * e) ≤ l2 (conv (νmid ν e) (νmid ν e))) :
    1 / (4 * e ^ 18 * l2sq ν ^ 3) ≤ (Finset.addEnergy (Uset ν e) (Uset ν e) : ℝ) ∧
      ((Uset ν e).card : ℝ) ≤ e ^ 4 / l2sq ν ∧
      1 / (4 * e ^ 6 * l2sq ν) ≤ (Uset ν e).card ∧
      ((Uset ν e).card : ℝ) ^ 3 ≤ (4 * e ^ 30) * Finset.addEnergy (Uset ν e) (Uset ν e) := by
  have he1 : 1 ≤ e := by linarith
  have hpos := l2sq_pos ν hν0 hν1
  have hepos : 0 < e := by linarith
  set E : ℝ := ((Finset.addEnergy (Uset ν e) (Uset ν e) : ℕ) : ℝ) with hEdef
  set u : ℝ := (((Uset ν e).card : ℕ) : ℝ) with hudef
  set ℓ := l2sq ν
  have hsq : (l2 ν / (2 * e)) ^ 2 ≤ l2sq (conv (νmid ν e) (νmid ν e)) := by
    rw [← l2_sq (conv (νmid ν e) (νmid ν e))]
    exact pow_le_pow_left₀ (by have := l2_nonneg ν; positivity) h1 2
  have hcm := l2sq_conv_mid_le ν hν0 hν1 (e := e)
  rw [div_pow, l2_sq] at hsq
  have hE : 1 / (4 * e ^ 18 * ℓ ^ 3) ≤ E := by
    have h2 : ℓ / (2 * e) ^ 2 ≤ (e ^ 4 * ℓ) ^ 4 * E := hsq.trans hcm
    rw [div_le_iff₀ (by positivity)]
    have : ℓ ≤ (e ^ 4 * ℓ) ^ 4 * E * (2 * e) ^ 2 := by
      rwa [div_le_iff₀ (by positivity)] at h2
    have e3 : (e ^ 4 * ℓ) ^ 4 * E * (2 * e) ^ 2 = ℓ * (E * (4 * e ^ 18 * ℓ ^ 3)) := by ring
    rw [e3] at this
    have := le_of_mul_le_mul_left (by linarith : ℓ * 1 ≤ ℓ * (E * (4 * e ^ 18 * ℓ ^ 3))) hpos
    linarith
  have hu := card_Uset_le ν hν0 hν1 he1
  have hEu : E ≤ u ^ 3 := by rw [hEdef, hudef]; exact_mod_cast addEnergy_le_cube (Uset ν e)
  have hu_low : 1 / (4 * e ^ 6 * ℓ) ≤ u := by
    have h3 : (1 / (4 * e ^ 6 * ℓ)) ^ 3 ≤ u ^ 3 := by
      refine le_trans ?_ (hE.trans hEu)
      rw [div_pow, one_pow, one_div_le_one_div (by positivity) (by positivity)]
      have : (4 : ℝ) * e ^ 18 * ℓ ^ 3 ≤ (4 * e ^ 6 * ℓ) ^ 3 := by
        have : (4 * e ^ 6 * ℓ) ^ 3 = 64 * e ^ 18 * ℓ ^ 3 := by ring
        rw [this]; gcongr; norm_num
      exact this
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h3
  refine ⟨hE, hu, hu_low, ?_⟩
  calc u ^ 3 ≤ (e ^ 4 / ℓ) ^ 3 := pow_le_pow_left₀ (by positivity) hu 3
    _ = 4 * e ^ 30 * (1 / (4 * e ^ 18 * ℓ ^ 3)) := by field_simp
    _ ≤ 4 * e ^ 30 * E := by gcongr

end Step2

end Erdos10.E0

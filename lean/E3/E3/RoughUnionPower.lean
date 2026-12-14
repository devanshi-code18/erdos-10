import E3.NCKAnalytic
import E3.HUIter

/-!
# Weighted order tails for the rough-union argument

An order fibre at `d` contains at most `d` odd primes. Grouping by order
reduces the two tail errors to ordinary power series, without a dyadic cutoff.
-/

namespace E3.RoughUnion

open Finset

/-- A uniform majorant on each order fibre can be summed with multiplicity at most its order. -/
theorem sum_le_sum_image_ord2_mul (P : Finset ℕ) (f g : ℕ → ℝ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hg : ∀ d ∈ P.image ord2, 0 ≤ g d)
    (hf : ∀ p ∈ P, f p ≤ g (ord2 p)) :
    (∑ p ∈ P, f p) ≤ ∑ d ∈ P.image ord2, (d : ℝ) * g d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := ord2) (t := P.image ord2)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  refine Finset.sum_le_sum (fun d hd => ?_)
  calc
    _ ≤ ∑ _p ∈ P.filter (fun p => ord2 p = d), g d := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      obtain ⟨hpP, hpd⟩ := Finset.mem_filter.mp hp
      simpa only [hpd] using hf p hpP
    _ = ((P.filter (fun p => ord2 p = d)).card : ℝ) * g d := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast E3.card_ord_eq_le P hP d) (hg d hd)

/-- The constant used to dominate finite sums of `d^(-s)`. -/
noncomputable def orderTailConstant (s : ℝ) : ℝ := ∑' d : ℕ, 1 / (d : ℝ) ^ s

theorem orderTailConstant_nonneg (s : ℝ) : 0 ≤ orderTailConstant s := by
  unfold orderTailConstant
  exact tsum_nonneg (fun _ => by positivity)

/-- A pointwise order majorant with exponent `-(δ + s + 1)` gives a `Y^(-δ)` tail
for `s > 1`. The extra unit of exponent accounts for the order-fibre multiplicity. -/
theorem sum_le_order_power_tail (P : Finset ℕ) (f : ℕ → ℝ) {Y δ s : ℝ}
    (hY : 0 < Y) (hδ : 0 ≤ δ) (hs : 1 < s)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hAbove : ∀ p ∈ P, Y < (ord2 p : ℝ))
    (hf : ∀ p ∈ P, f p ≤ (ord2 p : ℝ) ^ (-(δ + s + 1))) :
    (∑ p ∈ P, f p) ≤ orderTailConstant s * Y ^ (-δ) := by
  have hAbove' (d : ℕ) (hd : d ∈ P.image ord2) : Y < (d : ℝ) := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    exact hAbove p hp
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s) :=
    Real.summable_one_div_nat_rpow.mpr hs
  calc
    _ ≤ ∑ d ∈ P.image ord2, (d : ℝ) * (d : ℝ) ^ (-(δ + s + 1)) :=
      sum_le_sum_image_ord2_mul P f _ hP (fun _ _ => by positivity) hf
    _ ≤ ∑ d ∈ P.image ord2, Y ^ (-δ) * (1 / (d : ℝ) ^ s) := by
      refine Finset.sum_le_sum (fun d hd => ?_)
      have hdY := hAbove' d hd
      have hd0 := hY.trans hdY
      calc
        _ = (d : ℝ) ^ (-(δ + s + 1) + 1) := by
          rw [Real.rpow_add_one hd0.ne', mul_comm]
        _ = (d : ℝ) ^ ((-δ) + (-s)) := by congr 1; ring
        _ = (d : ℝ) ^ (-δ) * (1 / (d : ℝ) ^ s) := by
          rw [Real.rpow_add hd0, Real.rpow_neg hd0.le s, one_div]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hY hdY.le (neg_nonpos.mpr hδ)) (by positivity)
    _ = Y ^ (-δ) * ∑ d ∈ P.image ord2, 1 / (d : ℝ) ^ s := by rw [Finset.mul_sum]
    _ ≤ Y ^ (-δ) * orderTailConstant s :=
      mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
    _ = _ := mul_comm _ _

/-- Scaled form of the order-tail estimate for weighted majorants. -/
theorem sum_le_order_power_tail_scaled (P : Finset ℕ) (f : ℕ → ℝ) {Y δ s C : ℝ}
    (hY : 0 < Y) (hδ : 0 ≤ δ) (hs : 1 < s) (hC : 0 ≤ C)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hAbove : ∀ p ∈ P, Y < (ord2 p : ℝ))
    (hf : ∀ p ∈ P, f p ≤ C * (ord2 p : ℝ) ^ (-(δ + s + 1))) :
    (∑ p ∈ P, f p) ≤ C * orderTailConstant s * Y ^ (-δ) := by
  calc
    _ ≤ ∑ p ∈ P, C * (ord2 p : ℝ) ^ (-(δ + s + 1)) := Finset.sum_le_sum hf
    _ = C * ∑ p ∈ P, (ord2 p : ℝ) ^ (-(δ + s + 1)) := by rw [Finset.mul_sum]
    _ ≤ C * (orderTailConstant s * Y ^ (-δ)) :=
      mul_le_mul_of_nonneg_left
        (sum_le_order_power_tail P _ hY hδ hs hP hAbove (fun _ _ => le_rfl)) hC
    _ = _ := by ring

/-- U4: on orders `Y < d < p^(1/3)`, a `p^(1/24)` weight gives a `Y^(-3/8)` tail. -/
theorem u4_mass_le (P : Finset ℕ) (w : ℕ → ℝ) {Y C : ℝ} (hY : 2 ≤ Y) (hC : 0 ≤ C)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ C * (p : ℝ) ^ (1 / 24 : ℝ)) :
    (∑ p ∈ P.filter (fun p => Y < (ord2 p : ℝ) ∧ (ord2 p : ℝ) < (p : ℝ) ^ (1 / 3 : ℝ)),
      w p / (p : ℝ)) ≤ C * orderTailConstant (3 / 2) * Y ^ (-(3 / 8 : ℝ)) := by
  let Q := P.filter (fun p => Y < (ord2 p : ℝ) ∧ (ord2 p : ℝ) < (p : ℝ) ^ (1 / 3 : ℝ))
  have hY0 : 0 < Y := by linarith
  apply sum_le_order_power_tail_scaled Q (fun p => w p / (p : ℝ)) hY0 (by norm_num) (by norm_num) hC
  · exact fun p hp => hP p (Finset.mem_filter.mp hp).1
  · exact fun _ hp => (Finset.mem_filter.mp hp).2.1
  · intro p hp
    obtain ⟨hp, hAbove, hsmall⟩ := Finset.mem_filter.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).1.pos
    have hd0 := hY0.trans hAbove
    have hcube : (ord2 p : ℝ) ^ (3 : ℝ) ≤ p := calc
      _ ≤ ((p : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := Real.rpow_le_rpow hd0.le hsmall.le (by norm_num)
      _ = p := by rw [← Real.rpow_mul hp0.le, show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one]
    calc
      _ ≤ (C * (p : ℝ) ^ (1 / 24 : ℝ)) / p := div_le_div_of_nonneg_right (hw p hp).2 hp0.le
      _ = C * (p : ℝ) ^ (-(23 / 24 : ℝ)) := by
        rw [mul_div_assoc, ← Real.rpow_sub_one hp0.ne', show (1 / 24 : ℝ) - 1 = -(23 / 24) by norm_num]
      _ ≤ C * ((ord2 p : ℝ) ^ (3 : ℝ)) ^ (-(23 / 24 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd0 _) hcube
          (by norm_num)) hC
      _ = _ := by rw [← Real.rpow_mul hd0.le]; norm_num

/-- U5: the weighted `d^(-6)` tail is `O(Y^(-3))`. -/
theorem u5_mass_le (P : Finset ℕ) (w : ℕ → ℝ) {Y C : ℝ} (hY : 2 ≤ Y) (hC : 0 ≤ C)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ C * (ord2 p : ℝ) ^ (1 / 4 : ℝ)) :
    (∑ p ∈ P.filter (fun p => Y < (ord2 p : ℝ)), w p * (ord2 p : ℝ) ^ (-6 : ℝ)) ≤
      C * orderTailConstant (7 / 4) * Y ^ (-3 : ℝ) := by
  let Q := P.filter (fun p => Y < (ord2 p : ℝ))
  have hY0 : 0 < Y := by linarith
  apply sum_le_order_power_tail_scaled Q (fun p => w p * (ord2 p : ℝ) ^ (-6 : ℝ)) hY0
    (by norm_num) (by norm_num) hC
  · exact fun p hp => hP p (Finset.mem_filter.mp hp).1
  · exact fun _ hp => (Finset.mem_filter.mp hp).2
  · intro p hp
    obtain ⟨hpP, hpY⟩ := Finset.mem_filter.mp hp
    have hd0 := hY0.trans hpY
    calc
      _ ≤ (C * (ord2 p : ℝ) ^ (1 / 4 : ℝ)) * (ord2 p : ℝ) ^ (-6 : ℝ) :=
        mul_le_mul_of_nonneg_right (hw p hpP).2 (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hd0]; norm_num

/-- U6: a uniform bound for cutoffs `p ≤ z`, with no order-tail restriction. -/
theorem u6_mass_le (P : Finset ℕ) (w : ℕ → ℝ) {z E C : ℝ} (hz : 0 ≤ z) (hE : 0 ≤ E)
    (hC : 0 ≤ C) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) ≤ z)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ C * (p : ℝ) ^ (1 / 4 : ℝ)) :
    (∑ p ∈ P, w p * (ord2 p : ℝ) / E) ≤ C * (z + 1) * z ^ (5 / 4 : ℝ) / E := by
  have hsub : P ⊆ Finset.range (⌊z⌋₊ + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hz).mpr (hP p hp).2.2))
  have hcard : (P.card : ℝ) ≤ z + 1 := calc
    _ ≤ ((Finset.range (⌊z⌋₊ + 1)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = (⌊z⌋₊ : ℝ) + 1 := by simp
    _ ≤ _ := add_le_add (Nat.floor_le hz) le_rfl
  calc
    _ ≤ ∑ _p ∈ P, C * z ^ (5 / 4 : ℝ) / E := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      obtain ⟨hpPrime, hp2, hpz⟩ := hP p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
      have hpGe := hpPrime.two_le
      have hdp : ord2 p ≤ p := (Nat.le_of_dvd (by omega : 0 < p - 1)
        (HU.ord2_dvd_sub_one hpPrime hp2)).trans (Nat.sub_le _ _)
      have hdpR : (ord2 p : ℝ) ≤ p := by exact_mod_cast hdp
      calc
        _ ≤ w p * (p : ℝ) / E :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdpR (hw p hp).1) hE
        _ ≤ (C * (p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) / E :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hw p hp).2 hp0.le) hE
        _ = C * (p : ℝ) ^ (5 / 4 : ℝ) / E := by
          rw [mul_assoc, ← Real.rpow_add_one hp0.ne', show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num]
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp0.le hpz (by norm_num)) hC) hE
    _ = (P.card : ℝ) * (C * z ^ (5 / 4 : ℝ) / E) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (z + 1) * (C * z ^ (5 / 4 : ℝ) / E) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end E3.RoughUnion

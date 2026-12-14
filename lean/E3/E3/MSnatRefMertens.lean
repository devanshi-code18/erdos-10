import E3.Discharged
import E3.NCKAnalytic

/-!
# Mertens interval bounds for the reference sieve

Subtract the verified Mertens reciprocal-prime sums at the two cutoffs, allowing
one extra term for an inclusive lower endpoint. The product correction contributes
only an inverse-square tail.
-/

namespace E3.MS

open Finset Real

private noncomputable def primesTo (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime

private theorem mem_primesTo {x : ℝ} {p : ℕ} (hx : 0 ≤ x) :
    p ∈ primesTo x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  simp only [primesTo, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hx,
    and_comm]

private theorem invLog_bound {w : ℝ} (hw : 2 ≤ w) : (1 : ℝ) / w ≤ 1 / Real.log w := by
  have hwpos : 0 < w := by linarith
  have hlogpos : 0 < Real.log w := Real.log_pos (by linarith)
  exact one_div_le_one_div_of_le hlogpos (by linarith [Real.log_le_sub_one_of_pos hwpos])

private theorem interval_recip_sum_le {B A : ℝ} (hA : 0 ≤ A)
    (herr : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ primesTo x, (1 : ℝ) / p) - Real.log (Real.log x) - B| ≤ A / Real.log x)
    (P : Finset ℕ) {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ z) :
    (∑ p ∈ P, (1 : ℝ) / p) ≤ Real.log (Real.log z) - Real.log (Real.log w) +
      (2 * A + 1) / Real.log w := by
  classical
  have hw0 : 0 < w := by linarith
  have hz0 := hw0.trans_le hwz
  have hwlog : 0 < Real.log w := Real.log_pos (by linarith)
  have hsub : primesTo w ⊆ primesTo z := by
    intro p hp
    obtain ⟨hpp, hpw⟩ := (mem_primesTo hw0.le).mp hp
    exact (mem_primesTo hz0.le).mpr ⟨hpp, hpw.trans hwz⟩
  let gt := P.filter (fun p : ℕ => w < (p : ℝ))
  let eq := P.filter (fun p : ℕ => ¬ w < (p : ℝ))
  have hgt : gt ⊆ primesTo z \ primesTo w := by
    intro p hp
    obtain ⟨hpP, hpw⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp, _, hpz⟩ := hP p hpP
    exact Finset.mem_sdiff.mpr ⟨(mem_primesTo hz0.le).mpr ⟨hpp, hpz⟩,
      fun h => (not_le_of_gt hpw) ((mem_primesTo hw0.le).mp h).2⟩
  have hEq (p : ℕ) (hp : p ∈ eq) : (p : ℝ) = w := by
    obtain ⟨hpP, hpw⟩ := Finset.mem_filter.mp hp
    exact le_antisymm (le_of_not_gt hpw) (hP p hpP).2.1
  have hcard : eq.card ≤ 1 := by
    refine Finset.card_le_one.mpr (fun p hp q hq => ?_)
    exact_mod_cast ((hEq p hp).trans (hEq q hq).symm)
  have hboundary : (∑ p ∈ eq, (1 : ℝ) / p) ≤ 1 / Real.log w := by
    have hcardR : (eq.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    calc
      _ = (eq.card : ℝ) * (1 / w) := by
        rw [Finset.sum_congr rfl (fun p hp => by rw [hEq p hp]), Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 / w := by simpa using mul_le_mul_of_nonneg_right hcardR (by positivity : 0 ≤ 1 / w)
      _ ≤ 1 / Real.log w := invLog_bound hw
  have hdiff : (∑ p ∈ primesTo z \ primesTo w, (1 : ℝ) / p) ≤
      Real.log (Real.log z) - Real.log (Real.log w) + (2 * A) / Real.log w := by
    have hs := Finset.sum_sdiff (f := fun p : ℕ => (1 : ℝ) / p) hsub
    have hW := (abs_le.mp (herr w hw)).1
    have hZ := (abs_le.mp (herr z (hw.trans hwz))).2
    have he := div_le_div_of_nonneg_left hA hwlog (Real.log_le_log hw0 hwz)
    rw [mul_div_assoc]
    linarith only [hs, hW, hZ, he]
  calc
    _ = (∑ p ∈ gt, (1 : ℝ) / p) + ∑ p ∈ eq, (1 : ℝ) / p :=
      (Finset.sum_filter_add_sum_filter_not P (fun p : ℕ => w < (p : ℝ)) (fun p => (1 : ℝ) / p)).symm
    _ ≤ (∑ p ∈ primesTo z \ primesTo w, (1 : ℝ) / p) + 1 / Real.log w :=
      add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hgt (fun _ _ _ => by positivity)) hboundary
    _ ≤ _ := by rw [add_div]; linarith only [hdiff]

private theorem interval_inv_sq_le (P : Finset ℕ) {w : ℝ} (hw : 2 ≤ w)
    (hP : ∀ p ∈ P, w ≤ (p : ℝ)) : (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 2 / Real.log w := by
  have hceil := Nat.le_ceil w
  have hm : 2 ≤ ⌈w⌉₊ := by exact_mod_cast hw.trans hceil
  have hs := E3.sum_inv_sq_le P ⌈w⌉₊ hm (fun p hp => Nat.ceil_le.mpr (hP p hp))
  have hw0 : 0 < w := by linarith
  calc
    _ ≤ 1 / ((⌈w⌉₊ : ℝ) - 1) := hs
    _ ≤ 1 / (w / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    _ = 2 * (1 / w) := by ring
    _ ≤ 2 / Real.log w := by
      simpa only [← mul_div_assoc, mul_one] using
        mul_le_mul_of_nonneg_left (invLog_bound hw) (by norm_num : (0 : ℝ) ≤ 2)

private theorem exp_le_one_add_mul_exp {u T : ℝ} (hu : 0 ≤ u) (hT : u ≤ T) :
    Real.exp u ≤ 1 + u * Real.exp T := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_nonneg u)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have hmul := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hT) hu
  nlinarith only [h, hmul]

private theorem prod_inv_eq_inv_Vprod (P : Finset ℕ) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) = (Vprod P)⁻¹ := by
  rw [Vprod, Finset.prod_inv_distrib]

/-- The reference ratio is bounded by the square of the inverse survival product. -/
theorem prod_one_add_div_Vprod_le_sq (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∏ p ∈ P, (1 + 1 / (p : ℝ))) / Vprod P ≤
      (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) ^ 2 := by
  have hpPos (p : ℕ) (hp : p ∈ P) : 0 < 1 - 1 / (p : ℝ) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hP p hp
    have he : (1 : ℝ) / p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hprod := Finset.prod_le_prod₀ (f := fun p : ℕ => 1 + 1 / (p : ℝ))
      (g := fun p => (1 - 1 / (p : ℝ))⁻¹) (s := P) (fun _ _ => by positivity) (by
        intro p hp
        rw [← one_div, le_div_iff₀ (hpPos p hp)]
        nlinarith only [sq_nonneg (1 / (p : ℝ))])
  have hv : 0 ≤ Vprod P := (Finset.prod_pos hpPos).le
  calc
    _ ≤ (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) / Vprod P := div_le_div_of_nonneg_right hprod hv
    _ = _ := by rw [prod_inv_eq_inv_Vprod, div_eq_mul_inv, pow_two]

/-- Mertens interval bounds for arbitrary finite sets of primes in the closed real interval
`[w,z]`. The same constant works for both the density bound and the reference ratio. -/
theorem refMertens_interval_bounds_of (hM : Mertens2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (P : Finset ℕ) (w z : ℝ), 2 ≤ w → w ≤ z →
      (∀ p ∈ P, p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ z) →
      (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) ≤
        (Real.log z / Real.log w) * (1 + K / Real.log w) ∧
      (∏ p ∈ P, (1 + 1 / (p : ℝ))) / Vprod P ≤
        ((Real.log z / Real.log w) * (1 + K / Real.log w)) ^ 2 := by
  obtain ⟨B, C, hM⟩ := hM
  let A := max C 0
  let D := 2 * A + 5
  let K := max 1 (D * Real.exp (D / Real.log 2))
  have hA : 0 ≤ A := le_max_right _ _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have herr (x : ℝ) (hx : 2 ≤ x) :
      |(∑ p ∈ primesTo x, (1 : ℝ) / p) - Real.log (Real.log x) - B| ≤ A / Real.log x := by
    have hxlog : 0 < Real.log x := Real.log_pos (by linarith)
    exact (hM x hx).trans (div_le_div_of_nonneg_right (le_max_left _ _) hxlog.le)
  refine ⟨K, le_max_left _ _, ?_⟩
  intro P w z hw hwz hP
  have hw0 : 0 < w := by linarith
  have hwlog : 0 < Real.log w := Real.log_pos (by linarith)
  have hzlog : 0 < Real.log z := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP2 (p : ℕ) (hp : p ∈ P) : 2 ≤ p := (hP p hp).1.two_le
  have hrecip := interval_recip_sum_le hA herr P hw hwz hP
  have hsquare := interval_inv_sq_le P hw (fun p hp => (hP p hp).2.1)
  have hsum : (∑ p ∈ P, 1 / ((p : ℝ) - 1)) ≤
      Real.log (Real.log z) - Real.log (Real.log w) + D / Real.log w := by
    calc
      _ ≤ ∑ p ∈ P, (1 / (p : ℝ) + 2 * (1 / (p : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hP2 p hp
        rw [← mul_div_assoc, mul_one]
        exact E3.inv_sub_one_le p hp2
      _ = (∑ p ∈ P, 1 / (p : ℝ)) + 2 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (Real.log (Real.log z) - Real.log (Real.log w) + (2 * A + 1) / Real.log w) +
          2 * (2 / Real.log w) := add_le_add hrecip (mul_le_mul_of_nonneg_left hsquare (by norm_num))
      _ = _ := by dsimp [D]; ring
  have hExp : Real.exp (D / Real.log w) ≤ 1 + K / Real.log w := by
    have hu : 0 ≤ D / Real.log w := div_nonneg hD hwlog.le
    have hT : D / Real.log w ≤ D / Real.log 2 :=
      div_le_div_of_nonneg_left hD hlog2 (Real.log_le_log (by norm_num) hw)
    calc
      _ ≤ 1 + (D / Real.log w) * Real.exp (D / Real.log 2) := exp_le_one_add_mul_exp hu hT
      _ = 1 + (D * Real.exp (D / Real.log 2)) / Real.log w := by ring
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right (le_max_right _ _) hwlog.le)
  have hprod : (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) ≤
      (Real.log z / Real.log w) * (1 + K / Real.log w) := calc
    _ = (Vprod P)⁻¹ := prod_inv_eq_inv_Vprod P
    _ ≤ Real.exp (∑ p ∈ P, 1 / ((p : ℝ) - 1)) := by
      have h := one_div_le_one_div_of_le (Real.exp_pos _) (E3.Vprod_ge P hP2)
      simpa only [one_div, Real.exp_neg, inv_inv] using h
    _ ≤ Real.exp (Real.log (Real.log z) - Real.log (Real.log w) + D / Real.log w) :=
      Real.exp_le_exp.mpr hsum
    _ = (Real.log z / Real.log w) * Real.exp (D / Real.log w) := by
      rw [Real.exp_add, Real.exp_sub, Real.exp_log hzlog, Real.exp_log hwlog]
    _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by positivity)
  refine ⟨hprod, (prod_one_add_div_Vprod_le_sq P hP2).trans (pow_le_pow_left₀ ?_ hprod 2)⟩
  refine Finset.prod_nonneg (fun p hp => inv_nonneg.mpr ?_)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hP2 p hp
  have h : (1 : ℝ) / p ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

/-- The closed-interval bounds, discharged using the verified Mertens II theorem. -/
theorem refMertens_interval_bounds :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (P : Finset ℕ) (w z : ℝ), 2 ≤ w → w ≤ z →
      (∀ p ∈ P, p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ z) →
      (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) ≤
        (Real.log z / Real.log w) * (1 + K / Real.log w) ∧
      (∏ p ∈ P, (1 + 1 / (p : ℝ))) / Vprod P ≤
        ((Real.log z / Real.log w) * (1 + K / Real.log w)) ^ 2 :=
  refMertens_interval_bounds_of E3.mertens2

open Classical in
/-- The reference-sieve form: filter a finite prime set at the inclusive lower cutoff. -/
theorem refMertens_filter_bounds :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (P : Finset ℕ) (w z : ℝ), 2 ≤ w → w ≤ z →
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) →
      (∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - 1 / (p : ℝ))⁻¹) ≤
        (Real.log z / Real.log w) * (1 + K / Real.log w) ∧
      (∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 + 1 / (p : ℝ))) /
          Vprod (P.filter (fun p : ℕ => w ≤ (p : ℝ))) ≤
        ((Real.log z / Real.log w) * (1 + K / Real.log w)) ^ 2 := by
  obtain ⟨K, hK, h⟩ := refMertens_interval_bounds
  refine ⟨K, hK, fun P w z hw hwz hP => h (P.filter _) w z hw hwz ?_⟩
  intro p hp
  obtain ⟨hp, hpw⟩ := Finset.mem_filter.mp hp
  exact ⟨(hP p hp).1, hpw, (hP p hp).2⟩

end E3.MS

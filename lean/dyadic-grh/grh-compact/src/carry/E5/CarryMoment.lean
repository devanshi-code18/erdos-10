import E5.LDPBase
import E5.Vendor.E4Weight

/-! # Two-state finite moment estimate for the weight of the sum of two words -/

namespace E5.Carry

open Finset

/-- The output bit rate of two independent binary words under addition with carry. -/
noncomputable def carryRate (u : ℝ) : ℝ := 2*u-u^2/((1-u)^2+u^2)

noncomputable def bernWeight (u : ℝ) (r x : ℕ) : ℝ :=
  u^(E4.wt x)*(1-u)^(r-E4.wt x)

/-- Finite exponential moment on two independent Bernoulli words, with incoming carry `c`. -/
noncomputable def carryMoment (u z : ℝ) (r c : ℕ) : ℝ :=
  ∑ x ∈ range (2^r), ∑ y ∈ range (2^r),
    bernWeight u r x * bernWeight u r y * z^(E4.wt ((x+y+c) % 2^r))

private noncomputable def bitWeight (u : ℝ) (i : ℕ) : ℝ := u^i*(1-u)^(1-i)

private lemma bernWeight_succ (u : ℝ) (r x i : ℕ) (hx : x < 2^r) (hi : i < 2) :
    bernWeight u (r+1) (2*x+i) = bitWeight u i * bernWeight u r x := by
  have hw := E4.wt_le r x hx
  unfold bernWeight bitWeight
  rw [E4.wt_two_mul_add _ _ hi]
  have h : r+1-(i+E4.wt x) = (1-i)+(r-E4.wt x) := by omega
  rw [h,pow_add,pow_add]
  ring

private lemma wt_mod_add_low (r x y i j c : ℕ) :
    E4.wt (((2*x+i)+(2*y+j)+c)%2^(r+1)) =
      ((i+j+c)%2) + E4.wt ((x+y+(i+j+c)/2) % 2^r) := by
  let D : ℕ := 2^r
  let m := x+y+(i+j+c)/2
  let b := (i+j+c)%2
  have hb : b<2 := Nat.mod_lt _ (by decide)
  have hsum : 2*x+i+(2*y+j)+c = 2*m+b := by
    have h := Nat.mod_add_div (i+j+c) 2
    dsimp [m,b]
    omega
  have hm : 2*m+b = (2*(m%D)+b)+(2*D)*(m/D) := by
    have h := Nat.mod_add_div m D
    conv_lhs => rw [← h]
    ring
  have hmod : 2*(m%D)+b < 2*D := by
    have h := Nat.mod_lt m (show 0<D by dsimp [D]; positivity)
    omega
  rw [hsum,hm,pow_succ,mul_comm (2^r) 2]
  change E4.wt (((2*(m%D)+b)+(2*D)*(m/D))%(2*D)) = b+E4.wt (m%D)
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hmod,E4.wt_two_mul_add _ _ hb]

private noncomputable def slice (u z : ℝ) (r c i j : ℕ) : ℝ :=
  ∑ x ∈ range (2^r), ∑ y ∈ range (2^r),
    bernWeight u (r+1) (2*x+i) * bernWeight u (r+1) (2*y+j) *
      z^(E4.wt (((2*x+i)+(2*y+j)+c) % 2^(r+1)))

private lemma moment_four (u z : ℝ) (r c : ℕ) :
    carryMoment u z (r+1) c = slice u z r c 0 0 + slice u z r c 0 1 +
      slice u z r c 1 0 + slice u z r c 1 1 := by
  unfold carryMoment slice
  rw [pow_succ,mul_comm (2^r) 2,E4.sum_range_two_mul]
  simp_rw [E4.sum_range_two_mul]
  simp only [add_zero,Finset.sum_add_distrib]
  ring

private lemma slice_eq (u z : ℝ) (r c i j : ℕ) (hi : i < 2) (hj : j < 2) :
    slice u z r c i j = (bitWeight u i*bitWeight u j*z^((i+j+c)%2)) *
      carryMoment u z r ((i+j+c)/2) := by
  unfold slice carryMoment
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [bernWeight_succ _ _ _ _ (mem_range.mp hx) hi,
    bernWeight_succ _ _ _ _ (mem_range.mp hy) hj, wt_mod_add_low,pow_add]
  ring

lemma moment_zero (u z : ℝ) (r : ℕ) :
    carryMoment u z (r+1) 0 = ((1-u)^2 + 2*u*(1-u)*z) * carryMoment u z r 0 +
      u^2 * carryMoment u z r 1 := by
  rw [moment_four]
  simp only [slice_eq u z r 0 0 0 (by decide) (by decide),
    slice_eq u z r 0 0 1 (by decide) (by decide),
    slice_eq u z r 0 1 0 (by decide) (by decide),
    slice_eq u z r 0 1 1 (by decide) (by decide)]
  norm_num [bitWeight]
  ring

lemma moment_one (u z : ℝ) (r : ℕ) :
    carryMoment u z (r+1) 1 = (1-u)^2*z * carryMoment u z r 0 +
      (2*u*(1-u) + u^2*z) * carryMoment u z r 1 := by
  rw [moment_four]
  simp only [slice_eq u z r 1 0 0 (by decide) (by decide),
    slice_eq u z r 1 0 1 (by decide) (by decide),
    slice_eq u z r 1 1 0 (by decide) (by decide),
    slice_eq u z r 1 1 1 (by decide) (by decide)]
  norm_num [bitWeight]
  ring

lemma carryRate_eq (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    carryRate u = u^2 + (1-u)^2*(2*u*(1-u))/((1-u)^2+u^2) := by
  have h : 0 < (1-u)^2+u^2 := by nlinarith [sq_nonneg u]
  unfold carryRate
  field_simp [h.ne']
  ring

lemma carryRate_range {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    0 ≤ carryRate u ∧ carryRate u ≤ 1 := by
  constructor
  · rw [carryRate_eq u hu hu']
    have h : 0 ≤ 1-u := by linarith
    positivity
  · unfold carryRate
    have h : 0 ≤ u^2/((1-u)^2+u^2) := by positivity
    linarith

private noncomputable def carryGamma (u : ℝ) : ℝ := (1-2*u)^2/((1-u)^2+u^2)
private noncomputable def carryWeight (u z : ℝ) : ℝ := 1+carryGamma u*(z-1)

private lemma carry_rows (u z : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2) (hz : 1 ≤ z) :
    ((1-u)^2 + 2*u*(1-u)*z) + u^2 * carryWeight u z = 1+carryRate u*(z-1) ∧
    (1-u)^2*z + (2*u*(1-u)+u^2*z)*carryWeight u z ≤
      (1+carryRate u*(z-1))*carryWeight u z := by
  have hD : 0 < (1-u)^2+u^2 := by nlinarith [sq_nonneg u]
  have hv : u^2 ≤ carryRate u := by
    rw [carryRate_eq u hu hu']
    have h : 0 ≤ 1-u := by linarith
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨?_,?_⟩
  · unfold carryWeight carryGamma carryRate
    field_simp [hD.ne']
    ring
  · have h : (1+carryRate u*(z-1))*carryWeight u z -
      ((1-u)^2*z + (2*u*(1-u)+u^2*z)*carryWeight u z) =
        carryGamma u*(carryRate u-u^2)*(z-1)^2 := by
      unfold carryWeight carryGamma carryRate
      field_simp [hD.ne']
      ring
    apply sub_nonneg.mp
    rw [h]
    exact mul_nonneg (mul_nonneg (by unfold carryGamma; positivity) (sub_nonneg.mpr hv)) (sq_nonneg _)

/-- The binary carry process has the Bernoulli exponential-moment upper bound at `carryRate`. -/
theorem carryMoment_le (u z : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2) (hz : 1 ≤ z) (r : ℕ) :
    carryMoment u z r 0 ≤ (1+carryRate u*(z-1))^r := by
  let w := carryWeight u z
  let L := 1+carryRate u*(z-1)
  have hν : 0 ≤ carryRate u := (carryRate_range hu hu').1
  have hzu : 0 ≤ z-1 := sub_nonneg.mpr hz
  have hw : 1 ≤ w := by dsimp [w,carryWeight,carryGamma]; exact le_add_of_nonneg_right (by positivity)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hrow := carry_rows u z hu hu' hz
  have hu1 : 0 ≤ 1-u := by linarith
  change carryMoment u z r 0 ≤ L^r
  have both (r : ℕ) : carryMoment u z r 0 ≤ L^r ∧ carryMoment u z r 1 ≤ L^r*w := by
    induction r with
    | zero => simpa [carryMoment,bernWeight,E4.wt_zero] using hw
    | succ r ih =>
      rcases ih with ⟨ih0,ih1⟩
      constructor
      · rw [moment_zero]
        calc
          _ ≤ ((1-u)^2+2*u*(1-u)*z)*L^r+u^2*(L^r*w) :=
            add_le_add (mul_le_mul_of_nonneg_left ih0 (by positivity)) (mul_le_mul_of_nonneg_left ih1 (by positivity))
          _ = L^r*(((1-u)^2+2*u*(1-u)*z)+u^2*w) := by ring
          _ = _ := by rw [show ((1-u)^2+2*u*(1-u)*z)+u^2*w=L from hrow.1,pow_succ]
      · rw [moment_one]
        calc
          _ ≤ (1-u)^2*z*L^r+(2*u*(1-u)+u^2*z)*(L^r*w) :=
            add_le_add (mul_le_mul_of_nonneg_left ih0 (by positivity)) (mul_le_mul_of_nonneg_left ih1 (by positivity))
          _ = L^r*((1-u)^2*z+(2*u*(1-u)+u^2*z)*w) := by ring
          _ ≤ L^r*(L*w) := mul_le_mul_of_nonneg_left hrow.2 (pow_nonneg hL _)
          _ = _ := by rw [pow_succ,mul_assoc]
  exact (both r).1

end E5.Carry

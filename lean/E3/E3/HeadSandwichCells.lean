import E3.HeadSandwichTransport

/-!
# Cell estimates for finite families of periodic functions

The mixed estimate is transported from individual cells by exact summation; this does not
compare a tail period with the box length.
-/

namespace E3.HeadSandwich

open Finset

lemma boxMean_add {K E : ℕ} (f g : (Fin K → ℕ) → ℝ) :
    boxMean K E (fun x => f x + g x) = boxMean K E f + boxMean K E g := by
  simp [E3.boxMean, Finset.sum_add_distrib, add_div]

lemma boxMean_sub {K E : ℕ} (f g : (Fin K → ℕ) → ℝ) :
    boxMean K E (fun x => f x - g x) = boxMean K E f - boxMean K E g := by
  simp [E3.boxMean, Finset.sum_sub_distrib, sub_div]

lemma boxMean_const_mul {K E : ℕ} (c : ℝ) (f : (Fin K → ℕ) → ℝ) :
    boxMean K E (fun x => c * f x) = c * boxMean K E f := by
  simp [E3.boxMean, ← Finset.mul_sum, mul_div_assoc]

lemma boxMean_sum {K E : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin K → ℕ) → ℝ) :
    boxMean K E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, boxMean K E (f i) := by
  unfold boxMean
  rw [Finset.sum_comm, Finset.sum_div]

lemma boxMean_mono {K E : ℕ} {f g : (Fin K → ℕ) → ℝ} (h : ∀ x, f x ≤ g x) :
    boxMean K E f ≤ boxMean K E g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

/-- A fiber is the same cell as the shared MS interface, for its least representative. -/
lemma cellBox_eq_fiber {K E : ℕ} {M c : Fin K → ℕ} (hM : ∀ i, 0 < M i) (hc : c ∈ residues M) :
    MS.cellBox K E M c = fiber E M c := by
  ext x
  rw [mem_fiber hM hc]
  simp only [MS.cellBox, mem_filter, reduce, funext_iff]
  have hci : ∀ i, c i < M i := by simpa [residues] using (Fintype.mem_piFinset.mp hc)
  simp_rw [fun i => Nat.mod_eq_of_lt (hci i)]

lemma sum_box_cell {K E : ℕ} (M : Fin K → ℕ) (hM : ∀ i, 0 < M i)
    {f : (Fin K → ℕ) → ℝ} (hf : Periodic M f) (g : (Fin K → ℕ) → ℝ) :
    (∑ x ∈ box K E, f x * g x) = ∑ c ∈ residues M, f c * ∑ x ∈ MS.cellBox K E M c, g x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := box K E) (t := residues M) (g := reduce M)
    (fun x _ => reduce_mem M hM x) (fun x => f x * g x)]
  refine sum_congr rfl fun c hc => ?_
  have hfc : (box K E).filter (fun x => reduce M x = c) = MS.cellBox K E M c := by
    rw [cellBox_eq_fiber hM hc]
    ext x
    rw [mem_filter, mem_fiber hM hc]
  rw [hfc, Finset.mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have hxc := ((mem_fiber hM hc x).1 (cellBox_eq_fiber hM hc ▸ hx)).2
  rw [← hxc, periodic_reduce hf]

/-- A cell-wise absolute error survives multiplication by a bounded periodic weight. -/
theorem box_cell_mixed {K E : ℕ} (hE : 0 < E) (M : Fin K → ℕ) (hM : ∀ i, 0 < M i)
    {f : (Fin K → ℕ) → ℝ} (hf : Periodic M f) (hbound : ∀ x, |f x| ≤ 1)
    (g v : (Fin K → ℕ) → ℝ) (d ε : ℝ) (he : 0 ≤ ε)
    (hcell : ∀ c ∈ residues M, (MS.cellBox K E M c).Nonempty →
      |MS.cellBoxMean K E M c (fun x => g x * v x) - MS.cellBoxMean K E M c g / d| ≤ ε) :
    |boxMean K E (fun x => f x * (g x * v x)) - boxMean K E (fun x => f x * g x) / d| ≤ ε := by
  let B : ℝ := (E : ℝ) ^ K
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have hB : 0 < B := by dsimp [B]; positivity
  have herr (c : Fin K → ℕ) (hc : c ∈ residues M) :
      |(∑ x ∈ MS.cellBox K E M c, g x * v x) - (∑ x ∈ MS.cellBox K E M c, g x) / d|
        ≤ ε * (MS.cellBox K E M c).card := by
    by_cases hne : (MS.cellBox K E M c).Nonempty
    · have hcpos : (0 : ℝ) < (MS.cellBox K E M c).card := by exact_mod_cast hne.card_pos
      have h := hcell c hc hne
      unfold MS.cellBoxMean at h
      rw [show (∑ x ∈ MS.cellBox K E M c, g x) / ((MS.cellBox K E M c).card : ℝ) / d =
          (∑ x ∈ MS.cellBox K E M c, g x) / d / ((MS.cellBox K E M c).card : ℝ) by ring,
        ← sub_div, abs_div, abs_of_pos hcpos, div_le_iff₀ hcpos] at h
      exact h
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hempty]
  unfold boxMean
  rw [sum_box_cell M hM hf, sum_box_cell M hM hf]
  change |(∑ c ∈ residues M, f c * ∑ x ∈ MS.cellBox K E M c, g x * v x) / B -
    (∑ c ∈ residues M, f c * ∑ x ∈ MS.cellBox K E M c, g x) / B / d| ≤ ε
  have hrewrite : (∑ c ∈ residues M, f c * ∑ x ∈ MS.cellBox K E M c, g x * v x) / B -
      (∑ c ∈ residues M, f c * ∑ x ∈ MS.cellBox K E M c, g x) / B / d =
      (∑ c ∈ residues M, f c * ((∑ x ∈ MS.cellBox K E M c, g x * v x) -
        (∑ x ∈ MS.cellBox K E M c, g x) / d)) / B := by
    simp only [mul_sub, sum_sub_distrib, ← mul_div_assoc, ← sum_div, sub_div]
    ring
  rw [hrewrite, abs_div, abs_of_pos hB, div_le_iff₀ hB]
  calc
    _ ≤ ∑ c ∈ residues M, |f c * ((∑ x ∈ MS.cellBox K E M c, g x * v x) -
        (∑ x ∈ MS.cellBox K E M c, g x) / d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ residues M, ε * (MS.cellBox K E M c).card := by
      refine sum_le_sum fun c hc => ?_
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hbound c) (abs_nonneg _)).trans (by simpa using herr c hc)
    _ = ε * B := by
      rw [← Finset.mul_sum]
      congr 1
      dsimp [B]
      rw [← sum_fiber_card M hM]
      exact sum_congr rfl fun c hc => by rw [cellBox_eq_fiber hM hc]

/-- Representation of a real function as a finite weighted sum of bounded cell functions. -/
structure CellPolynomial (K : ℕ) where
  n : ℕ
  coeff : Fin n → ℝ
  value : Fin n → (Fin K → ℕ) → ℝ
  modulus : Fin n → Fin K → ℕ
  modulus_pos : ∀ v i, 0 < modulus v i
  bounded : ∀ v x, |value v x| ≤ 1
  periodic : ∀ v, Periodic (modulus v) (value v)

noncomputable def CellPolynomial.eval {K : ℕ} (P : CellPolynomial K) (x : Fin K → ℕ) : ℝ :=
  ∑ v, P.coeff v * P.value v x

noncomputable def CellPolynomial.mass {K : ℕ} (P : CellPolynomial K) : ℝ := ∑ v, |P.coeff v|

/-- Sum the cell error with only a coefficient-mass loss. -/
theorem CellPolynomial.box_mixed {K E : ℕ} (hE : 0 < E) (P : CellPolynomial K)
    (g v : (Fin K → ℕ) → ℝ) (d ε : ℝ) (he : 0 ≤ ε)
    (h : ∀ i c, c ∈ residues (P.modulus i) → (MS.cellBox K E (P.modulus i) c).Nonempty →
      |MS.cellBoxMean K E (P.modulus i) c (fun x => g x * v x) -
        MS.cellBoxMean K E (P.modulus i) c g / d| ≤ ε) :
    |boxMean K E (fun x => P.eval x * (g x * v x)) -
      boxMean K E (fun x => P.eval x * g x) / d| ≤ P.mass * ε := by
  simp only [CellPolynomial.eval, CellPolynomial.mass, Finset.sum_mul]
  simp_rw [mul_assoc, boxMean_sum, boxMean_const_mul, sum_div, mul_div_assoc]
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (box_cell_mixed hE (P.modulus i) (P.modulus_pos i) (P.periodic i) (P.bounded i) g v d ε he (h i))
    (abs_nonneg _)

/-- Transport a whole polynomial multiplied by a bounded function of period `R`. Here `D` is a
uniform bound on one coordinate modulus of the polynomial; a product bound `D * R` suffices. -/
theorem CellPolynomial.box_complete {K E L D R : ℕ} (hE : 0 < E) (hL : 0 < L)
    (P : CellPolynomial K) (hD : ∀ v j, P.modulus v j ≤ D) (hML : ∀ v j, P.modulus v j ∣ L)
    (hR : 0 < R) (hRL : R ∣ L) {f : (Fin K → ℕ) → ℝ}
    (hf : Periodic (fun _ : Fin K => R) f) (hbound : ∀ x, |f x| ≤ 1) :
    |boxMean K E (fun x => P.eval x * f x) - MS.cplxMean K L (fun x => P.eval x * f x)|
      ≤ P.mass * (2 * K * ((D * R : ℕ) : ℝ) / E) := by
  simp only [← boxMean_eq_cplxMean, CellPolynomial.eval, CellPolynomial.mass, Finset.sum_mul]
  simp_rw [mul_assoc, boxMean_sum, boxMean_const_mul]
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [abs_mul, boxMean_eq_cplxMean K L]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  let M (j : Fin K) := (P.modulus v j).lcm R
  have hM : ∀ j, 0 < M j := fun j => Nat.lcm_pos (P.modulus_pos v j) hR
  have hMR : ∀ j, M j ∣ L := fun j => Nat.lcm_dvd (hML v j) hRL
  have hMD : ∀ j, M j ≤ D * R := fun j =>
    (Nat.le_of_dvd (Nat.mul_pos (P.modulus_pos v j) hR) (Nat.lcm_dvd_mul _ _)).trans
      (Nat.mul_le_mul_right _ (hD v j))
  rw [← mul_assoc]
  apply box_complete_abs hE hL M hM hMD hMR
  · exact periodic_mul (periodic_dvd (P.periodic v) (fun j => Nat.dvd_lcm_left _ _))
      (periodic_dvd hf (fun j => Nat.dvd_lcm_right _ _))
  · intro x
    rw [abs_mul]
    nlinarith [mul_le_mul (P.bounded v x) (hbound x) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]

end E3.HeadSandwich

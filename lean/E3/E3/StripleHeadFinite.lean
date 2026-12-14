import E3.StripleInterface
import E3.HeadSandwichFinish

/-!
# Inserting a periodic middle condition into the head sandwich

The middle condition is kept as a single bounded periodic function. For complete-to-box
transport we use its actual period `lcmOrd M`; for mixed estimates each term is evaluated on
cells with coordinate moduli `lcm(m_j, Pmid)`. No expansion into middle supports is needed.
-/

namespace E3.S3

open Finset HeadSandwich

lemma avoidI_period_of_orders {K R : ℕ} (M : Finset ℕ) (t : ℕ → ℕ)
    (hM : ∀ q ∈ M, ord2 q ∣ R) : Periodic (fun _ : Fin K => R) (avoidI M t) :=
  periodic_dvd (periodic_avoidI M t) (fun _ => Finset.lcm_dvd hM)

lemma abs_avoidI_le_one {K : ℕ} (M : Finset ℕ) (t : ℕ → ℕ) (x : Fin K → ℕ) :
    |avoidI M t x| ≤ 1 := by rw [abs_of_nonneg (avoidI_nonneg M t x)]; exact avoidI_le_one M t x

/-- Adjoin one bounded periodic factor without increasing the coefficient mass. -/
noncomputable def withMiddle {K Pmid : ℕ} (P : CellPolynomial K) (hPmid : 0 < Pmid)
    (M : (Fin K → ℕ) → ℝ) (hM : Periodic (fun _ : Fin K => Pmid) M) (hMb : ∀ x, |M x| ≤ 1) :
    CellPolynomial K where
  n := P.n
  coeff := P.coeff
  value := fun v x => P.value v x * M x
  modulus := fun v j => Nat.lcm (P.modulus v j) Pmid
  modulus_pos := fun v j => Nat.lcm_pos (P.modulus_pos v j) hPmid
  bounded := fun v => mul_bounded (P.bounded v) hMb
  periodic := fun v => periodic_lcm_mul (P.periodic v) hM

lemma withMiddle_eval {K Pmid : ℕ} (P : CellPolynomial K) (hPmid : 0 < Pmid)
    (M : (Fin K → ℕ) → ℝ) (hM : Periodic (fun _ : Fin K => Pmid) M) (hMb : ∀ x, |M x| ≤ 1)
    (x : Fin K → ℕ) : (withMiddle P hPmid M hM hMb).eval x = P.eval x * M x := by
  simp only [withMiddle, CellPolynomial.eval, Finset.sum_mul, mul_assoc]
  rfl

@[simp] lemma withMiddle_mass {K Pmid : ℕ} (P : CellPolynomial K) (hPmid : 0 < Pmid)
    (M : (Fin K → ℕ) → ℝ) (hM : Periodic (fun _ : Fin K => Pmid) M) (hMb : ∀ x, |M x| ≤ 1) :
    (withMiddle P hPmid M hM hMb).mass = P.mass := rfl

lemma cellBoxMean_one {K N : ℕ} {m bv : Fin K → ℕ} (h : (MS.cellBox K N m bv).Nonempty) :
    MS.cellBoxMean K N m bv (fun _ => (1:ℝ)) = 1 := by
  unfold MS.cellBoxMean
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_self]
  exact_mod_cast h.card_pos.ne'

/-- The cell estimate for the tail, after weighting each cell by a head term and the middle. -/
lemma box_mixed_withMiddle {K N Pmid : ℕ} (hN : 0 < N) (hPmid : 0 < Pmid) (P : CellPolynomial K)
    (M v : (Fin K → ℕ) → ℝ) (hM : Periodic (fun _ : Fin K => Pmid) M) (hMb : ∀ x, |M x| ≤ 1)
    (d ξ : ℝ) (hξ : 0 ≤ ξ)
    (hcell : ∀ (i : Fin P.n) (bv : Fin K → ℕ),
      (MS.cellBox K N (fun j => Nat.lcm (P.modulus i j) Pmid) bv).Nonempty →
      |MS.cellBoxMean K N (fun j => Nat.lcm (P.modulus i j) Pmid) bv v - 1/d| ≤ ξ) :
    |boxMean K N (fun x => P.eval x * M x * v x) - boxMean K N (fun x => P.eval x * M x) / d|
      ≤ P.mass*ξ := by
  let Q := withMiddle P hPmid M hM hMb
  have h := Q.box_mixed hN (fun _ => (1:ℝ)) v d ξ hξ (fun i bv _ hn => by
    simp only [one_mul, cellBoxMean_one hn]
    exact hcell i bv hn)
  simpa only [Q, withMiddle_eval, withMiddle_mass, one_mul, mul_one] using h

/-- Finite form of the two estimates. The tail input is only a statement on cells, and the
complete-model gap needs no independence between head and middle. -/
theorem headMid_finite {K N Pmid D : ℕ} {B δ ξ : ℝ} (hN : 0 < N) (hPmid : 0 < Pmid)
    (P₀ M J : Finset ℕ) (t tJ : ℕ → ℕ) (hP₀ : ∀ p ∈ P₀, p.Prime ∧ p ≠ 2)
    (hM' : ∀ q ∈ M, q.Prime ∧ q ≠ 2) (hM : ∀ q ∈ M, ord2 q ∣ Pmid)
    (hdis : Disjoint P₀ M) (hd : 0 < MS.NJ J) (hξ : 0 ≤ ξ)
    (A : HeadBracket K (lcmOrd P₀) P₀ t D B δ)
    (hcell : ∀ m bv : Fin K → ℕ, (∀ j, 0 < m j ∧ m j ≤ D) →
      (MS.cellBox K N (fun j => Nat.lcm (m j) Pmid) bv).Nonempty →
      |MS.cellBoxMean K N (fun j => Nat.lcm (m j) Pmid) bv (xS J tJ) - 1 / MS.NJ J| ≤ ξ) :
    let τ := B*(2*(K:ℝ)*((D*lcmOrd M : ℕ):ℝ)/N)
    |boxMean K N (fun x => avoidI P₀ t x * avoidI M t x) - headProb K (P₀ ∪ M) t| ≤ δ+τ ∧
    |boxMean K N (fun x => avoidI P₀ t x * avoidI M t x * xS J tJ x) -
        boxMean K N (fun x => avoidI P₀ t x * avoidI M t x)/MS.NJ J|
      ≤ (δ+2*τ)/MS.NJ J + B*ξ := by
  classical
  dsimp only
  let R := lcmOrd M
  let U := lcmOrd P₀
  let L := lcmOrd (P₀ ∪ M)
  let τ := B*(2*(K:ℝ)*((D*R : ℕ):ℝ)/N)
  let ζ := avoidI (K := K) M t
  let f := fun x => avoidI P₀ t x * ζ x
  let m := fun x => A.lower.eval x * ζ x
  let p := fun x => A.upper.eval x * ζ x
  have hU : 0 < U := lcmOrd_pos _ hP₀
  have hR : 0 < R := lcmOrd_pos _ hM'
  have hL : 0 < L := lcmOrd_pos _ (fun q hq => (mem_union.mp hq).elim (hP₀ q) (hM' q))
  have hUL : U ∣ L := lcmOrd_dvd_lcmOrd_of_subset subset_union_left
  have hRL : R ∣ L := lcmOrd_dvd_lcmOrd_of_subset subset_union_right
  have hm : |boxMean K N m - MS.cplxMean K L m| ≤ τ := by
    have h := A.lower.box_complete hN hL (fun i j => (A.lower_mod i j).1)
      (fun i j => ((A.lower_mod i j).2).trans hUL) hR hRL (periodic_avoidI M t) (abs_avoidI_le_one M t)
    exact h.trans (mul_le_mul_of_nonneg_right A.lower_mass (by positivity))
  have hp : |boxMean K N p - MS.cplxMean K L p| ≤ τ := by
    have h := A.upper.box_complete hN hL (fun i j => (A.upper_mod i j).1)
      (fun i j => ((A.upper_mod i j).2).trans hUL) hR hRL (periodic_avoidI M t) (abs_avoidI_le_one M t)
    exact h.trans (mul_le_mul_of_nonneg_right A.upper_mass (by positivity))
  have hpt (x : Fin K → ℕ) : m x ≤ f x ∧ f x ≤ p x :=
    ⟨mul_le_mul_of_nonneg_right (A.sandwich x).1 (avoidI_nonneg M t x),
     mul_le_mul_of_nonneg_right (A.sandwich x).2 (avoidI_nonneg M t x)⟩
  have hDperiod : Periodic (fun _ : Fin K => U) (fun x => A.upper.eval x - A.lower.eval x) :=
    periodic_sub (A.upper.periodic_const (fun i j => (A.upper_mod i j).2))
      (A.lower.periodic_const (fun i j => (A.lower_mod i j).2))
  have hGapU : MS.cplxMean K L (fun x => p x - m x) ≤ δ := by
    have hg : MS.cplxMean K L (fun x => p x - m x) ≤
        MS.cplxMean K L (fun x => A.upper.eval x - A.lower.eval x) := by
      apply cplxMean_mono
      intro x
      change A.upper.eval x * ζ x - A.lower.eval x * ζ x ≤ _
      rw [← sub_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (avoidI_le_one M t x)
        (sub_nonneg.mpr ((A.sandwich x).1.trans (A.sandwich x).2))
    exact hg.trans ((cplxMean_periodic_change hL hU hUL hDperiod).trans_le A.complete_gap)
  have hGapB : boxMean K N (fun x => p x - m x) ≤ δ+2*τ := by
    rw [cplxMean_sub] at hGapU
    rw [boxMean_sub]
    linarith only [hGapU,(abs_le.mp hm).1,(abs_le.mp hp).2]
  have hcomplete : MS.cplxMean K L f = headProb K (P₀ ∪ M) t := by
    rw [← cplxMean_avoidI_eq_headProb]
    congr 1
    funext x
    unfold f ζ avoidI
    exact (Finset.prod_union hdis).symm
  constructor
  · have hzB : boxMean K N (fun _ => (0:ℝ)) ≤ 0 := by simp [boxMean]
    have hzU : MS.cplxMean K L (fun _ => (0:ℝ)) ≤ 0 := by simp [MS.cplxMean]
    have h := bracket_transfer (K := K) (E := N) (M := L) f f m p (fun _ => 0) δ τ 0
      (fun _ => le_rfl) (fun _ => by simp) hpt hGapU hm hp hzB hzU
    simpa only [hcomplete,add_zero,f,ζ,τ,R] using h
  · have hζp : Periodic (fun _ : Fin K => Pmid) ζ := avoidI_period_of_orders M t hM
    have ht (W : CellPolynomial K) (hW : ∀ i j, W.modulus i j ≤ D) (hWB : W.mass ≤ B) :
        |boxMean K N (fun x => W.eval x * ζ x * xS J tJ x) -
          boxMean K N (fun x => W.eval x * ζ x)/MS.NJ J| ≤ B*ξ := by
      have h := box_mixed_withMiddle hN hPmid W ζ (xS J tJ) hζp (abs_avoidI_le_one M t) (MS.NJ J) ξ hξ
        (fun i bv hn => hcell (W.modulus i) bv (fun j => ⟨W.modulus_pos i j,hW i j⟩) hn)
      exact h.trans (mul_le_mul_of_nonneg_right hWB hξ)
    have hzB : boxMean K N (fun _ => (0:ℝ)) ≤ 0 := by simp [boxMean]
    have hzM : boxMean K N (fun x => (0:ℝ) * xS J tJ x) ≤ 0/MS.NJ J := by simp [boxMean]
    have h := bracket_mixed (K := K) (E := N) f f m p (fun _ => 0) (xS J tJ) (MS.NJ J)
      (δ+2*τ) 0 0 (B*ξ) hd (xS_nonneg J tJ) (fun _ => le_rfl) (fun _ => by simp) hpt hGapB
      (ht A.lower (fun i j => (A.lower_mod i j).1) A.lower_mass)
      (ht A.upper (fun i j => (A.upper_mod i j).1) A.upper_mass) hzB hzM
    simpa only [f,ζ,τ,R,max_self,add_zero] using h

end E3.S3

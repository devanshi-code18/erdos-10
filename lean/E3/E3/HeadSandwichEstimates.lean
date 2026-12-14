import E3.HeadSandwichFinite
import E3.HeadSandwichInsert

/-! # Combining the head bracket, untouched block estimate, and box cells -/

namespace E3.HeadSandwich

open Finset

lemma CellPolynomial.periodic_const {K M : ℕ} (P : CellPolynomial K)
    (hM : ∀ i j, P.modulus i j ∣ M) : Periodic (fun _ : Fin K => M) P.eval := by
  intro a b hab
  unfold CellPolynomial.eval
  exact sum_congr rfl fun i _ => by rw [periodic_dvd (P.periodic i) (hM i) a b hab]

lemma good_rough_ge {H q : ℕ} {c η b : ℝ} (hb : 0 < b)
    (hp : MS.IsMid c η b H q) (hg : MS.IsGood H q) :
    (q : ℝ) ^ (1/(2*b)) ≤ roughPart (MS.Ycut H) (ord2 q) := by
  have hpos : 0 ≤ (ord2 q : ℝ) := by positivity
  have he : 0 < 1/(2*b) := by positivity
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ (q : ℝ)) hp.2.2.2.2.le he.le
  rw [← Real.rpow_mul hpos, show b * (1/(2*b)) = 1/2 by field_simp, ← Real.sqrt_eq_rpow] at h
  exact h.trans hg

lemma tailNJ_le {η A₁ : ℝ} {H r : ℕ} (hH : 1 ≤ (H : ℝ)) (hA : 1 ≤ A₁)
    (J : Finset ℕ) (hj : J.card ≤ r) (hJ : ∀ p ∈ J, MS.IsTail η A₁ H p) :
    0 < MS.NJ J ∧ MS.NJ J ≤ (A₁*(H:ℝ))^r := by
  have h : 1 ≤ A₁*(H:ℝ) := one_le_mul_of_one_le_of_one_le hA hH
  unfold MS.NJ
  refine ⟨prod_pos (fun p hp => by exact_mod_cast (hJ p hp).1.pos), ?_⟩
  calc
    _ ≤ ∏ _p ∈ J, A₁*(H:ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p hp => (hJ p hp).2.1)
    _ = (A₁*(H:ℝ))^J.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ h hj

/-- The same cell estimates apply to a single head-hit indicator, with no coefficient loss. -/
lemma hit_box_mixed {K H : ℕ} (hH : 0 < H) (p : ℕ) (S J : Finset ℕ) (t tJ : ℕ → ℕ)
    (hp : 0 < ord2 p) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ c, (MS.cellBox K H (fun _ => ord2 p) c).Nonempty →
      |MS.cellBoxMean K H (fun _ => ord2 p) c (fun x => xS S t x * xS J tJ x) -
        MS.cellBoxMean K H (fun _ => ord2 p) c (xS S t) / MS.NJ J| ≤ ε) :
    |boxMean K H (fun x => hitI p t x * xS S t x * xS J tJ x) -
      boxMean K H (fun x => hitI p t x * xS S t x) / MS.NJ J| ≤ ε := by
  simpa only [mul_assoc] using box_cell_mixed hH (fun _ => ord2 p) (fun _ => hp)
    (periodic_hitI (dvd_refl _) t) (hitI_bound p t) (xS S t) (xS J tJ) (MS.NJ J) ε hε
    (fun c _ hc => h c hc)

/-- The untouched sandwich, inserted in both laws. The small polynomial moduli are controlled
individually, not by taking the common period of the head. -/
theorem insert_untouched {K H L M D : ℕ} {B ε γ C R : ℝ}
    (hH : 0 < H) (hL : 0 < L) (hM : 0 < M) (hML : M ∣ L)
    (P S : Finset ℕ) (t : ℕ → ℕ) (Y : ℝ)
    (hFib : FibreHitUpperAt γ K C) (hC : 0 ≤ C)
    (htests : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ord2 q ∣ L ∧ (q : ℝ)^γ ≤ roughPart Y (ord2 q))
    (hdisj : ∀ q ∈ S, ∀ p ∈ S, p ≠ q → Disjoint (Ival Y q) (Ival Y p))
    (hcob : M ∣ coblockOf L (S.biUnion (Ival Y))) (hSL : lcmOrd S ∣ L)
    (hR : (∏ q ∈ S, (1/(q:ℝ)+C/(q:ℝ)^2)) ≤ R) (hε : 0 ≤ ε)
    (A : HeadBracket K M P t D B ε) :
    let Fm := fun x => A.lower.eval x * xS S t x
    let Fp := fun x => A.upper.eval x * xS S t x
    let τ := B * (2 * (K:ℝ) * ((D * lcmOrd S : ℕ):ℝ) / H)
    (∀ x, Fm x ≤ avoidI P t x * xS S t x ∧ avoidI P t x * xS S t x ≤ Fp x) ∧
    MS.cplxMean K L (fun x => Fp x - Fm x) ≤ ε * R ∧
    |boxMean K H Fm - MS.cplxMean K L Fm| ≤ τ ∧
    |boxMean K H Fp - MS.cplxMean K L Fp| ≤ τ ∧
    boxMean K H (fun x => Fp x - Fm x) ≤ ε * R + 2*τ := by
  dsimp only
  have hs (x : Fin K → ℕ) := A.sandwich x
  have hS (q : ℕ) (hq : q ∈ S) : q.Prime ∧ q ≠ 2 := ⟨(htests q hq).1,(htests q hq).2.1⟩
  have hPp := A.upper.periodic_const (fun i j => (A.upper_mod i j).2)
  have hPm := A.lower.periodic_const (fun i j => (A.lower_mod i j).2)
  have hg := periodic_sub hPp hPm
  have hg0 : ∀ x, 0 ≤ A.upper.eval x - A.lower.eval x := fun x => sub_nonneg.mpr ((hs x).1.trans (hs x).2)
  have hg' := completeGap_weighted hL hM hML hFib hC Y S t htests hdisj _ hg0 hg hcob
  have hb : 0 ≤ MS.cplxMean K M (fun x => A.upper.eval x - A.lower.eval x) := by
    unfold MS.cplxMean
    exact div_nonneg (sum_nonneg fun _ _ => hg0 _) (by positivity)
  have hR0 : 0 ≤ R := (prod_nonneg fun q _ => by positivity).trans hR
  simp only [sub_mul] at hg'
  have hGap := (hg'.trans (mul_le_mul_of_nonneg_left hR hb)).trans
    (mul_le_mul_of_nonneg_right A.complete_gap hR0)
  have hm := (A.lower.box_complete hH hL (fun i j => (A.lower_mod i j).1)
    (fun i j => ((A.lower_mod i j).2).trans hML) (lcmOrd_pos S hS) hSL
    (periodic_xS S t) (abs_xS_le_one S t)).trans (mul_le_mul_of_nonneg_right A.lower_mass (by positivity))
  have hp := (A.upper.box_complete hH hL (fun i j => (A.upper_mod i j).1)
    (fun i j => ((A.upper_mod i j).2).trans hML) (lcmOrd_pos S hS) hSL
    (periodic_xS S t) (abs_xS_le_one S t)).trans (mul_le_mul_of_nonneg_right A.upper_mass (by positivity))
  refine ⟨fun x => ⟨mul_le_mul_of_nonneg_right (hs x).1 (xS_nonneg S t x),
    mul_le_mul_of_nonneg_right (hs x).2 (xS_nonneg S t x)⟩, hGap, hm, hp, ?_⟩
  rw [boxMean_sub, cplxMean_sub] at *
  linarith [(abs_le.mp hp).2, (abs_le.mp hm).1]

/-- Bound the removal cost in both laws by summing the same individual boxes and complete means. -/
lemma touched_sum_transfer {K H L Z : ℕ} (hH : 0 < H) (hL : 0 < L)
    (D S : Finset ℕ) (t : ℕ → ℕ) (w : ℕ → ℝ) (B C : ℝ)
    (hp : ∀ p ∈ D, p.Prime ∧ p ≠ 2 ∧ ord2 p ≤ Z ∧ ord2 p ∣ L)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2) (hSL : lcmOrd S ∣ L)
    (hMom : ∀ p ∈ D, MS.cplxMean K (lcmOrd (insert p S)) (fun x => hitI p t x * xS S t x) ≤ C * w p)
    (hW : ∑ p ∈ D, w p ≤ B) (hC : 0 ≤ C) :
    let T := fun x => ∑ p ∈ D, hitI p t x * xS S t x
    MS.cplxMean K L T ≤ C*B ∧ boxMean K H T ≤ C*B + (D.card:ℝ)*(2*(K:ℝ)*((Z * lcmOrd S : ℕ):ℝ)/H) := by
  dsimp only
  rw [cplxMean_sum, boxMean_finset_sum]
  have hsum : ∑ p ∈ D, MS.cplxMean K L (fun x => hitI p t x * xS S t x) ≤ C*B := by
    calc
      _ ≤ ∑ p ∈ D, C * w p := by
        refine sum_le_sum fun p hpd => ?_
        obtain ⟨hpr,hp2,_,hpL⟩ := hp p hpd
        have hd : lcmOrd (insert p S) ∣ L := Finset.lcm_dvd (fun q hq => by
          rcases mem_insert.mp hq with rfl | hq
          · exact hpL
          · exact (ord2_dvd_lcmOrd hq).trans hSL)
        rw [cplxMean_hit_xS_mono_mod hL p S t ⟨hpr,hp2⟩ hS hd]
        exact hMom p hpd
      _ = C * ∑ p ∈ D, w p := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hW hC
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑ p ∈ D, (MS.cplxMean K L (fun x => hitI p t x * xS S t x) +
      2*(K:ℝ)*((Z * lcmOrd S : ℕ):ℝ)/H) := by
      refine sum_le_sum fun p hpd => ?_
      obtain ⟨hpr,hp2,hpZ,hpL⟩ := hp p hpd
      have hh := (abs_le.mp (boxMean_hit_xS_le_complete_add (K := K) hH hL S t p
        (ord2_pos' hpr hp2) hpZ hS hSL hpL)).2
      linarith only [hh]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      linarith only [hsum]

lemma touched_sum_mixed {K H : ℕ} (hH : 0 < H) (D S J : Finset ℕ) (t tJ : ℕ → ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hp : ∀ p ∈ D, 0 < ord2 p)
    (h : ∀ p ∈ D, ∀ c, (MS.cellBox K H (fun _ => ord2 p) c).Nonempty →
      |MS.cellBoxMean K H (fun _ => ord2 p) c (fun x => xS S t x * xS J tJ x) -
        MS.cellBoxMean K H (fun _ => ord2 p) c (xS S t) / MS.NJ J| ≤ ε) :
    let T := fun x : Fin K → ℕ => ∑ p ∈ D, hitI p t x * xS S t x
    boxMean K H (fun x => T x * xS J tJ x) ≤ boxMean K H T / MS.NJ J + (D.card : ℝ) * ε := by
  dsimp only
  simp_rw [Finset.sum_mul, boxMean_finset_sum, Finset.sum_div]
  calc
    _ ≤ ∑ p ∈ D, (boxMean K H (fun x => hitI p t x * xS S t x) / MS.NJ J + ε) := by
      refine sum_le_sum fun p hp' => ?_
      have hh := (abs_le.mp (hit_box_mixed hH p S J t tJ (hp p hp') hε (h p hp'))).2
      linarith only [hh]
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]

end E3.HeadSandwich

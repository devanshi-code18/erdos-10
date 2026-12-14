import E3.HeadSandwichCells
import E3.HeadSandwichFibre
import E3.HUIter

/-! # Indicators, common periods, and touched-head errors -/

namespace E3.HeadSandwich

open Finset

lemma lcmOrd_dvd_lcmOrd_of_subset {P Q : Finset ℕ} (h : P ⊆ Q) : lcmOrd P ∣ lcmOrd Q :=
  Finset.lcm_dvd fun _ hp => ord2_dvd_lcmOrd (h hp)

lemma lcmOrd_le_prod (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2) :
    lcmOrd S ≤ ∏ q ∈ S, q := by
  have hp : 0 < ∏ q ∈ S, ord2 q := prod_pos (fun q hq => ord2_pos' (hS q hq).1 (hS q hq).2)
  apply (Nat.le_of_dvd hp (Finset.lcm_dvd (fun q hq => dvd_prod_of_mem ord2 hq))).trans
  apply Finset.prod_le_prod'
  intro q hq
  exact (Nat.le_of_dvd (by have := (hS q hq).1.two_le; omega)
    (E3.HU.ord2_dvd_sub_one (hS q hq).1 (hS q hq).2)).trans (Nat.sub_le _ _)

lemma cplxMean_periodic_change {K L M : ℕ} (hL : 0 < L) (hM : 0 < M) (hLM : M ∣ L)
    {f : (Fin K → ℕ) → ℝ} (hf : Periodic (fun _ : Fin K => M) f) :
    MS.cplxMean K L f = MS.cplxMean K M f := by
  rw [complete_eq_residueMean hL (fun _ => M) (fun _ => hM) (fun _ => hLM) hf,
    complete_eq_residueMean hM (fun _ => M) (fun _ => hM) (fun _ => dvd_refl _) hf]

lemma periodic_lcm_mul {K : ℕ} {M N : Fin K → ℕ} {f g : (Fin K → ℕ) → ℝ}
    (hf : Periodic M f) (hg : Periodic N g) :
    Periodic (fun j => (M j).lcm (N j)) (fun x => f x * g x) :=
  periodic_mul (periodic_dvd hf fun _ => Nat.dvd_lcm_left _ _) (periodic_dvd hg fun _ => Nat.dvd_lcm_right _ _)

lemma hitI_bound {K : ℕ} (p : ℕ) (t : ℕ → ℕ) (x : Fin K → ℕ) : |hitI p t x| ≤ 1 := by
  rw [abs_of_nonneg (hitI_nonneg p t x)]
  exact hitI_le_one p t x

lemma mul_bounded {Ω : Type*} {f g : Ω → ℝ} (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    ∀ x, |f x * g x| ≤ 1 := by
  intro x
  rw [abs_mul]
  simpa using mul_le_mul (hf x) (hg x) (abs_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))

lemma boxMean_finset_sum {K E : ℕ} {ι : Type*} (S : Finset ι) (f : ι → (Fin K → ℕ) → ℝ) :
    boxMean K E (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, boxMean K E (f i) := by
  unfold boxMean
  rw [Finset.sum_comm, Finset.sum_div]

lemma cplxMean_sum {K M : ℕ} {ι : Type*} (S : Finset ι) (f : ι → (Fin K → ℕ) → ℝ) :
    MS.cplxMean K M (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, MS.cplxMean K M (f i) := by
  rw [← boxMean_eq_cplxMean]
  simp_rw [boxMean_finset_sum, boxMean_eq_cplxMean]

lemma head_delete_bound {K : ℕ} (P D : Finset ℕ) (hD : D ⊆ P) (S : Finset ℕ)
    (t : ℕ → ℕ) (x : Fin K → ℕ) :
    avoidI P t x * xS S t x ≤ avoidI (P \ D) t x * xS S t x ∧
    avoidI (P \ D) t x * xS S t x - avoidI P t x * xS S t x ≤
      ∑ p ∈ D, hitI p t x * xS S t x := by
  classical
  have hx := xS_nonneg S t x
  refine ⟨mul_le_mul_of_nonneg_right (avoidI_anti sdiff_subset t x) hx, ?_⟩
  have he : avoidI P t x = avoidI (P \ D) t x * avoidI D t x := by
    unfold avoidI
    exact (Finset.prod_sdiff hD).symm
  have hnn : 0 ≤ 1 - avoidI D t x := sub_nonneg.mpr (avoidI_le_one D t x)
  have hb := avoidI_ge D t x
  simp only [← Finset.sum_mul, he]
  calc
    _ = (avoidI (P \ D) t x * (1 - avoidI D t x)) * xS S t x := by ring
    _ ≤ (1 - avoidI D t x) * xS S t x := by
      apply mul_le_mul_of_nonneg_right _ hx
      simpa using mul_le_mul_of_nonneg_right (avoidI_le_one (P \ D) t x) hnn
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hx

lemma cplxMean_hit_xS_mono_mod {K L : ℕ} (hL : 0 < L) (p : ℕ) (S : Finset ℕ) (t : ℕ → ℕ)
    (hp : p.Prime ∧ p ≠ 2) (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2) (hSL : lcmOrd (insert p S) ∣ L) :
    MS.cplxMean K L (fun x => hitI p t x * xS S t x) =
      MS.cplxMean K (lcmOrd (insert p S)) (fun x => hitI p t x * xS S t x) := by
  apply cplxMean_periodic_change hL (lcmOrd_pos _ _) hSL
  · exact periodic_mul (periodic_hitI (ord2_dvd_lcmOrd (mem_insert_self p S)) t)
      (periodic_dvd (periodic_xS S t) (fun _ => lcmOrd_dvd_lcmOrd_of_subset (subset_insert _ _)))
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hp
    · exact hS q hq

lemma boxMean_hit_xS_le_complete_add {K H L Z : ℕ} (hH : 0 < H) (hL : 0 < L)
    (S : Finset ℕ) (t : ℕ → ℕ) (p : ℕ) (hp0 : 0 < ord2 p) (hpZ : ord2 p ≤ Z)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2) (hSL : lcmOrd S ∣ L) (hpL : ord2 p ∣ L) :
    |boxMean K H (fun x => hitI p t x * xS S t x) - MS.cplxMean K L (fun x => hitI p t x * xS S t x)|
      ≤ 2 * (K : ℝ) * ((Z * lcmOrd S : ℕ) : ℝ) / H := by
  let d := (ord2 p).lcm (lcmOrd S)
  have hd : 0 < d := Nat.lcm_pos hp0 (lcmOrd_pos S hS)
  have hdiv : d ∣ L := Nat.lcm_dvd hpL hSL
  have hle : d ≤ Z * lcmOrd S :=
    (Nat.le_of_dvd (Nat.mul_pos hp0 (lcmOrd_pos S hS)) (Nat.lcm_dvd_mul _ _)).trans
      (Nat.mul_le_mul_right _ hpZ)
  exact box_complete_abs hH hL (fun _ => d) (fun _ => hd) (fun _ => hle) (fun _ => hdiv)
    (periodic_lcm_mul (periodic_hitI (dvd_refl (ord2 p)) t) (periodic_xS S t))
    (mul_bounded (hitI_bound p t) (abs_xS_le_one S t))

lemma xS_raw_box {K H : ℕ} (hH : 0 < H) (S : Finset ℕ) (t : ℕ → ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2) :
    |boxMean K H (xS S t) - MS.cplxMean K (lcmOrd S) (xS S t)| ≤
      2 * (K : ℝ) * (lcmOrd S : ℝ) / H := by
  have hL := lcmOrd_pos S hS
  exact box_complete_abs hH hL (fun _ => lcmOrd S) (fun _ => hL) (fun _ => le_rfl)
    (fun _ => dvd_refl _) (periodic_xS S t) (abs_xS_le_one S t)

lemma lcmOrd_coblock_of_untouched (P : Finset ℕ) (M : ℕ) (hM : 0 < M) (I : Finset ℕ)
    (hP : lcmOrd P ∣ M) (hI : ∀ p ∈ P, ¬ Touches I p) : lcmOrd P ∣ coblockOf M I := by
  refine Finset.lcm_dvd fun p hp => dvd_coblock_of_disjoint _ M hM.ne'
    ((ord2_dvd_lcmOrd hp).trans hP) I (fun ℓ hℓ hd => hI p hp ⟨ℓ,hℓ,hd⟩)

lemma completeGap_weighted {K M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hNM : N ∣ M)
    {γ C : ℝ} (hFib : FibreHitUpperAt γ K C) (hC : 0 ≤ C)
    (Y : ℝ) (S : Finset ℕ) (t : ℕ → ℕ)
    (htests : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ord2 q ∣ M ∧ (q : ℝ)^γ ≤ roughPart Y (ord2 q))
    (hdisj : ∀ q ∈ S, ∀ p ∈ S, p ≠ q → Disjoint (Ival Y q) (Ival Y p))
    (f : (Fin K → ℕ) → ℝ) (hpos : ∀ x, 0 ≤ f x) (hf : Periodic (fun _ : Fin K => N) f)
    (hf' : N ∣ coblockOf M (S.biUnion (Ival Y))) :
    MS.cplxMean K M (fun x => f x * xS S t x) ≤
      MS.cplxMean K N f * ∏ q ∈ S, (1 / (q : ℝ) + C / (q : ℝ)^2) := by
  letI : NeZero M := ⟨hM.ne'⟩
  have h := completeMean_mul_prod_hitInd_le_Ival hFib hC Y S t
    (M := M) htests hdisj (fun a : Cplx K M => f fun j => (a j).val)
    (fun a => hpos _) (fun a b hab => periodic_dvd hf (fun _ => hf') _ _ (funext hab))
  have he : MS.cplxMean K M f = MS.cplxMean K N f := cplxMean_periodic_change hM hN hNM hf
  rw [← he]
  let e : (Fin K → Fin M) ≃ Cplx K M := Equiv.piCongrRight (fun _ => (ZMod.finEquiv M).toEquiv)
  have hU (g : (Fin K → ℕ) → ℝ) : MS.cplxMean K M g = completeMean (fun a : Cplx K M => g fun j => (a j).val) := by
    unfold MS.cplxMean completeMean
    congr 1
    refine Fintype.sum_equiv e _ _ (fun a => ?_)
    congr 1
    funext j
    exact (finEquiv_val M (a j)).symm
  rw [hU, hU]
  simpa only [hitInd, hitC, xS, hitI, hit] using h

theorem prod_fibre_cost_le {a C Z : ℝ} {H : ℕ} (hH : 1 ≤ (H : ℝ)) (hZ : Real.log H ≤ Z) (hZ0 : 0 < Z)
    (ha : a ≤ 1) (hC : 0 ≤ C) (S : Finset ℕ) (hq : ∀ q ∈ S, (2 : ℝ) ≤ q ∧ Z ≤ (q : ℝ))
    (hprod : ∏ q ∈ S, (q : ℝ) ≤ (H : ℝ)^a) :
    ∏ q ∈ S, (1 / (q : ℝ) + C / (q : ℝ)^2) ≤ Real.exp (C / Real.log 2) * MS.pS S := by
  have hHl : 0 ≤ Real.log H := Real.log_nonneg hH
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc1 : (2 : ℝ)^S.card ≤ ∏ q ∈ S, (q : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun q hq' => (hq q hq').1)
  have hc2 := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ S.card) (hc1.trans hprod)
  rw [Real.log_pow, Real.log_rpow (by linarith : (0 : ℝ) < H)] at hc2
  have hc3 : (S.card : ℝ) * Real.log 2 ≤ Z := by
    exact hc2.trans ((mul_le_of_le_one_left hHl ha).trans hZ)
  have hc4 : (S.card : ℝ) * (C / Z) ≤ C / Real.log 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hZ0 hl2]
    nlinarith [mul_le_mul_of_nonneg_right hc3 hC]
  have he : (∏ q ∈ S, (1 / (q : ℝ) + C/(q:ℝ)^2)) = MS.pS S * ∏ q ∈ S, (1 + C/(q:ℝ)) := by
    unfold MS.pS
    rw [← Finset.prod_mul_distrib]
    refine prod_congr rfl fun q hq' => ?_
    have hq0 : (q : ℝ) ≠ 0 := by linarith [(hq q hq').1]
    field_simp <;> ring
  rw [he, mul_comm]
  have hS : 0 ≤ MS.pS S := Finset.prod_nonneg fun _ _ => by positivity
  apply mul_le_mul_of_nonneg_right _ hS
  calc
    _ ≤ ∏ q ∈ S, Real.exp (C/(q:ℝ)) := Finset.prod_le_prod₀ (fun q _ => by positivity)
      (fun q _ => by simpa [add_comm] using (Real.add_one_le_exp (C/(q:ℝ))))
    _ = Real.exp (∑ q ∈ S, C/(q:ℝ)) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ ∑ _q ∈ S, C/Z := sum_le_sum fun q hq' =>
          div_le_div_of_nonneg_left hC hZ0 (hq q hq').2
        _ = _ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := hc4

end E3.HeadSandwich

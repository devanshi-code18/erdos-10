import E3.HeadSandwichAsymptotic
import E3.HeadSandwichEstimates
import E3.HeadSandwichTouch
import E3.HeadBT

/-! # Head insertion in the ordinary and mixed box laws -/

namespace E3.HeadSandwich

open Finset

/-- Asymptotic bookkeeping, stated here to separate the exact finite estimates from the
choice of a sufficiently large lower threshold on the box length. -/
structure HeadScalesAt (K H r Z : ℕ) (c a A₁ θ B : ℝ) : Prop where
  hH : 0 < H
  hlog : 1 ≤ Real.log H
  hlogZ : 1 ≤ Real.log Z
  invZ : 1 / (Z : ℝ) ≤ 2 / MS.Z1 c H
  log_le_Z1 : Real.log H ≤ MS.Z1 c H
  small_period : B ≤ (H : ℝ)^θ
  small_transport : 20 * ((K : ℝ) + 1) * B^2 * (H : ℝ)^a / H ≤ MS.addErr a H
  small_mixed : (B + ((Z : ℝ)+1)^2) * (H : ℝ)^(-((r : ℝ)+3)) * (A₁*(H:ℝ))^r ≤ MS.addErr a H / 10

private lemma head_poly_dominates {Z : ℕ} {C : ℝ} (hZ : 1 ≤ Real.log Z) (hC : 5 ≤ C) :
    (1 : ℝ) ≤ Real.exp (C * Real.log Z ^ 3) ∧
    (Z : ℝ) ≤ Real.exp (C * Real.log Z ^ 3) ∧
    (Z : ℝ) * ((Z : ℝ)+1)^2 ≤ Real.exp (C * Real.log Z ^ 3) := by
  have hZ0 : 0 < Z := by
    by_contra! h
    have e : Z = 0 := by omega
    norm_num [e] at hZ
  have hZr : (0 : ℝ) < Z := by exact_mod_cast hZ0
  have hZ2n : 2 ≤ Z := by
    by_contra! h
    have e : Z = 1 := by omega
    norm_num [e] at hZ
  have hZ2 : (2 : ℝ) ≤ Z := by exact_mod_cast hZ2n
  have h1 : 1 ≤ (Z : ℝ) := by linarith
  have hl : 0 ≤ Real.log Z := by linarith
  have hp : 5 * Real.log Z ≤ C * Real.log Z ^ 3 := by
    have h₁ : 1 ≤ Real.log Z ^ 2 := by nlinarith
    have h₂ : 5 ≤ C * Real.log Z ^ 2 := hC.trans (le_mul_of_one_le_right (by linarith) h₁)
    nlinarith only [mul_le_mul_of_nonneg_right h₂ hl]
  have hb : (Z:ℝ)^5 ≤ Real.exp (C * Real.log Z ^ 3) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hZr]
    exact Real.exp_le_exp.mpr (by norm_num; nlinarith only [hp])
  have hz := pow_le_pow_right₀ h1 (show (1:ℕ) ≤ 5 by decide)
  rw [pow_one] at hz
  refine ⟨h1.trans (hz.trans hb), hz.trans hb, ?_⟩
  refine le_trans ?_ hb
  have h : (Z : ℝ)+1 ≤ (Z : ℝ)^2 := by nlinarith
  calc
    _ ≤ (Z : ℝ) * ((Z : ℝ)^2)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) hZr.le
    _ = _ := by ring

private lemma budget_transport {K H Z D e : ℕ} {a B : ℝ} (hH : 0 < H) (hB : 1 ≤ B)
    (hD : (D : ℝ) ≤ B) (hZ : (Z : ℝ)*((Z : ℝ)+1)^2 ≤ B) (he : (e : ℝ) ≤ (H : ℝ)^a)
    (hs : 20*((K:ℝ)+1)*B^2*(H:ℝ)^a/H ≤ MS.addErr a H) :
    B * (2*(K:ℝ)*((D*e:ℕ):ℝ)/H) ≤ MS.addErr a H / 10 ∧
    ((Z : ℝ)+1)^2 * (2*(K:ℝ)*((Z*e:ℕ):ℝ)/H) ≤ MS.addErr a H / 10 ∧
    2*(K:ℝ)*(e:ℝ)/H ≤ MS.addErr a H / 10 := by
  have hB0 : 0 ≤ B := by linarith
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hre : (0 : ℝ) ≤ (H : ℝ)^a := by positivity
  have hK : (0 : ℝ) ≤ K := by positivity
  have hBD : B*(D:ℝ) ≤ B^2 := by nlinarith only [mul_le_mul_of_nonneg_left hD hB0]
  have hBZ : ((Z:ℝ)+1)^2*(Z:ℝ) ≤ B^2 := by
    rw [mul_comm]
    exact hZ.trans (by nlinarith only [mul_le_mul_of_nonneg_left hB hB0, hB])
  have hB1 : (1:ℝ) ≤ B^2 := by nlinarith
  have herr : 2*((K:ℝ)+1)*B^2*(H:ℝ)^a/H ≤ MS.addErr a H / 10 := by
    calc
      _ = (20*((K:ℝ)+1)*B^2*(H:ℝ)^a/H)/10 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hs (by norm_num)
  have hlarge (w : ℝ) (hw0 : 0 ≤ w) (hw : w ≤ B^2) :
      2*(K:ℝ)*w*(e:ℝ)/H ≤ MS.addErr a H / 10 := by
    refine le_trans ?_ herr
    apply div_le_div_of_nonneg_right _ hHR.le
    gcongr
    linarith
  refine ⟨?_, ?_, ?_⟩
  · calc _ = 2*(K:ℝ)*(B*(D:ℝ))*(e:ℝ)/H := by push_cast; ring
         _ ≤ _ := hlarge _ (by positivity) hBD
  · calc _ = 2*(K:ℝ)*(((Z:ℝ)+1)^2*(Z:ℝ))*(e:ℝ)/H := by push_cast; ring
         _ ≤ _ := hlarge _ (by positivity) hBZ
  · simpa using hlarge 1 (by norm_num) hB1

open Classical in
/-- The three estimates of `MS.HeadBox` at one sufficiently large box size. -/
theorem headBox_at {K H r Z : ℕ} {c a b η ω A₁ θ C_B C_F C_M C_T : ℝ}
    (ha : a < 1/2) (hb : 2 < b) (hA₁ : 1 ≤ A₁) (hCB : 5 ≤ C_B)
    (hCF : 0 ≤ C_F) (hCM : 0 ≤ C_M) (hCT : 0 ≤ C_T)
    (hFib : FibreHitUpperAt (1/(2*b)) K C_F)
    (hsc : HeadScalesAt K H r Z c a A₁ θ (Real.exp (C_B * Real.log Z^3)))
    (hHead : ∀ (P : Finset ℕ) (t : ℕ → ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ ord2 p ≤ Z) →
      ∃ D : ℕ, (D : ℝ) ≤ Real.exp (C_B * Real.log Z^3) ∧ Nonempty
        (HeadBracket K (lcmOrd P) P t D (Real.exp (C_B * Real.log Z^3)) (4/Z)))
    (P₀ Q : Finset ℕ) (t tJ : ℕ → ℕ) (hP₀ : ∀ p ∈ P₀, MS.IsHead c H p)
    (hPZ : ∀ p ∈ P₀, ord2 p ≤ Z) (hQ : ∀ q ∈ Q, MS.IsMid c η b H q)
    (hMom : ∀ S, MS.IndSupp H Q S → MS.LevelOK a η ω H S → ∀ p ∈ P₀,
      MS.cplxMean K (lcmOrd (insert p S)) (fun x => hitI p t x * xS S t x) ≤
        C_M * MS.pS S * MS.touchedHeadWeight b p)
    (hTouch : ∀ S ⊆ Q, ∑ p ∈ P₀.filter (Touches (S.biUnion (Ival (MS.Ycut H)))), MS.touchedHeadWeight b p ≤
      C_T * (S.card : ℝ) * MS.Delta H)
    (hMix : ∀ S ⊆ Q, MS.LevelOK a η ω H S → ∀ J, J.card ≤ r → (∀ p ∈ J, MS.IsTail η A₁ H p) →
      ∀ (Mv bv : Fin K → ℕ), (∀ j, 1 ≤ Mv j ∧ (Mv j : ℝ) ≤ (H : ℝ)^θ) →
      (MS.cellBox K H Mv bv).Nonempty →
      |MS.cellBoxMean K H Mv bv (fun x => xS S t x * xS J tJ x) -
        MS.cellBoxMean K H Mv bv (xS S t) / MS.NJ J| ≤ (H : ℝ)^(-((r:ℝ)+3))) :
    let C := 8 * Real.exp (C_F / Real.log 2) + C_M * C_T
    let cost := fun S : Finset ℕ => C * MS.pS S * (Real.log H ^ (-8 : ℝ) + S.card * MS.Delta H + 1 / MS.Z1 c H) + MS.addErr a H
    (∀ S, MS.IndSupp H Q S → MS.LevelOK a η ω H S →
      |boxMean K H (fun x => avoidI P₀ t x * xS S t x) -
        MS.cplxMean K (lcmOrd (P₀ ∪ S)) (fun x => avoidI P₀ t x * xS S t x)| ≤ cost S) ∧
    (∀ S, MS.IndSupp H Q S → MS.LevelOK a η ω H S → ∀ J, J.card ≤ r → (∀ p ∈ J, MS.IsTail η A₁ H p) →
      |boxMean K H (fun x => avoidI P₀ t x * xS S t x * xS J tJ x) -
        boxMean K H (fun x => avoidI P₀ t x * xS S t x) / MS.NJ J| ≤ cost S / MS.NJ J) ∧
    (∀ S ⊆ Q, (∏ q ∈ S, (q : ℝ)) ≤ (H : ℝ)^a →
      |boxMean K H (xS S t) - MS.cplxMean K (lcmOrd S) (xS S t)| ≤ MS.addErr a H) := by
  classical
  let B := Real.exp (C_B * Real.log Z^3)
  let C := 8 * Real.exp (C_F / Real.log 2) + C_M * C_T
  let cost := fun S : Finset ℕ => C * MS.pS S * (Real.log H ^ (-8 : ℝ) + S.card * MS.Delta H + 1 / MS.Z1 c H) + MS.addErr a H
  let τ := MS.addErr a H / 10
  let ξ := (H : ℝ)^(-((r:ℝ)+3))
  have hτ : 0 ≤ τ := by unfold τ MS.addErr; positivity
  have hξ : 0 ≤ ξ := by positivity
  have hH1N : 1 ≤ H := hsc.hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH1N
  obtain ⟨hB, hZB, hZbig⟩ := head_poly_dominates hsc.hlogZ hCB
  have hZ1 : 1 ≤ (Z:ℝ) := by
    have h : 0 < Z := by
      by_contra! ho
      have e : Z = 0 := by omega
      have hh := hsc.hlogZ
      norm_num [e] at hh
    exact_mod_cast (show 1 ≤ Z from h)
  have hCard (P : Finset ℕ) (h : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ ord2 p ≤ Z) : P.card ≤ (Z+1)^2 := by
    have hh := card_ord_le_le P (fun p hp => ⟨(h p hp).1,(h p hp).2.1⟩) Z
    rwa [Finset.filter_true_of_mem (fun p hp => (h p hp).2.2)] at hh
  have hΔ : 0 ≤ MS.Delta H := by
    have hh : 0 ≤ Real.log H := le_trans zero_le_one hsc.hlog
    have hhh := Real.log_nonneg hsc.hlog
    unfold MS.Delta MS.Ycut
    positivity
  have both (S : Finset ℕ) (hSInd : MS.IndSupp H Q S) (hSLvl : MS.LevelOK a η ω H S) :
      (|boxMean K H (fun x => avoidI P₀ t x * xS S t x) -
        MS.cplxMean K (lcmOrd (P₀ ∪ S)) (fun x => avoidI P₀ t x * xS S t x)| ≤ cost S) ∧
      (∀ J, J.card ≤ r → (∀ p ∈ J, MS.IsTail η A₁ H p) →
        |boxMean K H (fun x => avoidI P₀ t x * xS S t x * xS J tJ x) -
          boxMean K H (fun x => avoidI P₀ t x * xS S t x) / MS.NJ J| ≤ cost S / MS.NJ J) := by
    let I := S.biUnion (Ival (MS.Ycut H))
    let T := P₀.filter (Touches I)
    let P := P₀ \ T
    let L := lcmOrd (P₀ ∪ S)
    let M := lcmOrd P
    let R := Real.exp (C_F / Real.log 2) * MS.pS S
    let gap := 8 * R * (1 / MS.Z1 c H)
    let loss := C_M * MS.pS S * (C_T * (S.card : ℝ) * MS.Delta H)
    have hT : T ⊆ P₀ := filter_subset _ _
    have hP : P ⊆ P₀ := sdiff_subset
    have hP' (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ ord2 p ≤ Z :=
      ⟨(hP₀ p (hP hp)).1,(hP₀ p (hP hp)).2.1,hPZ p (hP hp)⟩
    have hS (q : ℕ) (hq : q ∈ S) : q.Prime ∧ q ≠ 2 :=
      ⟨(hQ q (hSInd.1 hq)).1,(hQ q (hSInd.1 hq)).2.1⟩
    have hL : 0 < L := lcmOrd_pos _ (fun p hp => (mem_union.mp hp).elim
      (fun hp => ⟨(hP₀ p hp).1,(hP₀ p hp).2.1⟩) (hS p))
    have hM : 0 < M := lcmOrd_pos _ (fun p hp => ⟨(hP' p hp).1,(hP' p hp).2.1⟩)
    have hML : M ∣ L := lcmOrd_dvd_lcmOrd_of_subset (fun p hp => mem_union_left _ (hP hp))
    have hSL : lcmOrd S ∣ L := lcmOrd_dvd_lcmOrd_of_subset (fun p hp => mem_union_right _ hp)
    have he : (lcmOrd S : ℝ) ≤ (H:ℝ)^a := by
      have h : (lcmOrd S : ℝ) ≤ ((∏ q ∈ S, q : ℕ) : ℝ) := by exact_mod_cast lcmOrd_le_prod S hS
      push_cast at h
      exact h.trans hSLvl.1
    have htest (q : ℕ) (hq : q ∈ S) : q.Prime ∧ q ≠ 2 ∧ ord2 q ∣ L ∧
        (q:ℝ)^(1/(2*b)) ≤ roughPart (MS.Ycut H) (ord2 q) :=
      ⟨(hS q hq).1,(hS q hq).2,(ord2_dvd_lcmOrd hq).trans hSL,
        good_rough_ge (by linarith) (hQ q (hSInd.1 hq)) (hSInd.2.1 q hq)⟩
    have hdisj (q : ℕ) (hq : q ∈ S) (p : ℕ) (hp : p ∈ S) (hpq : p ≠ q) :
        Disjoint (Ival (MS.Ycut H) q) (Ival (MS.Ycut H) p) := by
      by_contra! hc
      exact hSInd.2.2 q hq p hp ⟨Ne.symm hpq,hc⟩
    have hcob : M ∣ coblockOf L I := by
      refine lcmOrd_coblock_of_untouched P L hL I hML ?_
      intro p hp hhit
      exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hP hp,hhit⟩)
    have hR : (∏ q ∈ S, (1/(q:ℝ)+C_F/(q:ℝ)^2)) ≤ R := by
      refine prod_fibre_cost_le hH1 hsc.log_le_Z1 (Real.exp_pos _) (by linarith) hCF S ?_ hSLvl.1
      intro q hq
      have hq' := hQ q (hSInd.1 hq)
      have hd : ord2 q ≤ q := (Nat.le_of_dvd (by have := hq'.1.two_le; omega)
        (E3.HU.ord2_dvd_sub_one hq'.1 hq'.2.1)).trans (Nat.sub_le _ _)
      have hle : (ord2 q : ℝ) ≤ q := by exact_mod_cast hd
      exact ⟨by exact_mod_cast hq'.1.two_le, hq'.2.2.1.le.trans hle⟩
    have hps : 0 ≤ MS.pS S := Finset.prod_nonneg fun _ _ => by positivity
    have hR0 : 0 ≤ R := by positivity
    have hgap : (4/(Z:ℝ))*R ≤ gap := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsc.invZ (by norm_num : (0:ℝ) ≤ 4)) hR0
      unfold gap
      convert h using 1 <;> ring
    have hCp : 0 ≤ C_M * MS.pS S := by positivity
    have hC₁ : 0 ≤ 8 * Real.exp (C_F / Real.log 2) := by positivity
    have hC₂ : 0 ≤ C_M * C_T := by positivity
    have hC : 0 ≤ C := by positivity
    have hweight : gap + loss + 5*τ ≤ cost S := by
      have hL8 : 0 ≤ Real.log H ^ (-8 : ℝ) := by positivity
      have hDZ : 0 ≤ (S.card : ℝ) * MS.Delta H := by positivity
      have h1Z : 0 ≤ 1/MS.Z1 c H := by unfold MS.Z1; positivity
      have ht : 5 * τ ≤ MS.addErr a H := by
        dsimp [τ]
        have hpos : 0 ≤ MS.addErr a H := by unfold MS.addErr; positivity
        linarith only [hpos]
      have heq : cost S = gap + loss + MS.addErr a H +
          C * MS.pS S * Real.log H ^ (-8 : ℝ) +
          (8 * Real.exp (C_F / Real.log 2)) * MS.pS S * ((S.card : ℝ) * MS.Delta H) +
          (C_M * C_T) * MS.pS S * (1 / MS.Z1 c H) := by
        dsimp only [cost, C, gap, R, loss]
        ring
      rw [heq]
      linarith only [ht, mul_nonneg (mul_nonneg hC hps) hL8,
        mul_nonneg (mul_nonneg hC₁ hps) hDZ, mul_nonneg (mul_nonneg hC₂ hps) h1Z]
    obtain ⟨D, hD, ⟨F⟩⟩ := hHead P t hP'
    obtain ⟨hτ₁,hτ₂,_⟩ := budget_transport hsc.hH hB hD hZbig he hsc.small_transport
    obtain ⟨hbr,hgapU,hm,hp,hgapB⟩ := insert_untouched hsc.hH hL hM hML P S t (MS.Ycut H) hFib hCF
      htest hdisj hcob hSL hR (by positivity : 0 ≤ (4:ℝ)/Z) F
    have hT' (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 ∧ ord2 p ≤ Z ∧ ord2 p ∣ L :=
      ⟨(hP₀ p (hT hp)).1, (hP₀ p (hT hp)).2.1,hPZ p (hT hp),ord2_dvd_lcmOrd (mem_union_left _ (hT hp))⟩
    have hcT : (T.card : ℝ) ≤ ((Z : ℝ)+1)^2 := by
      exact_mod_cast (card_le_card hT).trans (hCard P₀ (fun p hp => ⟨(hP₀ p hp).1,(hP₀ p hp).2.1,hPZ p hp⟩))
    have hBT := touched_sum_transfer (K := K) hsc.hH hL T S t (MS.touchedHeadWeight b)
      (C_T * (S.card : ℝ) * MS.Delta H) (C_M * MS.pS S) hT' hS hSL
      (fun p hp => hMom S hSInd hSLvl p (hT hp)) (hTouch S hSInd.1) hCp
    let X := fun x : Fin K → ℕ => xS S t x
    let G := fun x => avoidI P₀ t x * X x
    let G₀ := fun x => avoidI P t x * X x
    let m := fun x => F.lower.eval x * X x
    let p := fun x => F.upper.eval x * X x
    let Tcost := fun x : Fin K → ℕ => ∑ p ∈ T, hitI p t x * X x
    have hDel (x : Fin K → ℕ) := head_delete_bound P₀ T hT S t x
    have hbox : boxMean K H Tcost ≤ loss + τ := by
      have ht : (T.card : ℝ) * (2*(K:ℝ)*((Z*lcmOrd S:ℕ):ℝ)/H) ≤ τ :=
        (mul_le_mul_of_nonneg_right hcT (by positivity)).trans hτ₂
      exact hBT.2.trans (add_le_add_right ht loss)
    have hcomp : MS.cplxMean K L Tcost ≤ loss + τ := hBT.1.trans (le_add_of_nonneg_right hτ)
    refine ⟨?_, ?_⟩
    · have h := bracket_transfer (K := K) (E := H) (M := L) G G₀ m p Tcost gap τ (loss+τ)
        (fun x => (hDel x).1) (fun x => (hDel x).2) hbr (hgapU.trans hgap)
        (hm.trans hτ₁) (hp.trans hτ₁) hbox hcomp
      exact h.trans (by linarith only [hweight, hτ])
    · intro J hJc hJ
      obtain ⟨hnj,hnj'⟩ := tailNJ_le hH1 hA₁ J hJc hJ
      have hεB ξ' (hξ' : 0 ≤ ξ') (hξ'' : ξ' ≤ B + ((Z : ℝ)+1)^2) : ξ' * ξ * MS.NJ J ≤ τ := by
        have h := mul_le_mul (mul_le_mul_of_nonneg_right hξ'' hξ) hnj' (by positivity) (by positivity)
        exact h.trans hsc.small_mixed
      have hbt : (T.card : ℝ)*ξ ≤ τ / MS.NJ J := (le_div_iff₀ hnj).2
        (hεB (T.card : ℝ) (by positivity) (by linarith only [hcT, show 1 ≤ B from hB]))
      have hbp : B*ξ ≤ τ / MS.NJ J := (le_div_iff₀ hnj).2
        (hεB B (by positivity) (by nlinarith only [sq_nonneg ((Z:ℝ)+1)]))
      have hTmix := touched_sum_mixed hsc.hH T S J t tJ ξ hξ
        (fun p hp => ord2_pos' (hT' p hp).1 (hT' p hp).2.1) (fun p hp bv hn =>
        hMix S hSInd.1 hSLvl J hJc hJ _ bv
          (fun _ => ⟨ord2_pos' (hT' p hp).1 (hT' p hp).2.1,
            (show (ord2 p:ℝ) ≤ Z by exact_mod_cast (hT' p hp).2.2.1).trans (hZB.trans hsc.small_period)⟩) hn)
      have hTm : boxMean K H (fun x => Tcost x * xS J tJ x) ≤ (loss+2*τ)/MS.NJ J := by
        change boxMean K H (fun x => Tcost x * xS J tJ x) ≤ boxMean K H Tcost / MS.NJ J + (T.card : ℝ) * ξ at hTmix
        rw [add_div]
        have hb := div_le_div_of_nonneg_right hbox hnj.le
        rw [add_div] at hb
        have he : (2*τ)/MS.NJ J = 2*(τ/MS.NJ J) := by ring
        rw [he]
        linarith only [hTmix, hb, hbt]
      have cell_budget (W : CellPolynomial K) (hWm : ∀ i j, W.modulus i j ≤ D) (hwMass : W.mass ≤ B) :
          |boxMean K H (fun x => W.eval x * X x * xS J tJ x) - boxMean K H (fun x => W.eval x * X x) / MS.NJ J|
            ≤ τ / MS.NJ J := by
        have ht := W.box_mixed hsc.hH X (xS J tJ) (MS.NJ J) ξ hξ (fun i bv _ hn =>
          hMix S hSInd.1 hSLvl J hJc hJ (W.modulus i) bv (fun j => ⟨W.modulus_pos i j,
            (show (W.modulus i j:ℝ) ≤ D by exact_mod_cast hWm i j).trans (hD.trans hsc.small_period)⟩) hn)
        simpa only [mul_assoc] using ht.trans ((mul_le_mul_of_nonneg_right hwMass hξ).trans hbp)
      have h := bracket_mixed (K := K) (E := H) G G₀ m p Tcost (xS J tJ) (MS.NJ J) (gap+2*τ)
        (loss+τ) (loss+2*τ) (τ/MS.NJ J) hnj (xS_nonneg J tJ)
        (fun x => (hDel x).1) (fun x => (hDel x).2) hbr
        (hgapB.trans (add_le_add hgap (mul_le_mul_of_nonneg_left hτ₁ (by norm_num))))
        (cell_budget F.lower (fun i j => (F.lower_mod i j).1) F.lower_mass)
        (cell_budget F.upper (fun i j => (F.upper_mod i j).1) F.upper_mass) hbox hTm
      refine h.trans ?_
      rw [max_eq_right (by linarith only [hτ] : loss+τ ≤ loss+2*τ), ← add_div]
      exact div_le_div_of_nonneg_right (by convert hweight using 1 <;> ring) hnj.le
  refine ⟨fun S hS hl => (both S hS hl).1,fun S hS hl => (both S hS hl).2, ?_⟩
  intro S hS hl
  have hS' (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 := ⟨(hQ p (hS hp)).1,(hQ p (hS hp)).2.1⟩
  have he : (lcmOrd S : ℝ) ≤ (H:ℝ)^a := by
    have h : (lcmOrd S : ℝ) ≤ ((∏ q ∈ S, q : ℕ) : ℝ) := by exact_mod_cast lcmOrd_le_prod S hS'
    push_cast at h
    exact h.trans hl
  have hT := (budget_transport hsc.hH hB hZB hZbig he hsc.small_transport).2.2
  have hτ' : τ ≤ MS.addErr a H := by dsimp [τ]; exact div_le_self (by unfold MS.addErr; positivity) (by norm_num)
  exact (xS_raw_box hsc.hH S t hS').trans (hT.trans hτ')

end E3.HeadSandwich

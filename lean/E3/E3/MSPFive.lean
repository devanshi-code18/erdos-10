import E3.MSPHead
import E3.MSPTouch

/-!
# Theorem 10.31 (MS♮), piece P_c: equation (5) and `CompleteMoments`

Conditional on the residues outside the blocks `I(S)`, the hits of an independent prefix `S` are
independent with probabilities `1/q + O(q^{-2})` (`iter_count`). Deleting the head tests that
touch `I(S)` changes the means by at most the touched-head weights (`touch_sum`,
`hit_touch_sum`, from Brun–Titchmarsh) together with equation (4) (`part_head`).
-/

namespace E3

namespace MSP

open Finset Real E3.MS

/-- The head survival probability as a count at a refined modulus. -/
lemma headProb_eq_count (K : ℕ) (P₀ : Finset ℕ) (t : ℕ → ℕ) (hP : ∀ p ∈ P₀, p.Prime ∧ p ≠ 2)
    (M : ℕ) (hM : 0 < M) (hdvd : lcmOrd P₀ ∣ M) :
    headProb K P₀ t = (((box K M).filter (fun x => ∀ p ∈ P₀, ¬ hit p t x)).card : ℝ) / (M : ℝ) ^ K := by
  classical
  have hL := lcmOrd_pos P₀ hP
  rw [count_refine K (lcmOrd P₀) M hL hdvd hM _ (by
    intro x y h
    exact forall₂_congr (fun p hp => not_congr (depMod_hit p (lcmOrd P₀) t (Finset.dvd_lcm hp) x y h)))]
  unfold headProb completeAvoid
  congr 1
  have h := sum_fin_eq_box K (lcmOrd P₀) hL (fun x => if (∀ p ∈ P₀, ¬ hit p t x) then (1 : ℝ) else 0)
  rw [sum_box_ite] at h
  rw [← h, Finset.sum_boole]
  simp [hit]

lemma count_le_total (K M : ℕ) (P : (Fin K → ℕ) → Prop) [DecidablePred P] :
    (((box K M).filter P).card : ℝ) ≤ (M : ℝ) ^ K := by
  have h : ((box K M).filter P).card ≤ (box K M).card := card_filter_le _ _
  have hb : (box K M).card = M ^ K := by simp [box, Fintype.card_piFinset]
  rw [hb] at h
  exact_mod_cast h

/-- `1/Z₁ ≤ Δ` and `1 ≤ log H` for large `H`. -/
lemma Z1_inv_le_Delta (c' : ℝ) (hc : 0 < c') :
    ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H → 1 / Z1 c' H ≤ Delta H := by
  obtain ⟨H₁, hH₁⟩ := log_pow_le_Z1 c' 1 19 hc one_pos
  refine ⟨max H₁ 16, fun H hH => ?_⟩
  have hH16 : (16 : ℝ) ≤ H := le_trans (le_max_right _ _) hH
  have hH0 : (0 : ℝ) < H := by linarith
  have hlog : 1 ≤ Real.log H := by
    rw [Real.le_log_iff_exp_le hH0]; have := Real.exp_one_lt_d9; linarith
  have hll : 0 ≤ Real.log (Real.log H) := Real.log_nonneg hlog
  have hZ := hH₁ H (le_trans (le_max_left _ _) hH)
  rw [one_mul] at hZ
  have hl0 : 0 < Real.log H := by linarith
  have hZ0 : 0 < Z1 c' H := lt_of_lt_of_le (by positivity) hZ
  unfold Delta Ycut
  have hY : Real.log H ^ (20 : ℝ) = Real.log H ^ 19 * Real.log H := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ]
  rw [hY, div_le_div_iff₀ hZ0 (by positivity)]
  have h1 : Real.log H ^ 19 * Real.log H ≤ Z1 c' H * Real.log H := mul_le_mul_of_nonneg_right hZ hl0.le
  have h2 : Z1 c' H * Real.log H ≤ Z1 c' H * (Real.log H * (1 + Real.log (Real.log H))) := by
    apply mul_le_mul_of_nonneg_left _ hZ0.le; nlinarith
  linarith

lemma depMod_avoid {K : ℕ} (P : Finset ℕ) (D : ℕ) (t : ℕ → ℕ) (hD : ∀ p ∈ P, ord2 p ∣ D) :
    DepMod (K := K) D (fun x => ∀ p ∈ P, ¬ hit p t x) := by
  intro x y h
  exact forall₂_congr (fun p hp => not_congr (depMod_hit p D t (hD p hp) x y h))

set_option maxHeartbeats 4000000 in
/-- **Equation (5)** for independent prefixes. -/
theorem part_five (hBGK : BGKPrime) (hB : BourgainArbitrary) (hA : AtomLemma) (hTW : TouchWeight) :
    ∀ c' a b : ℝ, 0 < c' → c' < 1 / 3 → 0 < a → a < 1 / 2 → 2 < b →
    ∃ K₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, K₀ ≤ K → Even K → ∀ η : ℝ, 0 < η → η < 1 →
    ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H →
    ∀ (P₀ Q : Finset ℕ) (t : ℕ → ℕ), (∀ p ∈ P₀, IsHead c' H p) → (∀ q ∈ Q, IsMid c' η b H q) →
    ∀ S : Finset ℕ, IndSupp H Q S → (∏ q ∈ S, (q : ℝ)) ≤ (H : ℝ) ^ a →
      |cplxMean K (lcmOrd (P₀ ∪ S)) (fun x => avoidI P₀ t x * xS S t x) - headProb K P₀ t * pS S|
        ≤ C * pS S * (S.card * Delta H + 1 / Z1 c' H) := by
  classical
  intro c' a b hc' hc'3 ha ha2 hb
  have hb0 : 0 < b := by linarith
  obtain ⟨K₁, C₁, hC₁, hiter⟩ := iter_count hBGK (1 / (2 * b)) (by positivity)
  obtain ⟨K₂, C₂, hC₂, hph⟩ := part_head hBGK hB hA c' a b hc' hc'3 ha ha2 hb
  obtain ⟨C_T, hC_T, hts⟩ := touch_sum hTW c' b hc' hc'3 hb
  obtain ⟨K₃, C_H, hC_H, hhts⟩ := hit_touch_sum hTW hA c' b hc' hc'3 hb
  refine ⟨K₁ + K₂ + K₃, 2 * C₁ + 2 * C_H + C₂ * C_T, by positivity, fun K hK hKe η hη hη1 => ?_⟩
  obtain ⟨H₁, hH₁⟩ := recip_small c' a hc' ha (1 / (2 * (C₁ + 1))) (by positivity)
  obtain ⟨H₂, hH₂⟩ := hph K (by omega) hKe η hη hη1
  obtain ⟨H₃, hH₃⟩ := hts η hη hη1
  obtain ⟨H₄, hH₄⟩ := hhts K (by omega) hKe η hη hη1
  obtain ⟨H₅, hH₅⟩ := Z1_inv_le_Delta c' hc'
  obtain ⟨H₆, hH₆⟩ := log_pow_le_Z1 c' (C₁ + 1) 0 hc' (by positivity)
  refine ⟨max (max (max H₁ H₂) (max H₃ H₄)) (max H₅ H₆), fun H hH P₀ Q t hP₀ hQ S hS hprod => ?_⟩
  have hH1 : H₁ ≤ H := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hH
  have hH2 : H₂ ≤ H := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hH
  have hH3 : H₃ ≤ H := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hH
  have hH4 : H₄ ≤ H := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hH
  have hH5 : H₅ ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
  have hH6 : H₆ ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
  have hSm : ∀ q ∈ S, IsMid c' η b H q := fun q hq => hQ q (hS.1 hq)
  have hSP : ∀ q ∈ S, q.Prime ∧ q ≠ 2 := fun q hq => ⟨(hSm q hq).1, (hSm q hq).2.1⟩
  have hP₀P : ∀ p ∈ P₀, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP₀ p hp).1, (hP₀ p hp).2.1⟩
  have hUP : ∀ x ∈ P₀ ∪ S, x.Prime ∧ x ≠ 2 := by
    intro x hx; rcases mem_union.1 hx with h | h
    · exact hP₀P x h
    · exact hSP x h
  set M := lcmOrd (P₀ ∪ S) with hMdef
  have hM : 0 < M := lcmOrd_pos _ hUP
  have hdvdM : ∀ x ∈ P₀ ∪ S, ord2 x ∣ M := fun x hx => Finset.dvd_lcm hx
  have hSM : ∀ q ∈ S, ord2 q ∣ M := fun q hq => hdvdM q (mem_union_right _ hq)
  have hP₀M : ∀ p ∈ P₀, ord2 p ∣ M := fun p hp => hdvdM p (mem_union_left _ hp)
  set Touch := P₀.filter (fun p => ∃ q ∈ S, ∃ ℓ ∈ Ival (Ycut H) q, ℓ ∣ ord2 p) with hTouch
  set Nt := P₀.filter (fun p => ¬ ∃ q ∈ S, ∃ ℓ ∈ Ival (Ycut H) q, ℓ ∣ ord2 p) with hNt
  have hNtP : Nt ⊆ P₀ := filter_subset _ _
  have hTP : Touch ⊆ P₀ := filter_subset _ _
  set G : (Fin K → ℕ) → Prop := fun x => ∀ p ∈ P₀, ¬ hit p t x with hG
  set GS : (Fin K → ℕ) → Prop := fun x => ∀ p ∈ Nt, ¬ hit p t x with hGS
  set X : (Fin K → ℕ) → Prop := fun x => ∀ q ∈ S, hit q t x with hX
  have hmean : cplxMean K M (fun x => avoidI P₀ t x * xS S t x)
      = (((box K M).filter (fun x => G x ∧ X x)).card : ℝ) / (M : ℝ) ^ K :=
    cplxMean_eq_count K M hM _ _ (fun x => by rw [avoidI_eq, xS_eq_ite, ite_mul_ite])
  have hhead : headProb K P₀ t = (((box K M).filter G).card : ℝ) / (M : ℝ) ^ K :=
    headProb_eq_count K P₀ t hP₀P M hM (Finset.lcm_mono subset_union_left)
  rw [hmean, hhead]
  -- conditioning
  set D₀ := lcmOrd Nt with hD₀
  have hD₀pos : 0 < D₀ := lcmOrd_pos Nt (fun p hp => hP₀P p (hNtP hp))
  have hD₀M : D₀ ∣ M := Finset.lcm_dvd (fun p hp => hP₀M p (hNtP hp))
  have hdep : DepMod D₀ GS := depMod_avoid Nt D₀ t (fun p hp => Finset.dvd_lcm hp)
  have hW : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ord2 q ∣ M := fun q hq => ⟨(hSP q hq).1, (hSP q hq).2, hSM q hq⟩
  have hrat : ∀ q ∈ S, (q : ℝ) ^ (1 / (2 * b)) ≤
      ((ord2 q / Nat.gcd (ord2 q) (Nat.lcm D₀ (lcmOrd (S.erase q))) : ℕ) : ℝ) := by
    intro q hq
    apply ratio_ge_of_coprime hb0 (hSm q hq) (hS.2.1 q hq)
    apply coprime_lcm_right'
    · apply coprime_finset_lcm
      intro p hp
      apply roughPart_coprime
      intro ℓ hℓ hdvd
      exact (mem_filter.1 hp).2 ⟨q, hq, ℓ, hℓ, hdvd⟩
    · apply coprime_finset_lcm
      intro y hy
      exact rough_coprime_indep H S hS.2.2 hSP q hq y (mem_of_mem_erase hy) (Ne.symm (ne_of_mem_erase hy))
  obtain ⟨hup, hlo⟩ := hiter K (by omega) M D₀ t GS S hM hD₀pos hD₀M hW hdep hrat
  -- numerics on S
  have hSZ : ∀ q ∈ S, Z1 c' H < q := fun q hq => mid_gt_Z1 (hSm q hq)
  have hrec := hH₁ H hH1 S hSZ hprod
  have hσ0 : 0 ≤ ∑ q ∈ S, 1 / (q : ℝ) := sum_nonneg (fun _ _ => by positivity)
  have hC1s : C₁ * ∑ q ∈ S, 1 / (q : ℝ) ≤ 1 / 2 := by
    calc C₁ * ∑ q ∈ S, 1 / (q : ℝ) ≤ C₁ * (1 / (2 * (C₁ + 1))) := mul_le_mul_of_nonneg_left hrec hC₁
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hZ6 := hH₆ H hH6
  rw [pow_zero, mul_one] at hZ6
  have hCq : ∀ q ∈ S, C₁ ≤ (q : ℝ) := fun q hq => by linarith [hSZ q hq]
  have hPhi := prod_hi_le S C₁ hC₁ (fun q hq => (hSP q hq).1.pos) hC1s
  have hPlo := prod_lo_ge S C₁ hC₁ (fun q hq => (hSP q hq).1.pos) hCq
  have hPlo0 : 0 ≤ ∏ q ∈ S, (1 / (q : ℝ) - C₁ / (q : ℝ) ^ 2) := by
    apply prod_nonneg; intro q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (hSP q hq).1.pos
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) hq0]; nlinarith [hCq q hq]
  have hZ1pos : 0 < Z1 c' H := lt_of_lt_of_le one_pos (Z1_ge_one c' hc' H)
  have hσ : ∑ q ∈ S, 1 / (q : ℝ) ≤ S.card * Delta H := by
    have h1 : ∑ q ∈ S, 1 / (q : ℝ) ≤ S.card * (1 / Z1 c' H) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum (fun q hq => one_div_le_one_div_of_le hZ1pos (hSZ q hq).le)
    exact h1.trans (mul_le_mul_of_nonneg_left (hH₅ H hH5) (Nat.cast_nonneg _))
  -- counts
  set N : ℝ := (M : ℝ) ^ K with hN
  have hN0 : 0 < N := by positivity
  set a0 := (((box K M).filter (fun x => G x ∧ X x)).card : ℝ)
  set aS := (((box K M).filter (fun x => GS x ∧ X x)).card : ℝ)
  set g0 := (((box K M).filter G).card : ℝ)
  set gS := (((box K M).filter GS).card : ℝ)
  have hGGS : ∀ x, G x → GS x := fun x h p hp => h p (hNtP hp)
  have hA1 : a0 ≤ aS := Nat.cast_le.mpr (card_le_card (fun x hx => by
    rw [mem_filter] at hx ⊢; exact ⟨hx.1, hGGS x hx.2.1, hx.2.2⟩))
  have hD1 : g0 ≤ gS := Nat.cast_le.mpr (card_le_card (fun x hx => by
    rw [mem_filter] at hx ⊢; exact ⟨hx.1, hGGS x hx.2⟩))
  have hcover : ∀ x, GS x → ¬ G x → ∃ p ∈ Touch, hit p t x := by
    intro x h1 h2
    simp only [hG, not_forall, not_not] at h2
    obtain ⟨p, hp, hh⟩ := h2
    refine ⟨p, mem_filter.2 ⟨hp, ?_⟩, hh⟩
    by_contra hcon
    exact h1 p (mem_filter.2 ⟨hp, hcon⟩) hh
  have hB1 : aS ≤ a0 + ∑ p ∈ Touch, (((box K M).filter (fun x => hit p t x ∧ X x)).card : ℝ) := by
    have hsub : (box K M).filter (fun x => GS x ∧ X x) ⊆ (box K M).filter (fun x => G x ∧ X x) ∪
        Touch.biUnion (fun p => (box K M).filter (fun x => hit p t x ∧ X x)) := by
      intro x hx
      rw [mem_filter] at hx
      by_cases hg : G x
      · exact mem_union_left _ (mem_filter.2 ⟨hx.1, hg, hx.2.2⟩)
      · obtain ⟨p, hp, hh⟩ := hcover x hx.2.1 hg
        exact mem_union_right _ (mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨hx.1, hh, hx.2.2⟩⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_biUnion_le (s := Touch) (t := fun p => (box K M).filter (fun x => hit p t x ∧ X x))
    have h3 : ((box K M).filter (fun x => GS x ∧ X x)).card ≤ ((box K M).filter (fun x => G x ∧ X x)).card
        + ∑ p ∈ Touch, ((box K M).filter (fun x => hit p t x ∧ X x)).card := by omega
    have h4 := (Nat.cast_le (α := ℝ)).mpr h3
    push_cast at h4
    exact h4
  have hD2 : gS ≤ g0 + ∑ p ∈ Touch, (((box K M).filter (hit p t)).card : ℝ) := by
    have hsub : (box K M).filter GS ⊆ (box K M).filter G ∪ Touch.biUnion (fun p => (box K M).filter (hit p t)) := by
      intro x hx
      rw [mem_filter] at hx
      by_cases hg : G x
      · exact mem_union_left _ (mem_filter.2 ⟨hx.1, hg⟩)
      · obtain ⟨p, hp, hh⟩ := hcover x hx.2 hg
        exact mem_union_right _ (mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨hx.1, hh⟩⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_biUnion_le (s := Touch) (t := fun p => (box K M).filter (hit p t))
    have h3 : ((box K M).filter GS).card ≤ ((box K M).filter G).card
        + ∑ p ∈ Touch, ((box K M).filter (hit p t)).card := by omega
    have h4 := (Nat.cast_le (α := ℝ)).mpr h3
    push_cast at h4
    exact h4
  -- touched terms
  have hT1 : ∀ p ∈ Touch, (((box K M).filter (fun x => hit p t x ∧ X x)).card : ℝ) / N
      ≤ C₂ * pS S * costH b p := by
    intro p hp
    have hpP := hTP hp
    have hiP : ∀ x ∈ insert p S, x.Prime ∧ x ≠ 2 := by
      intro x hx; rcases mem_insert.1 hx with rfl | hx
      · exact hP₀P x hpP
      · exact hSP x hx
    have hM' := lcmOrd_pos (insert p S) hiP
    have hM'M : lcmOrd (insert p S) ∣ M := Finset.lcm_mono (insert_subset (mem_union_left _ hpP) subset_union_right)
    have hdep' : DepMod (lcmOrd (insert p S)) (fun x => hit p t x ∧ X x) :=
      depMod_and (depMod_hit p _ t (Finset.dvd_lcm (mem_insert_self _ _)))
        (depMod_hits S _ t (fun q hq => Finset.dvd_lcm (mem_insert_of_mem hq)))
    have h := hH₂ H hH2 P₀ Q t hP₀ hQ S hS hprod p hpP
    rw [cplxMean_eq_count K _ hM' (fun x => hit p t x ∧ X x) _
      (fun x => by rw [hitI_eq, xS_eq_ite, ite_mul_ite])] at h
    rw [count_refine K _ M hM' hM'M hM _ hdep']
    exact h
  have hT2 : ∀ p ∈ Touch, (((box K M).filter (hit p t)).card : ℝ) / N = hitProb K p t := by
    intro p hp
    exact (hitProb_eq_count K p M (hP₀P p (hTP hp)).1 (hP₀P p (hTP hp)).2 hM (hP₀M p (hTP hp)) t).symm
  have hcostsum := hH₃ H hH3 P₀ S hP₀ hSm
  have hhitsum := hH₄ H hH4 P₀ S t hP₀ hSm
  set T1 := ∑ p ∈ Touch, (((box K M).filter (fun x => hit p t x ∧ X x)).card : ℝ) / N
  set T2 := ∑ p ∈ Touch, (((box K M).filter (hit p t)).card : ℝ) / N
  have hT1le : T1 ≤ C₂ * pS S * (C_T * S.card * Delta H) := by
    calc T1 ≤ ∑ p ∈ Touch, C₂ * pS S * costH b p := sum_le_sum hT1
      _ = C₂ * pS S * ∑ p ∈ Touch, costH b p := by rw [mul_sum]
      _ ≤ C₂ * pS S * (C_T * S.card * Delta H) :=
          mul_le_mul_of_nonneg_left hcostsum (mul_nonneg hC₂ (pS_nonneg S))
  have hT2le : T2 ≤ C_H * S.card * Delta H := by
    rw [show T2 = ∑ p ∈ Touch, hitProb K p t from sum_congr rfl hT2]; exact hhitsum
  -- normalized inequalities
  set σ := ∑ q ∈ S, 1 / (q : ℝ)
  set Pp := ∏ q ∈ S, (1 / (q : ℝ) + C₁ / (q : ℝ) ^ 2)
  set Pm := ∏ q ∈ S, (1 / (q : ℝ) - C₁ / (q : ℝ) ^ 2)
  have hpS0 := pS_nonneg S
  have hu0 : 0 ≤ g0 / N := div_nonneg (Nat.cast_nonneg _) hN0.le
  have hu1 : g0 / N ≤ 1 := by rw [div_le_one hN0]; exact count_le_total K M G
  have hup' : aS / N ≤ gS / N * Pp := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hup hN0.le
  have hlo' : gS / N * Pm ≤ aS / N := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (hlo hCq) hN0.le
  have hA1' : a0 / N ≤ aS / N := div_le_div_of_nonneg_right hA1 hN0.le
  have hB1' : aS / N ≤ a0 / N + T1 := by
    have : aS / N ≤ (a0 + ∑ p ∈ Touch, (((box K M).filter (fun x => hit p t x ∧ X x)).card : ℝ)) / N :=
      div_le_div_of_nonneg_right hB1 hN0.le
    rw [add_div, sum_div] at this; exact this
  have hD1' : g0 / N ≤ gS / N := div_le_div_of_nonneg_right hD1 hN0.le
  have hD2' : gS / N ≤ g0 / N + T2 := by
    have : gS / N ≤ (g0 + ∑ p ∈ Touch, (((box K M).filter (hit p t)).card : ℝ)) / N :=
      div_le_div_of_nonneg_right hD2 hN0.le
    rw [add_div, sum_div] at this; exact this
  have hPp2 : Pp ≤ 2 * pS S := by nlinarith [mul_nonneg hC₁ hσ0]
  have hPp0 : 0 ≤ Pp := le_trans hPlo0 (prod_le_prod₀ (fun q hq => by
      have hq0 : (0 : ℝ) < q := by exact_mod_cast (hSP q hq).1.pos
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) hq0]; nlinarith [hCq q hq])
    (fun q hq => by have : 0 ≤ C₁ / (q : ℝ) ^ 2 := by positivity
                    linarith))
  have hT20 : 0 ≤ T2 := sum_nonneg (fun _ _ => div_nonneg (Nat.cast_nonneg _) hN0.le)
  have hT10 : 0 ≤ T1 := sum_nonneg (fun _ _ => div_nonneg (Nat.cast_nonneg _) hN0.le)
  -- upper
  have hupper : a0 / N - g0 / N * pS S ≤ pS S * (2 * C₁ * σ) + 2 * pS S * T2 := by
    have h1 : a0 / N ≤ (g0 / N + T2) * Pp :=
      hA1'.trans (hup'.trans (mul_le_mul_of_nonneg_right hD2' hPp0))
    have h2 : Pp - pS S ≤ pS S * (2 * C₁ * σ) := by linarith
    have h3 : g0 / N * (Pp - pS S) ≤ pS S * (2 * C₁ * σ) := by
      have hx : 0 ≤ pS S * (2 * C₁ * σ) := by positivity
      calc g0 / N * (Pp - pS S) ≤ g0 / N * (pS S * (2 * C₁ * σ)) := mul_le_mul_of_nonneg_left h2 hu0
        _ ≤ 1 * (pS S * (2 * C₁ * σ)) := mul_le_mul_of_nonneg_right hu1 hx
        _ = _ := one_mul _
    have h4 : T2 * Pp ≤ T2 * (2 * pS S) := mul_le_mul_of_nonneg_left hPp2 hT20
    nlinarith
  -- lower
  have hlower : g0 / N * pS S - a0 / N ≤ pS S * (C₁ * σ) + T1 := by
    have h1 : g0 / N * Pm - T1 ≤ a0 / N := by
      have : g0 / N * Pm ≤ gS / N * Pm := mul_le_mul_of_nonneg_right hD1' hPlo0
      linarith
    have h2 : pS S - Pm ≤ pS S * (C₁ * σ) := by linarith
    have h3 : g0 / N * (pS S - Pm) ≤ pS S * (C₁ * σ) := by
      have hx : 0 ≤ pS S * (C₁ * σ) := by positivity
      calc g0 / N * (pS S - Pm) ≤ g0 / N * (pS S * (C₁ * σ)) := mul_le_mul_of_nonneg_left h2 hu0
        _ ≤ 1 * (pS S * (C₁ * σ)) := mul_le_mul_of_nonneg_right hu1 hx
        _ = _ := one_mul _
    nlinarith
  -- final
  have hSD : 0 ≤ (S.card : ℝ) * Delta H := le_trans hσ0 hσ
  have hZinv : 0 ≤ 1 / Z1 c' H := by positivity
  rw [abs_le]
  constructor
  · -- lower side
    have : g0 / N * pS S - a0 / N ≤ (2 * C₁ + 2 * C_H + C₂ * C_T) * pS S * (S.card * Delta H + 1 / Z1 c' H) := by
      calc g0 / N * pS S - a0 / N ≤ pS S * (C₁ * σ) + T1 := hlower
        _ ≤ pS S * (C₁ * (S.card * Delta H)) + C₂ * pS S * (C_T * S.card * Delta H) := by
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ hC₁) hpS0
            linarith
        _ = pS S * ((C₁ + C₂ * C_T) * (S.card * Delta H)) := by ring
        _ ≤ pS S * ((2 * C₁ + 2 * C_H + C₂ * C_T) * (S.card * Delta H + 1 / Z1 c' H)) := by
            apply mul_le_mul_of_nonneg_left _ hpS0
            have h1 : (C₁ + C₂ * C_T) ≤ (2 * C₁ + 2 * C_H + C₂ * C_T) := by linarith
            have h2 : S.card * Delta H ≤ S.card * Delta H + 1 / Z1 c' H := by linarith
            exact mul_le_mul h1 h2 hSD (by positivity)
        _ = _ := by ring
    linarith
  · have : a0 / N - g0 / N * pS S ≤ (2 * C₁ + 2 * C_H + C₂ * C_T) * pS S * (S.card * Delta H + 1 / Z1 c' H) := by
      calc a0 / N - g0 / N * pS S ≤ pS S * (2 * C₁ * σ) + 2 * pS S * T2 := hupper
        _ ≤ pS S * (2 * C₁ * (S.card * Delta H)) + 2 * pS S * (C_H * S.card * Delta H) := by
            have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ (by linarith : (0:ℝ) ≤ 2 * C₁)) hpS0
            have h2 := mul_le_mul_of_nonneg_left hT2le (by linarith : (0:ℝ) ≤ 2 * pS S)
            linarith
        _ = pS S * ((2 * C₁ + 2 * C_H) * (S.card * Delta H)) := by ring
        _ ≤ pS S * ((2 * C₁ + 2 * C_H + C₂ * C_T) * (S.card * Delta H + 1 / Z1 c' H)) := by
            apply mul_le_mul_of_nonneg_left _ hpS0
            have h1 : (2 * C₁ + 2 * C_H) ≤ (2 * C₁ + 2 * C_H + C₂ * C_T) := by
              have := mul_nonneg hC₂ hC_T; linarith
            have h2 : S.card * Delta H ≤ S.card * Delta H + 1 / Z1 c' H := by linarith
            exact mul_le_mul h1 h2 hSD (by positivity)
        _ = _ := by ring
    linarith

end MSP

end E3

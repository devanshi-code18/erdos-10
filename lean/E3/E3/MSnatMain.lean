import E3.MSnatAssembly

/-!
# Theorem 10.31 (MS♮, box-law clauses) from its pieces

`msnat_of_pieces : MSnatOfPieces`, i.e.
`HeadDimOne → PrunedTree → RefExpect → NonIndMass → PowMass → CompleteMoments → MixedTail → HeadBox → MSnatBox`.
-/

namespace E3

namespace MS

open Finset Real

set_option maxHeartbeats 40000000 in
open Classical in
theorem msnat_of_pieces : MSnatOfPieces := by
  intro hHD hT hR hN hP hC hD hE
  intro c' a b hc'0 hc'1 ha0 ha1 hb
  obtain ⟨K₁, ch, Ch, hch, hCh, hHU⟩ := headDimOne_uniform hHD
  refine ⟨ch / 2, 2 * Ch, by positivity, by positivity, ?_⟩
  obtain ⟨ηR, hηR, hRη⟩ := hR c' a b hc'0 hc'1 ha0 ha1 hb
  have hb0 : 0 < b := by linarith
  set η₀ : ℝ := min (min ηR (a / (8 * b))) (min (1 / 8) (ch / (32 * Ch * (2 * Ch + 1)))) with hη₀
  have hη₀pos : 0 < η₀ := lt_min (lt_min hηR (by positivity)) (lt_min (by norm_num) (by positivity))
  refine ⟨η₀, hη₀pos, fun η hη hηle r hr => ?_⟩
  have hηR' : η ≤ ηR := le_trans hηle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hηab : η ≤ a / (8 * b) := le_trans hηle (le_trans (min_le_left _ _) (min_le_right _ _))
  have hη8 : η ≤ 1 / 8 := le_trans hηle (le_trans (min_le_right _ _) (min_le_left _ _))
  have hηch : η ≤ ch / (32 * Ch * (2 * Ch + 1)) := le_trans hηle (le_trans (min_le_right _ _) (min_le_right _ _))
  have hηab' : η < a / (4 * b) := lt_of_le_of_lt hηab (div_lt_div_of_pos_left ha0 (by positivity) (by linarith))
  obtain ⟨ω, hω0, hω32, hRω⟩ := hRη η hη hηR'
  obtain ⟨H₀R, hRH⟩ := hRω ω hω0 le_rfl
  obtain ⟨K₀c, hCK⟩ := hC c' a b hc'0 hc'1 ha0 ha1 hb
  obtain ⟨K₀d, hDK⟩ := hD c' a b η ω hc'0 hc'1 ha0 ha1 hb hη hηab' hω0 hω32 r ((r : ℝ) + 2)
  obtain ⟨K₀e, hEK⟩ := hE c' a b η ω hc'0 hc'1 ha0 ha1 hb hη hηab' hω0 hω32 r
  refine ⟨max (max K₁ K₀c) (max K₀d K₀e), fun K hK hKe A₁ hA₁ ε hε => ?_⟩
  have hK₁ : K₁ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hKc : K₀c ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hKd : K₀d ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hKe' : K₀e ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
  obtain ⟨Cc, hCc0, hCη⟩ := hCK K hKc hKe
  obtain ⟨H₀c, hCH⟩ := hCη η hη (by linarith)
  obtain ⟨θ, hθ, hDA⟩ := hDK K hKd hKe
  obtain ⟨H₀d, hDH⟩ := hDA A₁ hA₁
  obtain ⟨Ce, hCe0, hEA⟩ := hEK K hKe' hKe
  obtain ⟨H₀e, hEH⟩ := hEA A₁ hA₁
  obtain ⟨H₀T, hTH⟩ := hT c' a b η ω hc'0 hc'1 ha0 ha1 hb hη hηab' hω0 hω32
  obtain ⟨H₀N, hNH⟩ := hN c' b η hc'0 hc'1 hb hη (by linarith)
  obtain ⟨H₀P, hPH⟩ := hP c' b η hc'0 hc'1 hb hη (by linarith)
  -- constants
  set c₀ := Real.exp (-(Classical.choose mertens2 + |Classical.choose (Classical.choose_spec mertens2)| + 3))
    with hc₀
  have hc₀pos : 0 < c₀ := Real.exp_pos _
  set κ := ch / 2 * η ^ 2 / (4 * (2 * Ch + 1)) with hκ
  have hκpos : 0 < κ := by positivity
  set ε₁ := min (min (ch / 4) (κ / 4)) (min ε (Ch / 2)) with hε₁
  have hε₁pos : 0 < ε₁ := lt_min (lt_min (by positivity) (by positivity)) (lt_min hε (by positivity))
  have hε₁a : ε₁ ≤ ch / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε₁b : ε₁ ≤ κ / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε₁c : ε₁ ≤ ε := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε₁d : ε₁ ≤ Ch / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  set Ctot := (Cc + Ce) + 2 * Cc + 3 with hCtot
  have hCtot0 : 0 < Ctot := by positivity
  set δ' := ε₁ * c₀ / Ctot with hδ'
  have hδ'0 : 0 < δ' := by positivity
  obtain ⟨H₀s, hS⟩ := small_terms c' a δ' hc'0 ha0 ha1 hδ'0
  refine ⟨max (max (max H₀R H₀c) (max H₀d H₀e)) (max (max H₀T H₀N) (max H₀P (max H₀s
    (max (Real.exp 8) (max 64 (A₁ ^ r)))))), fun H hH P₀ Q t hP₀ hQ => ?_⟩
  have hHR : H₀R ≤ H := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hH
  have hHc : H₀c ≤ H := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hH
  have hHd : H₀d ≤ H := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hH
  have hHe : H₀e ≤ H := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hH
  have hHT : H₀T ≤ H := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hH
  have hHN : H₀N ≤ H := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hH
  have hrest : max H₀P (max H₀s (max (Real.exp 8) (max 64 (A₁ ^ r)))) ≤ H :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
  have hHP : H₀P ≤ H := le_trans (le_max_left _ _) hrest
  have hHs : H₀s ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hrest
  have hH8 : Real.exp 8 ≤ H := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hrest
  have hH64 : (64 : ℝ) ≤ H := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hrest
  have hHA : A₁ ^ r ≤ H := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hrest
  have hHpos : (0 : ℝ) < H := by linarith
  have hH1 : (1 : ℝ) ≤ H := by linarith
  obtain ⟨hlog1, hsm1, hsm2, hsm3⟩ := hS H hHs
  obtain ⟨hZ2, hZH⟩ := Z1_bounds c' hc'0 hc'1 H hH8
  have hP₀' : ∀ p ∈ P₀, IsHead c' H p := fun p hp => hP₀ p hp
  have hQ' : ∀ q ∈ Q, IsMid c' η b H q := fun q hq => hQ q hq
  have hQpr : ∀ q ∈ Q, q.Prime := fun q hq => (hQ q hq).1
  -- head bounds
  obtain ⟨hU0l, hU0u⟩ := hHU K hK₁ (Z1 c' H) hZ2 P₀ t (fun p hp => hP₀ p hp)
  set U0 := headProb K P₀ t with hU0
  have hVP0 : 0 ≤ Vprod P₀ := Vprod_nonneg _ (fun p hp => (hP₀ p hp).1.one_lt.le)
  have hVQ : 0 ≤ Vprod Q := Vprod_nonneg _ (fun q hq => (hQ q hq).1.one_lt.le)
  have hU0nn : 0 ≤ U0 := by have := mul_nonneg hch.le hVP0; linarith
  have hdisj : Disjoint P₀ Q := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h1 := (hP₀ p hp).2.2
    have h2 := (hQ p hq).2.2.1
    have : (ord2 p : ℝ) ≤ Real.exp (Real.log H ^ c') := h1
    linarith
  have hPi : Vprod (P₀ ∪ Q) = Vprod P₀ * Vprod Q := by unfold Vprod; rw [Finset.prod_union hdisj]
  -- Π lower bound
  have hHη : (H : ℝ) ^ η ≤ (H : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  obtain ⟨c₀', -, hc₀', hPilow⟩ := Vprod_lower_H (P₀ ∪ Q) H (by exact_mod_cast hH64) (fun p hp => by
    rcases mem_union.1 hp with h | h
    · exact ⟨(hP₀ p h).1, (hP₀ p h).2.1, le_trans (hP₀ p h).2.2 hZH⟩
    · exact ⟨(hQ p h).1, (hQ p h).2.1, le_trans (hQ p h).2.2.2.1.le hHη⟩)
  rw [← hc₀] at hc₀'
  subst hc₀'
  -- weights
  obtain ⟨wm, wp, hsupp, hbr, hIndP, hIndM, hcoefInd⟩ := hTH H hHT Q hQ'
  -- error terms
  set X8 := Real.log H ^ (-8 : ℝ) with hX8
  set Dl := Delta H with hDl
  set Zi := 1 / Z1 c' H with hZi
  have hX80 : 0 ≤ X8 := by positivity
  have hDl0 : 0 ≤ Dl := by
    rw [hDl]; unfold Delta Ycut
    have := Real.log_nonneg hlog1
    positivity
  have hZi0 : 0 ≤ Zi := by positivity
  set A := (Cc + Ce) * (X8 + Dl + Zi) with hA
  have hA0 : 0 ≤ A := by positivity
  set e₀ := addErr a H with he₀
  have he₀0 : 0 ≤ e₀ := by unfold addErr at he₀; rw [he₀]; positivity
  have hMass := hPH H hHP Q hQ'
  have hNon := hNH H hHN Q hQ'
  set ErrM := A * Real.log H ^ 2 + 2 * Cc * Real.log H ^ (-10 : ℝ) + (H : ℝ) ^ a * (3 * e₀) with hErrM
  have hlogpos : 0 < Real.log H := by linarith
  have hErrB : ErrM ≤ ε₁ * Vprod (P₀ ∪ Q) := by
    have h1 : ErrM * Real.log H ≤ ε₁ * c₀ := by
      have e1 : ErrM * Real.log H = (Cc + Ce) * ((X8 + Dl + Zi) * Real.log H ^ 2 * Real.log H)
          + 2 * Cc * (Real.log H ^ (-10 : ℝ) * Real.log H) + 3 * ((H : ℝ) ^ a * e₀ * Real.log H) := by
        rw [hErrM, hA]; ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left hsm1 (show 0 ≤ Cc + Ce by positivity)
      have := mul_le_mul_of_nonneg_left hsm2 (show 0 ≤ 2 * Cc by positivity)
      have := mul_le_mul_of_nonneg_left hsm3 (show (0 : ℝ) ≤ 3 by norm_num)
      have e2 : Ctot * δ' = ε₁ * c₀ := by rw [hδ']; field_simp
      have e3 : (Cc + Ce) * δ' + 2 * Cc * δ' + 3 * δ' = Ctot * δ' := by rw [hCtot]; ring
      linarith
    have h2 : ErrM ≤ ε₁ * c₀ / Real.log H := by rw [le_div_iff₀ hlogpos]; exact h1
    have h3 : ε₁ * c₀ / Real.log H ≤ ε₁ * Vprod (P₀ ∪ Q) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hPilow hε₁pos.le
    linarith
  -- termwise estimates
  have hBad : ∀ S, CorrSupp H Q S ∨ BadSupp H Q S → S ⊆ Q → (∏ q ∈ S, (q : ℝ)) ≤ (H : ℝ) ^ a →
      boxMean K H (xS S t) ≤ Cc * pS S + e₀ := by
    intro S hS hSQ hSl
    have htr := (hEH H hHe P₀ Q t t hP₀' hQ').2.2 S hSQ hSl
    have hcp : cplxMean K (lcmOrd S) (xS S t) ≤ Cc * pS S := by
      rcases hS with hS | ⟨q, hq, -, rfl⟩
      · exact (hCH H hHc P₀ Q t hP₀' hQ').2.2.1 S hS hSl
      · rw [lcmOrd_singleton, pS_singleton, mul_one_div]
        exact (hCH H hHc P₀ Q t hP₀' hQ').2.2.2 q hq
    have := (abs_le.1 htr).2
    linarith
  have hsupp' : ∀ w ∈ [wm, wp], ∀ S ∈ w.supp, S ⊆ Q ∧ (∏ q ∈ S, (q : ℝ)) ≤ (H : ℝ) ^ a ∧ |w.coef S| ≤ 1 ∧
      (IndSupp H Q S ∨ (CorrSupp H Q S ∨ BadSupp H Q S)) := by
    intro w hw S hS
    obtain ⟨h1, h2, h3, h4⟩ := hsupp w hw S hS
    exact ⟨h1, h2.1, h3, h4⟩
  have hIndT : ∀ w ∈ [wm, wp], ∀ S ∈ w.supp, IndSupp H Q S →
      |boxMean K H (fun x => avoidI P₀ t x * xS S t x) - U0 * pS S| ≤ A * (pS S * (1 + S.card)) + e₀ := by
    intro w hw S hS hI
    have hlev := (hsupp w hw S hS).2.1
    have h1 := (hCH H hHc P₀ Q t hP₀' hQ').1 S hI hlev.1
    have h2 := (hEH H hHe P₀ Q t t hP₀' hQ').1 S hI hlev
    rw [hA]
    exact ind_term _ _ _ _ _ X8 Dl Zi Cc Ce e₀ (pS_nonneg S) (by positivity) hX80 hDl0 hZi0 hCc0 hCe0 h1 h2
  have hNonT : ∀ w ∈ [wm, wp], ∀ S ∈ w.supp, ¬ IndSupp H Q S → boxMean K H (xS S t) ≤ Cc * pS S + e₀ := by
    intro w hw S hS hI
    obtain ⟨h1, h2, -, h4⟩ := hsupp w hw S hS
    rcases h4 with h | h
    · exact absurd h hI
    · exact hBad S h h1 h2.1
  -- reference sums
  have hRef : ∀ (w : SieveWeight) (par : ℕ), par < 2 →
      (∀ S : Finset ℕ, (S ∈ w.supp ∧ IndSupp H Q S) ↔ (IndSupp H Q S ∧ Gates a η ω H par S)) →
      (∀ S ∈ w.supp, IndSupp H Q S → w.coef S = (-1) ^ S.card) →
      |(∑ S ∈ w.supp.filter (IndSupp H Q), w.coef S * pS S) - Vprod Q| ≤ η ^ 3 * Vprod Q := by
    intro w par hpar hiff hcoef
    have hset : w.supp.filter (IndSupp H Q) = Q.powerset.filter (fun S => IndSupp H Q S ∧ Gates a η ω H par S) := by
      ext S
      simp only [mem_filter, mem_powerset]
      constructor
      · intro h; exact ⟨h.2.1, (hiff S).1 h⟩
      · intro h; exact (hiff S).2 h.2
    have hsum : ∑ S ∈ w.supp.filter (IndSupp H Q), w.coef S * pS S
        = ∑ S ∈ Q.powerset.filter (fun S => IndSupp H Q S ∧ Gates a η ω H par S), (-1 : ℝ) ^ S.card * pS S := by
      rw [hset]
      refine sum_congr rfl (fun S hS => ?_)
      have hS' := mem_filter.1 hS
      have hmem : S ∈ w.supp := ((hiff S).2 hS'.2).1
      rw [hcoef S hmem hS'.2.1]
    rw [hsum]
    exact hRH H hHR Q hQ' par hpar
  have hRp := hRef wp 0 (by norm_num) hIndP (hcoefInd wp (by simp))
  have hRm := hRef wm 1 (by norm_num) hIndM (hcoefInd wm (by simp))
  -- per-weight bounds
  have hWB : ∀ w ∈ [wm, wp], |boxMean K H (fun x => avoidI P₀ t x * w.eval t x)
      - U0 * ∑ S ∈ w.supp.filter (IndSupp H Q), w.coef S * pS S| ≤ ErrM := by
    intro w hw
    have h := weight_bounds K H Q P₀ t w (IndSupp H Q) (fun S => CorrSupp H Q S ∨ BadSupp H Q S) U0 A Cc e₀
      (Real.log H ^ 2) (Real.log H ^ (-10 : ℝ)) ((H : ℝ) ^ a) hA0 hCc0 he₀0 (by positivity)
      (hsupp' w hw) hQpr (hIndT w hw) (hNonT w hw) hMass (by convert hNon)
    refine le_trans h ?_
    rw [hErrM]
    have : Cc * Real.log H ^ (-10 : ℝ) ≤ 2 * Cc * Real.log H ^ (-10 : ℝ) := by
      have : 0 ≤ Cc * Real.log H ^ (-10 : ℝ) := by positivity
      linarith
    have : (H : ℝ) ^ a * e₀ ≤ (H : ℝ) ^ a * (3 * e₀) := by
      have : 0 ≤ (H : ℝ) ^ a * e₀ := by positivity
      linarith
    linarith
  obtain ⟨hWm, hWp⟩ : _ ∧ _ := ⟨hWB wm (by simp), hWB wp (by simp)⟩
  set Rm := ∑ S ∈ wm.supp.filter (IndSupp H Q), wm.coef S * pS S with hRmdef
  set Rp := ∑ S ∈ wp.supp.filter (IndSupp H Q), wp.coef S * pS S with hRpdef
  have hRm1 := abs_le.1 hRm
  have hRp1 := abs_le.1 hRp
  have hη3 : η ^ 3 ≤ 1 / 512 := by
    have : η ^ 3 ≤ (1 / 8) ^ 3 := pow_le_pow_left₀ hη.le hη8 3
    norm_num at this ⊢; linarith
  have hη3' : 0 ≤ η ^ 3 := by positivity
  have hVη : 0 ≤ (1 - η ^ 3) * Vprod Q := mul_nonneg (by linarith) hVQ
  have hRm0 : 0 ≤ Rm := by linarith [hRm1.1]
  have hRp0 : 0 ≤ Rp := by linarith [hRp1.1]
  refine ⟨wm, wp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw S hS
    obtain ⟨h1, h2, h3, -⟩ := hsupp w hw S hS
    exact ⟨h1, h2.1, h3⟩
  · intro x; exact hbr K t x
  · -- lower floor
    have h1 := (abs_le.1 hWm).1
    have h2 : ch * Vprod P₀ * ((1 - η ^ 3) * Vprod Q) ≤ U0 * Rm :=
      mul_le_mul hU0l (by linarith [hRm1.1]) hVη hU0nn
    have h5 : 0 ≤ Vprod (P₀ ∪ Q) := by rw [hPi]; positivity
    have h3 : ch * Vprod P₀ * ((1 - η ^ 3) * Vprod Q) = ch * Vprod (P₀ ∪ Q) - (ch * η ^ 3) * Vprod (P₀ ∪ Q) := by
      rw [hPi]; ring
    have h4 : ErrM ≤ ch / 4 * Vprod (P₀ ∪ Q) :=
      le_trans hErrB (mul_le_mul_of_nonneg_right hε₁a h5)
    have h6 : ch * η ^ 3 ≤ ch / 4 := by nlinarith
    have h7 : (ch * η ^ 3) * Vprod (P₀ ∪ Q) ≤ ch / 4 * Vprod (P₀ ∪ Q) := mul_le_mul_of_nonneg_right h6 h5
    have e : ch / 2 * Vprod (P₀ ∪ Q) = ch * Vprod (P₀ ∪ Q) - ch / 4 * Vprod (P₀ ∪ Q) - ch / 4 * Vprod (P₀ ∪ Q) := by ring
    linarith
  · -- upper bound
    have h1 := (abs_le.1 hWm).2
    have h2 : U0 * Rm ≤ Ch * Vprod P₀ * ((1 + η ^ 3) * Vprod Q) :=
      mul_le_mul hU0u (by linarith) hRm0 (by positivity)
    have h5 : 0 ≤ Vprod (P₀ ∪ Q) := by rw [hPi]; positivity
    have h3 : Ch * Vprod P₀ * ((1 + η ^ 3) * Vprod Q) = Ch * Vprod (P₀ ∪ Q) + (Ch * η ^ 3) * Vprod (P₀ ∪ Q) := by
      rw [hPi]; ring
    have h4 : ErrM ≤ Ch / 2 * Vprod (P₀ ∪ Q) :=
      le_trans hErrB (mul_le_mul_of_nonneg_right hε₁d h5)
    have h6 : Ch * η ^ 3 ≤ Ch / 2 := by nlinarith
    have h7 : (Ch * η ^ 3) * Vprod (P₀ ∪ Q) ≤ Ch / 2 * Vprod (P₀ ∪ Q) := mul_le_mul_of_nonneg_right h6 h5
    have e : 2 * Ch * Vprod (P₀ ∪ Q) = Ch * Vprod (P₀ ∪ Q) + Ch / 2 * Vprod (P₀ ∪ Q) + Ch / 2 * Vprod (P₀ ∪ Q) := by ring
    linarith
  · -- the gap
    have hsub : boxMean K H (fun x => avoidI P₀ t x * (wp.eval t x - wm.eval t x))
        = boxMean K H (fun x => avoidI P₀ t x * wp.eval t x) - boxMean K H (fun x => avoidI P₀ t x * wm.eval t x) := by
      rw [← boxMean_sub]; congr 1; ext x; ring
    rw [hsub]
    have h1 := (abs_le.1 hWm).1
    have h2 := (abs_le.1 hWp).2
    have h3 : Rp - Rm ≤ 2 * η ^ 3 * Vprod Q := by linarith
    have h4 : U0 * (Rp - Rm) ≤ Ch * Vprod P₀ * (2 * η ^ 3 * Vprod Q) := by
      calc U0 * (Rp - Rm) ≤ U0 * (2 * η ^ 3 * Vprod Q) := mul_le_mul_of_nonneg_left h3 hU0nn
        _ ≤ Ch * Vprod P₀ * (2 * η ^ 3 * Vprod Q) := mul_le_mul_of_nonneg_right hU0u (by positivity)
    have h5 : Ch * Vprod P₀ * (2 * η ^ 3 * Vprod Q) = 2 * Ch * η ^ 3 * Vprod (P₀ ∪ Q) := by rw [hPi]; ring
    have h6 : 2 * Ch * η ^ 3 ≤ κ / 2 := by
      have h7 : 2 * Ch * η ≤ 2 * Ch * (ch / (32 * Ch * (2 * Ch + 1))) := mul_le_mul_of_nonneg_left hηch (by positivity)
      have h8 : 2 * Ch * (ch / (32 * Ch * (2 * Ch + 1))) = ch / (16 * (2 * Ch + 1)) := by field_simp; ring
      have h9 : κ / 2 = ch / (16 * (2 * Ch + 1)) * η ^ 2 := by rw [hκ]; field_simp; ring
      have e : 2 * Ch * η ^ 3 = (2 * Ch * η) * η ^ 2 := by ring
      rw [e, h9]
      exact mul_le_mul_of_nonneg_right (h7.trans h8.le) (by positivity)
    have h10 : ErrM ≤ κ / 4 * Vprod (P₀ ∪ Q) :=
      le_trans hErrB (mul_le_mul_of_nonneg_right hε₁b (by rw [hPi]; positivity))
    have h11 : 0 ≤ Vprod (P₀ ∪ Q) := by rw [hPi]; positivity
    have h12 : 2 * Ch * η ^ 3 * Vprod (P₀ ∪ Q) ≤ κ / 2 * Vprod (P₀ ∪ Q) := mul_le_mul_of_nonneg_right h6 h11
    have e2 : κ * Vprod (P₀ ∪ Q) = κ / 2 * Vprod (P₀ ∪ Q) + κ / 4 * Vprod (P₀ ∪ Q) + κ / 4 * Vprod (P₀ ∪ Q) := by ring
    have h13 : U0 * Rp - U0 * Rm = U0 * (Rp - Rm) := by ring
    linarith
  · -- tail independence
    intro J tJ hJr hJ w hw
    have hJpr : ∀ p ∈ J, p.Prime := fun p hp => (hJ p hp).1
    have hNJ : 0 < NJ J := NJ_pos J hJpr
    have hA1H : 1 ≤ A₁ * H := by nlinarith
    have hNJle : NJ J ≤ (A₁ * H) ^ r := NJ_le J r A₁ H hA1H hJr (fun p hp => (hJ p hp).2.1) (fun p _ => by positivity)
    -- H^{-L₀} N_J ≤ e₀
    have hL₀ : (H : ℝ) ^ (-((r : ℝ) + 2)) ≤ e₀ / NJ J := by
      rw [le_div_iff₀ hNJ]
      have h1 : (H : ℝ) ^ (-((r : ℝ) + 2)) * NJ J ≤ (H : ℝ) ^ (-((r : ℝ) + 2)) * (A₁ * H) ^ r :=
        mul_le_mul_of_nonneg_left hNJle (by positivity)
      have h2 : (H : ℝ) ^ (-((r : ℝ) + 2)) * (A₁ * H) ^ r = A₁ ^ r * (H : ℝ) ^ (-(2 : ℝ)) := by
        rw [mul_pow, show ((H : ℝ) ^ r) = (H : ℝ) ^ (r : ℝ) by norm_cast]
        rw [show (H : ℝ) ^ (-((r : ℝ) + 2)) * (A₁ ^ r * (H : ℝ) ^ (r : ℝ))
            = A₁ ^ r * ((H : ℝ) ^ (-((r : ℝ) + 2)) * (H : ℝ) ^ (r : ℝ)) by ring, ← Real.rpow_add hHpos]
        ring_nf
      have h3 : A₁ ^ r * (H : ℝ) ^ (-(2 : ℝ)) ≤ (H : ℝ) * (H : ℝ) ^ (-(2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hHA (by positivity)
      have h4 : (H : ℝ) * (H : ℝ) ^ (-(2 : ℝ)) = (H : ℝ) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_one_add' hHpos.le (by norm_num)]; norm_num
      have h5 : (H : ℝ) ^ (-(1 : ℝ)) ≤ e₀ := by
        rw [he₀]; unfold addErr
        apply Real.rpow_le_rpow_of_exponent_le hH1
        linarith
      linarith
    have hNonJ : ∀ S ∈ w.supp, ¬ IndSupp H Q S →
        boxMean K H (fun x => xS S t x * xS J tJ x) ≤ (Cc * pS S + 2 * e₀) / NJ J := by
      intro S hS hI
      obtain ⟨h1, h2, -, -⟩ := hsupp w hw S hS
      have hmix := (hDH H hHd Q S J t tJ (fun _ => 1) (fun _ => 0) hQ' h1 h2 hJr hJ (fun _ =>
        ⟨le_rfl, by simpa using Real.one_le_rpow hH1 hθ.le⟩)).1 (by
          rw [cellBox_triv]
          have hH0 : 0 < H := by exact_mod_cast hHpos
          exact ⟨fun _ => 0, by unfold box; rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_range]; exact hH0⟩)
      rw [cellBoxMean_triv, cellBoxMean_triv] at hmix
      have h3 := (abs_le.1 hmix).2
      have h4 := hNonT w hw S hS hI
      have h5 : boxMean K H (xS S t) / NJ J ≤ (Cc * pS S + e₀) / NJ J := div_le_div_of_nonneg_right h4 hNJ.le
      have e : (Cc * pS S + 2 * e₀) / NJ J = (Cc * pS S + e₀) / NJ J + e₀ / NJ J := by ring
      linarith
    have hIndJ : ∀ S ∈ w.supp, IndSupp H Q S →
        |boxMean K H (fun x => avoidI P₀ t x * xS S t x * xS J tJ x)
          - boxMean K H (fun x => avoidI P₀ t x * xS S t x) / NJ J| ≤ (A * (pS S * (1 + S.card)) + e₀) / NJ J := by
      intro S hS hI
      have hlev := (hsupp w hw S hS).2.1
      have h := (hEH H hHe P₀ Q t tJ hP₀' hQ').2.1 S hI hlev J hJr hJ
      rw [hA]
      exact ind_term_mixed _ _ _ _ X8 Dl Zi Ce e₀ hNJ (pS_nonneg S) (by positivity) hX80 hDl0 hZi0 hCe0 Cc hCc0 h
    have h := weight_bounds_mixed K H Q P₀ J t tJ w (IndSupp H Q) (fun S => CorrSupp H Q S ∨ BadSupp H Q S)
      A Cc e₀ (Real.log H ^ 2) (Real.log H ^ (-10 : ℝ)) ((H : ℝ) ^ a) hA0 hCc0 he₀0 (by positivity) hNJ
      (hsupp' w hw) hQpr hIndJ (hNonT w hw) hNonJ hMass (by convert hNon)
    have hfin : (A * Real.log H ^ 2 + 2 * Cc * Real.log H ^ (-10 : ℝ) + (H : ℝ) ^ a * (3 * e₀)) / NJ J
        ≤ ε * Vprod (P₀ ∪ Q) / NJ J := by
      apply div_le_div_of_nonneg_right _ hNJ.le
      have := le_trans hErrB (mul_le_mul_of_nonneg_right hε₁c (by rw [hPi]; positivity))
      rw [hErrM] at this
      exact this
    have e : NJ J = ∏ p ∈ J, (p : ℝ) := rfl
    rw [← e]
    exact le_trans h hfin

end MS

end E3

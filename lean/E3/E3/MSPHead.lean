import E3.MSPParts
import E3.HeadConv
import E3.HeadLowerBounds

/-!
# Theorem 10.31 (MS♮), piece P_c: one head test against an independent prefix, equation (4)

A middle test `q ∈ S` is *weak* for the head test `p` if its conditioning ratio
`ord_q 2 / gcd(ord_q 2, lcm(ord_p 2, lcm_{S∖q} ord 2))` is at least `q^{1/(4b)}`, *strong* otherwise.
Weak tests are removed one at a time by BGK on fibres (`iter_count`). A strong test has
`gcd(R_q, ord_p 2) > (ord_q 2)^{1/4}`; these gcds are pairwise coprime divisors of `ord_p 2 ≤ Z₁`,
so there are at most three strong tests and their product is at most `(ord_p 2)^{4b}`. A dense head
test with the strong tests is bounded by the joint Bourgain bound (`mpj`), a sparse one by the
atom lemma.
-/

namespace E3

namespace MSP

open Finset Real E3.MS

/-- `hitProb` as a count at any modulus `M` divisible by `ord_p 2`. -/
lemma hitProb_eq_count (K p M : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hM : 0 < M) (hdvd : ord2 p ∣ M) (t : ℕ → ℕ) :
    hitProb K p t = (((box K M).filter (hit p t)).card : ℝ) / (M : ℝ) ^ K := by
  classical
  have hd := ord2_pos' hp hp2
  rw [count_refine K (ord2 p) M hd hdvd hM (hit p t) (depMod_hit p (ord2 p) t (dvd_refl _))]
  unfold hitProb
  congr 1
  have h := sum_fin_eq_box K (ord2 p) hd (fun x => if hit p t x then (1 : ℝ) else 0)
  rw [sum_box_ite] at h
  rw [← h, Finset.sum_boole]
  simp [hit]

/-- A strong test has a large common rough part with the head order. -/
lemma strong_gcd_big {c' η b : ℝ} {H q : ℕ} (hb : 0 < b) (hmid : IsMid c' η b H q) (hgood : IsGood H q)
    (dp X : ℕ) (hdp : dp ≠ 0) (hX : X ≠ 0) (hcop : Nat.Coprime (roughPart (Ycut H) (ord2 q)) X)
    (hstrong : ¬ (q : ℝ) ^ (1 / (4 * b)) ≤ ((ord2 q / Nat.gcd (ord2 q) (Nat.lcm dp X) : ℕ) : ℝ)) :
    (ord2 q : ℝ) ^ (1 / 4 : ℝ) < (Nat.gcd (roughPart (Ycut H) (ord2 q)) dp : ℝ) := by
  push_neg at hstrong
  set d := ord2 q with hd
  have hd0 : d ≠ 0 := ord2_ne_zero' hmid.1 hmid.2.1
  have hdr : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  set R := roughPart (Ycut H) d with hR
  have hRd : R ∣ d := roughPart_dvd _ _ hd0
  set g := Nat.gcd d (Nat.lcm dp X) with hg
  have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hd0)).ne'
  have hgr : (0 : ℝ) < g := by exact_mod_cast Nat.pos_of_ne_zero hg0
  set u := (d : ℝ) ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hu4 : u ^ 4 = d := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hdr.le]; norm_num
  have hsq : Real.sqrt d = u ^ 2 := by
    rw [Real.sqrt_eq_rpow, hu, ← Real.rpow_natCast, ← Real.rpow_mul hdr.le]; norm_num
  -- ratio < u
  have hratio : (d : ℝ) / g < u := by
    have e : ((d / g : ℕ) : ℝ) = (d : ℝ) / g := Nat.cast_div (Nat.gcd_dvd_left _ _) hgr.ne'
    rw [← e]
    exact lt_of_lt_of_le hstrong (le_of_lt (mid_pow_lt_quarter hb hmid))
  have hg3 : u ^ 3 < g := by
    rw [div_lt_iff₀ hgr] at hratio
    have : u * u ^ 3 < u * g := by rw [← pow_succ', hu4]; linarith
    exact lt_of_mul_lt_mul_left this hu0.le
  -- g ≤ G (d/R)
  have hle := gcd_lcm_le d dp X R hd0 hRd hcop hdp hX
  have hR0 : R ≠ 0 := fun h => hd0 (Nat.eq_zero_of_zero_dvd (h ▸ hRd))
  have hRr : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR0
  have hdR : ((d / R : ℕ) : ℝ) ≤ u ^ 2 := by
    rw [Nat.cast_div hRd hRr.ne', div_le_iff₀ hRr]
    have hgood' : u ^ 2 ≤ R := hsq ▸ hgood
    nlinarith
  set G := Nat.gcd R dp
  have hG : (g : ℝ) ≤ G * u ^ 2 := by
    calc (g : ℝ) ≤ ((G * (d / R) : ℕ) : ℝ) := by exact_mod_cast hle
      _ = G * ((d / R : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G * u ^ 2 := mul_le_mul_of_nonneg_left hdR (Nat.cast_nonneg _)
  have : u ^ 3 < G * u ^ 2 := lt_of_lt_of_le hg3 hG
  have hu2 : 0 < u ^ 2 := by positivity
  have : u * u ^ 2 < G * u ^ 2 := by rw [← pow_succ']; exact this
  exact lt_of_mul_lt_mul_right this hu2.le

lemma prod_dvd_of_coprime_nat (C : Finset ℕ) (G : ℕ → ℕ) (n : ℕ)
    (hcop : (C : Set ℕ).Pairwise (Function.onFun Nat.Coprime G)) (hdvd : ∀ q ∈ C, G q ∣ n) :
    ∏ q ∈ C, G q ∣ n := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert a C ha ih =>
    rw [prod_insert ha]
    have hcop' : (C : Set ℕ).Pairwise (Function.onFun Nat.Coprime G) :=
      hcop.mono (by intro x hx; simp only [coe_insert, Set.mem_insert_iff]; exact Or.inr hx)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (hdvd a (mem_insert_self a C))
      (ih hcop' (fun q hq => hdvd q (mem_insert_of_mem hq)))
    apply Nat.Coprime.prod_right
    intro q hq
    exact hcop (by simp) (by simp [hq]) (fun h => ha (h ▸ hq))

/-- At most three strong tests. -/
lemma strong_card_le (C : Finset ℕ) (G : ℕ → ℕ) (dp : ℕ) (Z : ℝ) (hZ1 : 1 ≤ Z) (hdp : (dp : ℝ) ≤ Z)
    (hdp0 : dp ≠ 0) (hGdvd : ∀ q ∈ C, G q ∣ dp) (hcop : (C : Set ℕ).Pairwise (Function.onFun Nat.Coprime G))
    (hbig : ∀ q ∈ C, Z ^ (1 / 4 : ℝ) < G q) : C.card ≤ 3 := by
  by_contra h
  push_neg at h
  have hne : C.Nonempty := card_pos.1 (by omega)
  have hdvd : ∏ q ∈ C, G q ∣ dp := prod_dvd_of_coprime_nat C G dp hcop hGdvd
  have h1 : ((∏ q ∈ C, G q : ℕ) : ℝ) ≤ dp := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hdp0) hdvd
  have hZ4 : (1 : ℝ) ≤ Z ^ (1 / 4 : ℝ) := Real.one_le_rpow hZ1 (by norm_num)
  have h2 : ∏ _q ∈ C, Z ^ (1 / 4 : ℝ) < ∏ q ∈ C, (G q : ℝ) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => by positivity) hbig hne
  have h3 : Z ≤ ∏ _q ∈ C, Z ^ (1 / 4 : ℝ) := by
    rw [prod_const]
    calc Z = (Z ^ (1 / 4 : ℝ)) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ (Z ^ (1 / 4 : ℝ)) ^ C.card := pow_le_pow_right₀ hZ4 (by omega)
  push_cast at h1
  linarith

/-- The strong tests have product at most `(ord_p 2)^{4b}`. -/
lemma strong_prod_le (C : Finset ℕ) (G : ℕ → ℕ) (dp : ℕ) (b : ℝ) (hb : 0 < b) (hdp0 : dp ≠ 0)
    (hGdvd : ∀ q ∈ C, G q ∣ dp) (hcop : (C : Set ℕ).Pairwise (Function.onFun Nat.Coprime G))
    (hq : ∀ q ∈ C, (q : ℝ) ≤ (G q : ℝ) ^ (4 * b)) :
    ∏ q ∈ C, (q : ℝ) ≤ (dp : ℝ) ^ (4 * b) := by
  have hdvd : ∏ q ∈ C, G q ∣ dp := prod_dvd_of_coprime_nat C G dp hcop hGdvd
  have h1 : ((∏ q ∈ C, G q : ℕ) : ℝ) ≤ dp := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hdp0) hdvd
  calc ∏ q ∈ C, (q : ℝ) ≤ ∏ q ∈ C, (G q : ℝ) ^ (4 * b) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hq
    _ = (∏ q ∈ C, (G q : ℝ)) ^ (4 * b) := (Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _)
    _ ≤ (dp : ℝ) ^ (4 * b) := by
        apply Real.rpow_le_rpow (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) _ (by positivity)
        push_cast at h1; exact h1

lemma pS_eq_inv_prod (S : Finset ℕ) : pS S = 1 / ∏ q ∈ S, (q : ℝ) := by
  unfold pS
  rw [Finset.prod_div_distrib, prod_const_one]

lemma Z1_ge_one (c' : ℝ) (hc : 0 < c') (H : ℕ) : 1 ≤ Z1 c' H := by
  unfold Z1
  apply Real.one_le_exp
  have : 0 ≤ Real.log H := Real.log_natCast_nonneg H
  positivity

/-- **Equation (4)**: one head test against an independent prefix. -/
theorem part_head (hBGK : BGKPrime) (hB : BourgainArbitrary) (hA : AtomLemma) :
    ∀ c' a b : ℝ, 0 < c' → c' < 1 / 3 → 0 < a → a < 1 / 2 → 2 < b →
    ∃ K₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, K₀ ≤ K → Even K → ∀ η : ℝ, 0 < η → η < 1 →
    ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H →
    ∀ (P₀ Q : Finset ℕ) (t : ℕ → ℕ), (∀ p ∈ P₀, IsHead c' H p) → (∀ q ∈ Q, IsMid c' η b H q) →
    ∀ S : Finset ℕ, IndSupp H Q S → (∏ q ∈ S, (q : ℝ)) ≤ (H : ℝ) ^ a → ∀ p ∈ P₀,
      cplxMean K (lcmOrd (insert p S)) (fun x => hitI p t x * xS S t x)
        ≤ C * pS S * (if (p : ℝ) < (ord2 p : ℝ) ^ (4 * b + 5) then 1 / (p : ℝ) else (ord2 p : ℝ) ^ (-4 : ℝ)) := by
  classical
  intro c' a b hc' hc'3 ha ha2 hb
  have hb0 : 0 < b := by linarith
  obtain ⟨K₁, C₁, hC₁, hiter⟩ := iter_count hBGK (1 / (4 * b)) (by positivity)
  obtain ⟨K₂, hmpj⟩ := mpj hB (4 * b + 5) (by linarith) 4
  obtain ⟨K₃, C_A, hat⟩ := hitProb_le_atom hA (4 * b + 5) (by linarith)
  set CA := max C_A 0 with hCA
  have hCA0 : 0 ≤ CA := le_max_right _ _
  refine ⟨K₁ + K₂ + K₃, 32 + 2 * (1 + CA), by positivity, fun K hK hKe η hη hη1 => ?_⟩
  obtain ⟨H₀, hH₀⟩ := recip_small c' a hc' ha (1 / (2 * (C₁ + 1))) (by positivity)
  refine ⟨H₀, fun H hH P₀ Q t hP₀ hQ S hS hprod p hp => ?_⟩
  have hph := hP₀ p hp
  have hpp : p.Prime := hph.1
  have hp2 : p ≠ 2 := hph.2.1
  have hdpZ : (ord2 p : ℝ) ≤ Z1 c' H := hph.2.2
  have hdp0 : ord2 p ≠ 0 := ord2_ne_zero' hpp hp2
  have hdp2 : (2 : ℝ) ≤ ord2 p := by exact_mod_cast two_le_ord2 hpp hp2
  have hSm : ∀ q ∈ S, IsMid c' η b H q := fun q hq => hQ q (hS.1 hq)
  have hSP : ∀ q ∈ S, q.Prime ∧ q ≠ 2 := fun q hq => ⟨(hSm q hq).1, (hSm q hq).2.1⟩
  have hpS : p ∉ S := by
    intro h
    have := (hSm p h).2.2.1
    linarith
  have hiP : ∀ x ∈ insert p S, x.Prime ∧ x ≠ 2 := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨hpp, hp2⟩
    · exact hSP x hx
  set M := lcmOrd (insert p S) with hMdef
  have hM : 0 < M := lcmOrd_pos _ hiP
  have hdvdM : ∀ x ∈ insert p S, ord2 x ∣ M := fun x hx => Finset.dvd_lcm hx
  have hpM : ord2 p ∣ M := hdvdM p (mem_insert_self _ _)
  have hSM : ∀ q ∈ S, ord2 q ∣ M := fun q hq => hdvdM q (mem_insert_of_mem hq)
  rw [cplxMean_eq_count K M hM (fun x => hit p t x ∧ ∀ y ∈ S, hit y t x) _
    (fun x => by rw [hitI_eq, xS_eq_ite, ite_mul_ite])]
  -- weak and strong tests
  set L : ℕ → ℕ := fun q => Nat.lcm (ord2 p) (lcmOrd (S.erase q)) with hLdef
  set wk : ℕ → Prop := fun q => (q : ℝ) ^ (1 / (4 * b)) ≤ ((ord2 q / Nat.gcd (ord2 q) (L q) : ℕ) : ℝ) with hwk
  set W := S.filter wk with hW
  set Cs := S.filter (fun q => ¬ wk q) with hCs
  have hWS : W ⊆ S := filter_subset _ _
  have hCsS : Cs ⊆ S := filter_subset _ _
  have hdisj : Disjoint W Cs := disjoint_filter_filter_not S S wk
  have hunion : W ∪ Cs = S := filter_union_filter_not_eq (p := wk) S
  set E₀ : (Fin K → ℕ) → Prop := fun x => hit p t x ∧ ∀ y ∈ Cs, hit y t x with hE₀
  have hfilt : (box K M).filter (fun x => hit p t x ∧ ∀ y ∈ S, hit y t x)
      = (box K M).filter (fun x => E₀ x ∧ ∀ y ∈ W, hit y t x) := by
    apply filter_congr; intro x _
    simp only [hE₀]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun y hy => h2 y (hCsS hy)⟩, fun y hy => h2 y (hWS hy)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun y hy => ?_⟩
      by_cases hw : wk y
      · exact h3 y (mem_filter.2 ⟨hy, hw⟩)
      · exact h2 y (mem_filter.2 ⟨hy, hw⟩)
  rw [hfilt]
  set D₀ := Nat.lcm (ord2 p) (lcmOrd Cs) with hD₀
  have hCsP : ∀ y ∈ Cs, y.Prime ∧ y ≠ 2 := fun y hy => hSP y (hCsS hy)
  have hD₀pos : 0 < D₀ := Nat.lcm_pos (ord2_pos' hpp hp2) (lcmOrd_pos Cs hCsP)
  have hD₀M : D₀ ∣ M := Nat.lcm_dvd hpM (Finset.lcm_dvd (fun y hy => hSM y (hCsS hy)))
  have hdep : DepMod D₀ E₀ := depMod_and (depMod_hit p D₀ t (Nat.dvd_lcm_left _ _))
    (depMod_hits Cs D₀ t (fun y hy => (Finset.dvd_lcm hy).trans (Nat.dvd_lcm_right _ _)))
  have hWP : ∀ q ∈ W, q.Prime ∧ q ≠ 2 ∧ ord2 q ∣ M := fun q hq =>
    ⟨(hSP q (hWS hq)).1, (hSP q (hWS hq)).2, hSM q (hWS hq)⟩
  have hrat : ∀ q ∈ W, (q : ℝ) ^ (1 / (4 * b)) ≤
      ((ord2 q / Nat.gcd (ord2 q) (Nat.lcm D₀ (lcmOrd (W.erase q))) : ℕ) : ℝ) := by
    intro q hq
    have hqS := hWS hq
    have hwq : wk q := (mem_filter.1 hq).2
    have hLpos : 0 < L q := Nat.lcm_pos (ord2_pos' hpp hp2)
      (lcmOrd_pos _ (fun y hy => hSP y (mem_of_mem_erase hy)))
    have hdvd : Nat.lcm D₀ (lcmOrd (W.erase q)) ∣ L q := by
      apply Nat.lcm_dvd
      · apply Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
        apply Finset.lcm_dvd
        intro y hy
        have hyq : y ≠ q := by
          rintro rfl; exact (mem_filter.1 hy).2 hwq
        exact (Finset.dvd_lcm (mem_erase.2 ⟨hyq, hCsS hy⟩)).trans (Nat.dvd_lcm_right _ _)
      · apply Finset.lcm_dvd
        intro y hy
        exact (Finset.dvd_lcm (mem_erase.2 ⟨ne_of_mem_erase hy, hWS (mem_of_mem_erase hy)⟩)).trans
          (Nat.dvd_lcm_right _ _)
    have hmono := ratio_mono (ord2 q) _ _ (ord2_pos' (hSP q hqS).1 (hSP q hqS).2) hdvd hLpos
    exact hwq.trans (by exact_mod_cast hmono)
  have hit1 := (hiter K (by omega) M D₀ t E₀ W hM hD₀pos hD₀M hWP hdep hrat).1
  -- product over the weak tests
  have hWprod : (∏ q ∈ W, (q : ℝ)) ≤ (H : ℝ) ^ a :=
    (prod_le_of_subset' W S hWS (fun q hq => (hSP q hq).1.one_le)).trans hprod
  have hrec := hH₀ H hH W (fun q hq => mid_gt_Z1 (hSm q (hWS hq))) hWprod
  have hC1s : C₁ * ∑ q ∈ W, 1 / (q : ℝ) ≤ 1 / 2 := by
    calc C₁ * ∑ q ∈ W, 1 / (q : ℝ) ≤ C₁ * (1 / (2 * (C₁ + 1))) := mul_le_mul_of_nonneg_left hrec hC₁
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hprodW := prod_hi_le W C₁ hC₁ (fun q hq => (hSP q (hWS hq)).1.pos) hC1s
  have hprodW2 : ∏ q ∈ W, (1 / (q : ℝ) + C₁ / (q : ℝ) ^ 2) ≤ 2 * pS W := by
    have := pS_nonneg W
    have h0 : 0 ≤ C₁ * ∑ q ∈ W, 1 / (q : ℝ) := mul_nonneg hC₁ (sum_nonneg (fun _ _ => by positivity))
    nlinarith
  -- strong tests
  set G : ℕ → ℕ := fun q => Nat.gcd (roughPart (Ycut H) (ord2 q)) (ord2 p) with hGdef
  have hGbig : ∀ q ∈ Cs, (ord2 q : ℝ) ^ (1 / 4 : ℝ) < G q := by
    intro q hq
    have hqS := hCsS hq
    apply strong_gcd_big hb0 (hSm q hqS) (hS.2.1 q hqS) (ord2 p) (lcmOrd (S.erase q)) hdp0
      (lcmOrd_pos _ (fun y hy => hSP y (mem_of_mem_erase hy))).ne'
    · apply coprime_finset_lcm
      intro y hy
      exact rough_coprime_indep H S hS.2.2 hSP q hqS y (mem_of_mem_erase hy) (Ne.symm (ne_of_mem_erase hy))
    · exact (mem_filter.1 hq).2
  have hGdvd : ∀ q ∈ Cs, G q ∣ ord2 p := fun q _ => Nat.gcd_dvd_right _ _
  have hGcop : (Cs : Set ℕ).Pairwise (Function.onFun Nat.Coprime G) := by
    intro q hq q' hq' hne
    rw [mem_coe, mem_filter] at hq hq'
    have h1 : Nat.Coprime (roughPart (Ycut H) (ord2 q)) (ord2 q') :=
      rough_coprime_indep H S hS.2.2 hSP q hq.1 q' hq'.1 hne
    have h2 : Nat.Coprime (roughPart (Ycut H) (ord2 q)) (roughPart (Ycut H) (ord2 q')) :=
      Nat.Coprime.coprime_dvd_right (roughPart_dvd _ _ (ord2_ne_zero' (hSP q' hq'.1).1 (hSP q' hq'.1).2)) h1
    exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left _ _) h2)
  have hZ1 := Z1_ge_one c' hc' H
  have hZbig : ∀ q ∈ Cs, (Z1 c' H) ^ (1 / 4 : ℝ) < G q := by
    intro q hq
    refine lt_of_lt_of_le ?_ (hGbig q hq).le
    exact Real.rpow_lt_rpow (by linarith) (hSm q (hCsS hq)).2.2.1 (by norm_num)
  have hCscard : Cs.card ≤ 3 := strong_card_le Cs G (ord2 p) (Z1 c' H) hZ1 hdpZ hdp0 hGdvd hGcop hZbig
  have hCsprod : ∏ q ∈ Cs, (q : ℝ) ≤ (ord2 p : ℝ) ^ (4 * b) := by
    apply strong_prod_le Cs G (ord2 p) b hb0 hdp0 hGdvd hGcop
    intro q hq
    have hm := hSm q (hCsS hq)
    have hd0 : (0 : ℝ) ≤ ord2 q := Nat.cast_nonneg _
    have h1 : (ord2 q : ℝ) < (G q : ℝ) ^ (4 : ℝ) := by
      calc (ord2 q : ℝ) = ((ord2 q : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
            rw [← Real.rpow_mul hd0]; norm_num
        _ < (G q : ℝ) ^ (4 : ℝ) := Real.rpow_lt_rpow (by positivity) (hGbig q hq) (by norm_num)
    calc (q : ℝ) ≤ (ord2 q : ℝ) ^ b := hm.2.2.2.2.le
      _ ≤ ((G q : ℝ) ^ (4 : ℝ)) ^ b := Real.rpow_le_rpow hd0 h1.le hb0.le
      _ = (G q : ℝ) ^ (4 * b) := by rw [← Real.rpow_mul (Nat.cast_nonneg _)]
  have hpSsplit : pS S = pS W * pS Cs := by rw [← hunion, pS_union W Cs hdisj]
  have hCs0 : (0 : ℝ) < ∏ q ∈ Cs, (q : ℝ) := prod_pos (fun q hq => by exact_mod_cast (hCsP q hq).1.pos)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hMK : (0 : ℝ) < (M : ℝ) ^ K := by positivity
  have hE0nn : (0 : ℝ) ≤ (((box K M).filter E₀).card : ℝ) := Nat.cast_nonneg _
  have hstep : (((box K M).filter (fun x => E₀ x ∧ ∀ y ∈ W, hit y t x)).card : ℝ)
      ≤ (((box K M).filter E₀).card : ℝ) * (2 * pS W) :=
    hit1.trans (mul_le_mul_of_nonneg_left hprodW2 hE0nn)
  have hpWnn := pS_nonneg W
  rw [div_le_iff₀ hMK]
  split_ifs with hden
  · -- dense head test
    have hpCs : p ∉ Cs := fun h => hpS (hCsS h)
    have hT : ∀ x ∈ insert p Cs, x.Prime ∧ x ≠ 2 ∧ (x : ℝ) < (ord2 x : ℝ) ^ (4 * b + 5) ∧ ord2 x ∣ M := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ⟨hpp, hp2, hden, hpM⟩
      · have hm := hSm x (hCsS hx)
        have hd1 : (1 : ℝ) ≤ ord2 x := by exact_mod_cast ord2_pos' hm.1 hm.2.1
        refine ⟨hm.1, hm.2.1, lt_of_lt_of_le hm.2.2.2.2 ?_, hSM x (hCsS hx)⟩
        exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
    have hcard : (insert p Cs).card ≤ 4 := by rw [card_insert_of_notMem hpCs]; omega
    have hj := hmpj K (by omega) (insert p Cs) M t hcard hM hT
    rw [prod_insert hpCs] at hj
    have hE₀eq : (box K M).filter E₀ = (box K M).filter (fun x => ∀ y ∈ insert p Cs, hit y t x) := by
      apply filter_congr; intro x _; simp only [hE₀, forall_mem_insert]
    rw [← hE₀eq] at hj
    have hpCs' : pS Cs = 1 / ∏ q ∈ Cs, (q : ℝ) := pS_eq_inv_prod Cs
    calc _ ≤ (((box K M).filter E₀).card : ℝ) * (2 * pS W) := hstep
      _ ≤ (2 ^ 4 * (M : ℝ) ^ K / ((p : ℝ) * ∏ q ∈ Cs, (q : ℝ))) * (2 * pS W) :=
          mul_le_mul_of_nonneg_right hj (by positivity)
      _ = 32 * (pS W * pS Cs) * (1 / (p : ℝ)) * (M : ℝ) ^ K := by rw [hpCs']; field_simp; ring
      _ ≤ (32 + 2 * (1 + CA)) * (pS W * pS Cs) * (1 / (p : ℝ)) * (M : ℝ) ^ K := by
          have : 0 ≤ (pS W * pS Cs) * (1 / (p : ℝ)) * (M : ℝ) ^ K :=
            mul_nonneg (mul_nonneg (mul_nonneg hpWnn (pS_nonneg Cs)) (by positivity)) hMK.le
          nlinarith
      _ = (32 + 2 * (1 + CA)) * pS S * (1 / (p : ℝ)) * (M : ℝ) ^ K := by rw [hpSsplit]
  · -- sparse head test
    push_neg at hden
    set D := (ord2 p : ℝ) with hD
    have hD0 : (0 : ℝ) < D := by linarith
    have hD1 : (1 : ℝ) ≤ D := by linarith
    have hsub : (box K M).filter E₀ ⊆ (box K M).filter (hit p t) := by
      intro x hx; rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
    have hhit : (((box K M).filter (hit p t)).card : ℝ) = (M : ℝ) ^ K * hitProb K p t := by
      rw [hitProb_eq_count K p M hpp hp2 hM hpM t]; field_simp
    have hatom := hat K (by omega) hKe p t hpp hp2 (two_le_ord2 hpp hp2)
    have hpinv : 1 / (p : ℝ) ≤ D ^ (-(4 * b + 5)) := by
      rw [Real.rpow_neg hD0.le, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hden
    have hhp : hitProb K p t ≤ (1 + CA) * D ^ (-(4 * b + 5)) := by
      have : C_A * D ^ (-(4 * b + 5)) ≤ CA * D ^ (-(4 * b + 5)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      linarith
    have hpCs' : D ^ (-(4 * b + 5)) ≤ pS Cs * D ^ (-4 : ℝ) := by
      rw [pS_eq_inv_prod Cs]
      have h1 : D ^ (-(4 * b + 5)) = D ^ (-(4 * b)) * D ^ (-4 : ℝ) * D ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hD0, ← Real.rpow_add hD0]; ring_nf
      have h2 : D ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num)
      have h3 : D ^ (-(4 * b)) ≤ 1 / ∏ q ∈ Cs, (q : ℝ) := by
        rw [Real.rpow_neg hD0.le, ← one_div]
        exact one_div_le_one_div_of_le hCs0 hCsprod
      rw [h1]
      have h4 : 0 ≤ D ^ (-(4 * b)) * D ^ (-4 : ℝ) := by positivity
      calc D ^ (-(4 * b)) * D ^ (-4 : ℝ) * D ^ (-1 : ℝ) ≤ D ^ (-(4 * b)) * D ^ (-4 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left h2 h4
        _ ≤ (1 / ∏ q ∈ Cs, (q : ℝ)) * D ^ (-4 : ℝ) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have hE₀le : (((box K M).filter E₀).card : ℝ) ≤ (M : ℝ) ^ K * ((1 + CA) * (pS Cs * D ^ (-4 : ℝ))) := by
      calc (((box K M).filter E₀).card : ℝ) ≤ (((box K M).filter (hit p t)).card : ℝ) :=
            Nat.cast_le.mpr (card_le_card hsub)
        _ = (M : ℝ) ^ K * hitProb K p t := hhit
        _ ≤ (M : ℝ) ^ K * ((1 + CA) * D ^ (-(4 * b + 5))) := mul_le_mul_of_nonneg_left hhp hMK.le
        _ ≤ (M : ℝ) ^ K * ((1 + CA) * (pS Cs * D ^ (-4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpCs' (by positivity)) hMK.le
    have hD4 : 0 ≤ D ^ (-4 : ℝ) := by positivity
    calc _ ≤ (((box K M).filter E₀).card : ℝ) * (2 * pS W) := hstep
      _ ≤ (M : ℝ) ^ K * ((1 + CA) * (pS Cs * D ^ (-4 : ℝ))) * (2 * pS W) :=
          mul_le_mul_of_nonneg_right hE₀le (by positivity)
      _ = 2 * (1 + CA) * ((pS W * pS Cs) * D ^ (-4 : ℝ) * (M : ℝ) ^ K) := by ring
      _ ≤ (32 + 2 * (1 + CA)) * ((pS W * pS Cs) * D ^ (-4 : ℝ) * (M : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg (mul_nonneg (mul_nonneg hpWnn (pS_nonneg Cs)) hD4) hMK.le)
      _ = (32 + 2 * (1 + CA)) * pS S * D ^ (-4 : ℝ) * (M : ℝ) ^ K := by rw [hpSsplit]; ring

end MSP

end E3

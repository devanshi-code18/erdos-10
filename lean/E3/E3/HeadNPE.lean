import E3.HeadNPEAsymp

namespace E3

open Finset Real

set_option maxHeartbeats 2000000 in
/-- **New-prime exclusion** from the atom lemma. -/
theorem newPrimeExclusion (hAtom : AtomLemma) : NewPrimeExclusion := by
  classical
  obtain ⟨K_20, C_20, hat20⟩ := hitProb_le_atom hAtom 20 (by norm_num)
  obtain ⟨B', hB', hMU⟩ := HU.mertensUpper_proof
  refine ⟨K_20, fun K hK hKe B D hB hD => ?_⟩
  set CA := max C_20 0 with hCA
  have hCA0 : 0 ≤ CA := le_max_right _ _
  obtain ⟨U, hU2, hU⟩ := npe_asymp B D CA B' hB hD hCA0
  refine ⟨1, Real.exp (Real.exp U), fun z hz P t hP => ?_⟩
  have hzpos : 0 < z := lt_of_lt_of_le (Real.exp_pos _) hz
  set l := Real.log z with hl
  have hlU : Real.exp U ≤ l := by rw [hl, ← Real.exp_le_exp, Real.exp_log hzpos]; exact hz
  have hlpos : 0 < l := lt_of_lt_of_le (Real.exp_pos _) hlU
  set u := Real.log l with hu
  have huU : U ≤ u := by rw [hu, ← Real.exp_le_exp, Real.exp_log hlpos]; exact hlU
  have hlu : l = Real.exp u := (Real.exp_log hlpos).symm
  obtain ⟨hBu, hmain⟩ := hU u huU
  have hu0 : 0 < u := by linarith
  have hl3 : 3 ≤ l := by
    have := Real.add_one_le_exp u; rw [hlu]; nlinarith [Real.add_one_le_exp (u / 2), Real.exp_pos (u/2),
      show Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) by rw [← Real.exp_add]; ring_nf]
  have hz1 : 1 ≤ z := by
    have := Real.add_one_le_exp l
    rw [Real.exp_log hzpos] at this; linarith
  have hsqrtl : Real.sqrt l = Real.exp (u / 2) := by
    rw [hlu, Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
  set z0 := Real.exp (Real.sqrt l) with hz0
  set Y : ℝ := l ^ B with hY
  have hlogY : Real.log Y = B * u := by rw [hY, Real.log_rpow hlpos]
  have hY1 : 1 < Y := by
    have : 0 < Real.log Y := by rw [hlogY]; linarith
    rw [hY] at this ⊢
    exact (Real.log_pos_iff (by positivity)).1 this
  set σ := 1 / Real.log Y with hσ
  set T := Real.exp (Real.sqrt l / 2) with hT
  have hσ0 : 0 < σ := by rw [hσ, hlogY]; positivity
  have hσ1 : σ < 1 := by rw [hσ, hlogY, div_lt_one (by positivity)]; linarith
  have hT1 : 1 ≤ T := Real.one_le_exp (by positivity)
  set bad := badPart B z P with hbad
  set Sp := bad.filter (fun q : ℕ => ¬ (q : ℝ) < (ord2 q : ℝ) ^ 10) with hSp
  set Dn := bad.filter (fun q : ℕ => (q : ℝ) < (ord2 q : ℝ) ^ 10) with hDn
  have hbadP : bad ⊆ P := filter_subset _ _
  have hPpr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
  -- per-prime bound
  have hper : ∀ q ∈ bad, (1 / (q : ℝ) ≤ (1 + CA) * ((if (q : ℝ) < (ord2 q : ℝ) ^ 10 then 1 / (q : ℝ) else 0) +
        (if (q : ℝ) < (ord2 q : ℝ) ^ 10 then 0 else 1 / (ord2 q : ℝ) ^ 3))) ∧
      hitProb K q t ≤ (1 + CA) * ((if (q : ℝ) < (ord2 q : ℝ) ^ 10 then 1 / (q : ℝ) else 0) +
        (if (q : ℝ) < (ord2 q : ℝ) ^ 10 then 0 else 1 / (ord2 q : ℝ) ^ 3)) := by
    intro q hq
    obtain ⟨hqp, hq2, -, -⟩ := hP q (hbadP hq)
    have hd2 : (2 : ℝ) ≤ ord2 q := by exact_mod_cast two_le_ord2 hqp hq2
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
    have hat := hat20 K hK hKe q t hqp hq2 (two_le_ord2 hqp hq2)
    have hd20 : (ord2 q : ℝ) ^ (-(20 : ℝ)) = 1 / (ord2 q : ℝ) ^ 20 := by
      rw [Real.rpow_neg (by linarith), show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    have hCAt : C_20 * (ord2 q : ℝ) ^ (-(20 : ℝ)) ≤ CA * (1 / (ord2 q : ℝ) ^ 20) := by
      rw [hd20]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hq0 : 0 ≤ 1 / (q : ℝ) := by positivity
    split_ifs with hden
    · have h1 : 1 / (ord2 q : ℝ) ^ 20 ≤ 1 / (q : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (ord2 q : ℝ) ^ 10 ≤ (ord2 q : ℝ) ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      have h2 : CA * (1 / (ord2 q : ℝ) ^ 20) ≤ CA * (1 / (q : ℝ)) := mul_le_mul_of_nonneg_left h1 hCA0
      have e : (1 + CA) * (1 / (q : ℝ) + 0) = 1 / q + CA * (1 / q) := by ring
      rw [e]
      exact ⟨by nlinarith, by linarith⟩
    · push_neg at hden
      have h2 : 1 / (q : ℝ) ≤ 1 / (ord2 q : ℝ) ^ 3 := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (ord2 q : ℝ) ^ 3 ≤ (ord2 q : ℝ) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      have h3 : 1 / (ord2 q : ℝ) ^ 20 ≤ 1 / (ord2 q : ℝ) ^ 3 := by
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by linarith) (by norm_num)
      have h4 : CA * (1 / (ord2 q : ℝ) ^ 20) ≤ CA * (1 / (ord2 q : ℝ) ^ 3) := mul_le_mul_of_nonneg_left h3 hCA0
      have e : (1 + CA) * (0 + 1 / (ord2 q : ℝ) ^ 3) = 1 / (ord2 q : ℝ) ^ 3 + CA * (1 / (ord2 q : ℝ) ^ 3) := by ring
      rw [e]
      have : 0 ≤ CA * (1 / (ord2 q : ℝ) ^ 3) := by positivity
      exact ⟨by linarith, by linarith⟩
  have hsplit : ∀ f : ℕ → ℝ, (∀ q ∈ bad, f q ≤ (1 + CA) * ((if (q : ℝ) < (ord2 q : ℝ) ^ 10 then 1 / (q : ℝ) else 0) +
        (if (q : ℝ) < (ord2 q : ℝ) ^ 10 then 0 else 1 / (ord2 q : ℝ) ^ 3))) →
      ∑ q ∈ bad, f q ≤ (1 + CA) * (∑ q ∈ Dn, 1 / (q : ℝ) + ∑ q ∈ Sp, 1 / (ord2 q : ℝ) ^ 3) := by
    intro f hf
    calc ∑ q ∈ bad, f q ≤ ∑ q ∈ bad, (1 + CA) * ((if (q : ℝ) < (ord2 q : ℝ) ^ 10 then 1 / (q : ℝ) else 0) +
          (if (q : ℝ) < (ord2 q : ℝ) ^ 10 then 0 else 1 / (ord2 q : ℝ) ^ 3)) := sum_le_sum hf
      _ = (1 + CA) * (∑ q ∈ Dn, 1 / (q : ℝ) + ∑ q ∈ Sp, 1 / (ord2 q : ℝ) ^ 3) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
          simp [hDn, hSp]
  -- S1: sparse
  have hz0_2 : 2 ≤ z0 := by
    have := Real.add_one_le_exp (Real.sqrt l)
    have : 1 ≤ Real.sqrt l := by rw [Real.one_le_sqrt]; linarith
    rw [hz0]; linarith
  have hS1 : ∑ q ∈ Sp, 1 / (ord2 q : ℝ) ^ 3 ≤ 2 * Real.exp (-Real.exp (u / 2)) := by
    have hfl : z0 - 1 ≤ (⌊z0⌋₊ : ℝ) := by have := Nat.lt_floor_add_one z0; linarith
    have hm2 : 2 ≤ ⌊z0⌋₊ + 1 := by
      have : 1 ≤ ⌊z0⌋₊ := Nat.le_floor (by norm_num; linarith)
      omega
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => ord2 p) (t := Sp.image ord2)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    calc ∑ d ∈ Sp.image ord2, ∑ p ∈ Sp.filter (fun p => ord2 p = d), 1 / (ord2 p : ℝ) ^ 3
        = ∑ d ∈ Sp.image ord2, ((Sp.filter (fun p => ord2 p = d)).card : ℝ) * (1 / (d : ℝ) ^ 3) := by
          refine sum_congr rfl (fun d _ => ?_)
          rw [Finset.sum_congr rfl (fun p hp => by rw [(mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ Sp.image ord2, (d : ℝ) * (1 / (d : ℝ) ^ 3) := by
          refine sum_le_sum (fun d _ => mul_le_mul_of_nonneg_right ?_ (by positivity))
          have : (Sp.filter (fun p => ord2 p = d)).card ≤ d :=
            le_trans (Finset.card_le_card (fun p hp => by
              simp only [mem_filter] at hp ⊢
              exact ⟨hbadP (mem_filter.1 hp.1).1, hp.2⟩)) (card_ord_eq_le P hPpr d)
          exact_mod_cast this
      _ = ∑ d ∈ Sp.image ord2, 1 / (d : ℝ) ^ 2 := by
          refine sum_congr rfl (fun d hd => ?_)
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
          have hpp := hP p (hbadP (mem_filter.1 hp).1)
          have hd2 : (2 : ℝ) ≤ ord2 p := by exact_mod_cast two_le_ord2 hpp.1 hpp.2.1
          field_simp
      _ ≤ 1 / (((⌊z0⌋₊ + 1 : ℕ) : ℝ) - 1) := by
          apply sum_inv_sq_le _ (⌊z0⌋₊ + 1) hm2
          intro d hd
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
          have hpp := hP p (hbadP (mem_filter.1 hp).1)
          exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 hpp.2.2.1)
      _ = 1 / (⌊z0⌋₊ : ℝ) := by push_cast; ring_nf
      _ ≤ 2 * Real.exp (-Real.exp (u / 2)) := by
          rw [div_le_iff₀ (by linarith), Real.exp_neg, ← hsqrtl]
          have : Real.exp (Real.sqrt l) = z0 := rfl
          rw [this]
          have hz0pos : 0 < z0 := by positivity
          rw [show 2 * z0⁻¹ * (⌊z0⌋₊ : ℝ) = 2 * (⌊z0⌋₊ : ℝ) / z0 by ring, le_div_iff₀ hz0pos]
          linarith
  -- S2: dense bad primes
  set Dimg := Dn.image ord2 with hDimg
  have hDimgprop : ∀ d ∈ Dimg, 1 ≤ d ∧ (d : ℝ) ≤ z ∧ z0 < d ∧ (roughPart Y d : ℝ) < Real.sqrt d := by
    intro d hd
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hd
    have hqb := (mem_filter.1 hq).1
    have hqd := (mem_filter.1 hq).2
    obtain ⟨hqp, hq2, hz0q, hqz⟩ := hP q (hbadP hqb)
    refine ⟨ord2_pos' hqp hq2, hqz, hz0q, ?_⟩
    have hng := (mem_filter.1 hqb).2
    unfold GoodNew at hng
    push_neg at hng
    exact hng hqd
  have hS2a : ∑ q ∈ Dn, 1 / (q : ℝ) ≤ (1 + l) * ∑ d ∈ Dimg, (1 : ℝ) / d := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => ord2 p) (t := Dimg)
      (fun p hp => Finset.mem_image_of_mem _ hp), Finset.mul_sum]
    refine sum_le_sum (fun d hd => ?_)
    obtain ⟨hd1, hdz, -, -⟩ := hDimgprop d hd
    have h1 : ∑ p ∈ Dn.filter (fun p => ord2 p = d), 1 / (p : ℝ) ≤ ∑ p ∈ P.filter (fun p => ord2 p = d), 1 / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [mem_filter] at hp ⊢
        exact ⟨hbadP (mem_filter.1 hp.1).1, hp.2⟩
      · intro _ _ _; positivity
    have h2 := recip_ord_eq_le P hPpr d hd1
    have h3 : Real.log d ≤ l := Real.log_le_log (by exact_mod_cast hd1) hdz
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have h4 : (1 + Real.log d) / d ≤ (1 + l) * (1 / (d : ℝ)) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hdpos.le
    linarith
  have hS2b := sum_recip_split Y z Dimg (fun d hd => ⟨(hDimgprop d hd).1, (hDimgprop d hd).2.1⟩) hz1
  rw [← hl] at hS2b
  have hS2c := rankin_tail ⌊Y⌋₊ σ T hσ0 hσ1 hT1 (Dimg.image (smoothPart Y)) (by
    intro s hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨hd1, -, hz0d, hrough⟩ := hDimgprop d hd
    have hsr := smooth_mul_rough Y d (by omega)
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hsq : 0 < Real.sqrt d := Real.sqrt_pos.2 hdpos
    have hs0 : 0 < smoothPart Y d := by
      rcases Nat.eq_zero_or_pos (smoothPart Y d) with h0 | h0
      · rw [h0, zero_mul] at hsr; omega
      · exact h0
    refine ⟨hs0, smoothPart_smooth Y (by linarith) d, ?_⟩
    have hsrR : (smoothPart Y d : ℝ) * (roughPart Y d : ℝ) = d := by exact_mod_cast hsr
    have h1 : (d : ℝ) < (smoothPart Y d : ℝ) * Real.sqrt d :=
      calc (d : ℝ) = (smoothPart Y d : ℝ) * (roughPart Y d : ℝ) := hsrR.symm
        _ < (smoothPart Y d : ℝ) * Real.sqrt d := mul_lt_mul_of_pos_left hrough (by exact_mod_cast hs0)
    have h2 : Real.sqrt d < smoothPart Y d := by
      have e : (d : ℝ) = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hdpos.le).symm
      rw [e] at h1
      nlinarith
    have h3 : T ≤ Real.sqrt d := by
      rw [hT]
      have e : Real.exp (Real.sqrt l / 2) = Real.sqrt z0 := by
        symm
        rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
        show Real.exp (Real.sqrt l) = Real.exp (Real.sqrt l / 2 + Real.sqrt l / 2)
        congr 1; ring
      rw [e]
      exact Real.sqrt_le_sqrt hz0d.le
    linarith)
  have hY3 : (3 : ℝ) ≤ Y := by
    have h1 : Real.exp 10 ≤ Y := by
      rw [← Real.exp_log (show 0 < Y by linarith)]; exact Real.exp_le_exp.2 (by rw [hlogY]; linarith)
    have h2 : (3 : ℝ) ≤ Real.exp 10 := by
      have := Real.add_one_le_exp (10 : ℝ); linarith
    linarith
  have hS2d := euler_prod_le Y σ hY1 (by rw [hlogY]; linarith) rfl B' (fun S hS => hMU Y S hY3 hS)
  have hloglogY : Real.log (Real.log Y) ≤ |Real.log B| + u := by
    rw [hlogY, Real.log_mul hB.ne' hu0.ne']
    have h1 : Real.log B ≤ |Real.log B| := le_abs_self _
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
    linarith
  have hTσ : T ^ (-σ) = Real.exp (-(Real.exp (u / 2) / (2 * (B * u)))) := by
    rw [hT, ← Real.exp_mul, hσ, hlogY, hsqrtl]; congr 1; field_simp
  have hl2 : (1 + l) ^ 2 ≤ 4 * Real.exp (2 * u) := by
    have h1 : 1 + l ≤ 2 * Real.exp u := by rw [← hlu]; linarith
    have h2 : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
    have h0 : 0 ≤ 1 + l := by linarith
    nlinarith
  set Pz := ∏ ℓ ∈ (Finset.range (⌊Y⌋₊ + 1)).filter Nat.Prime, (1 - (ℓ : ℝ) ^ (σ - 1))⁻¹ with hPz
  have hPznn : 0 ≤ Pz := Finset.prod_nonneg (fun ℓ hℓ => by
    have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (mem_filter.1 hℓ).2.two_le
    have : (ℓ : ℝ) ^ (σ - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    exact inv_nonneg.2 (by linarith))
  have hS2 : ∑ q ∈ Dn, 1 / (q : ℝ) ≤ 4 * Real.exp (2 * u) * Real.exp (-(Real.exp (u / 2) / (2 * (B * u)))) *
      Real.exp (5 / 2 * Real.exp 1 * (|Real.log B| + u + B')) := by
    have hE : Real.exp (5 / 2 * Real.exp 1 * (Real.log (Real.log Y) + B')) ≤
        Real.exp (5 / 2 * Real.exp 1 * (|Real.log B| + u + B')) :=
      Real.exp_le_exp.2 (by nlinarith [Real.exp_pos 1])
    have hsum_nn : 0 ≤ ∑ s ∈ Dimg.image (smoothPart Y), (1 : ℝ) / s := Finset.sum_nonneg (fun _ _ => by positivity)
    have hl0 : 0 ≤ 1 + l := by linarith
    calc ∑ q ∈ Dn, 1 / (q : ℝ) ≤ (1 + l) * ∑ d ∈ Dimg, (1 : ℝ) / d := hS2a
      _ ≤ (1 + l) * ((∑ s ∈ Dimg.image (smoothPart Y), (1 : ℝ) / s) * (1 + l)) :=
          mul_le_mul_of_nonneg_left hS2b hl0
      _ = (1 + l) ^ 2 * ∑ s ∈ Dimg.image (smoothPart Y), (1 : ℝ) / s := by ring
      _ ≤ (1 + l) ^ 2 * (T ^ (-σ) * Pz) := mul_le_mul_of_nonneg_left hS2c (sq_nonneg _)
      _ ≤ (4 * Real.exp (2 * u)) * (Real.exp (-(Real.exp (u / 2) / (2 * (B * u)))) *
            Real.exp (5 / 2 * Real.exp 1 * (|Real.log B| + u + B'))) := by
          rw [hTσ]
          apply mul_le_mul hl2 _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (hS2d.trans hE) (Real.exp_pos _).le
      _ = _ := by ring
  -- conclusion
  have hlD : Real.log z ^ D = Real.exp (D * u) := by
    rw [← hl, Real.rpow_def_of_pos hlpos, ← hu, mul_comm]
  have hfin : (1 + CA) * (∑ q ∈ Dn, 1 / (q : ℝ) + ∑ q ∈ Sp, 1 / (ord2 q : ℝ) ^ 3) ≤ 1 / Real.log z ^ D := by
    rw [hlD, one_div, ← Real.exp_neg]
    calc (1 + CA) * (∑ q ∈ Dn, 1 / (q : ℝ) + ∑ q ∈ Sp, 1 / (ord2 q : ℝ) ^ 3)
        ≤ (1 + CA) * (2 * Real.exp (-Real.exp (u / 2)) +
            4 * Real.exp (2 * u) * Real.exp (-(Real.exp (u / 2) / (2 * (B * u)))) *
              Real.exp (5 / 2 * Real.exp 1 * (|Real.log B| + u + B'))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          linarith
      _ ≤ Real.exp (-(D * u)) := hmain
  exact ⟨(hsplit _ (fun q hq => (hper q hq).1)).trans hfin, (hsplit _ (fun q hq => (hper q hq).2)).trans hfin⟩

end E3

import E3.HUAnalytic
import E3.FibreHit

/-!
# Theorem 10.20 (3b): the upper half of the one-step recurrence

`oneStepUpper_of_inputs`: from `BourgainArbitrary`, `AtomLemma`, `Mertens2`, `Bound5`,
`FibreHit`, `TouchWeight` and `NewPrimeExclusion`, every sufficiently large even `K` satisfies
`OneStepUpper K` (`U(G_z) ≤ U(G_0) V(P_new)(1 + C/(log z)²)`).
-/

namespace E3

namespace HU

open Finset

/-- `(5)` with a constant `C₀` implies `(5)` with any larger constant. -/
lemma bound5_mono_C {K : ℕ} {C₀ C₁ : ℝ} (h : Bound5 K C₀) (hC : C₀ ≤ C₁) : Bound5 K C₁ := by
  intro Z hZ P r hP
  refine le_trans ?_ (h Z hZ P r hP)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hlog : 1 ≤ Real.log (3 * Z) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  exact Real.rpow_le_rpow_of_exponent_le hlog (by linarith)

lemma exp_le_one_add_two_mul (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) : Real.exp u ≤ 1 + 2 * u := by
  have h2 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : 0 < 1 - u := by linarith
  have h5 : Real.exp u * (1 - u) ≤ 1 := by
    calc Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = 1 := h3
  have h6 : (1 + 2 * u) * (1 - u) ≥ 1 := by nlinarith
  nlinarith [Real.exp_pos u]

/-- The final combination of the estimates. -/
lemma final_combine (H U V Vg Pr Ssp Et lam ε Cn : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hCn : 0 ≤ Cn) (hlam0 : 0 ≤ lam) (hlam : lam ≤ Cn * ε)
    (hH : H ≤ Pr * (U + Ssp) + Et) (hPr0 : 0 ≤ Pr) (hPr : Pr ≤ Vg * (1 + ε)) (hVg0 : 0 ≤ Vg)
    (hVg : Vg ≤ V * (1 + 2 * lam)) (hSsp0 : 0 ≤ Ssp) (hSsp : Ssp ≤ ε * U) (hEt : Et ≤ ε * (U * V)) :
    H ≤ (1 + (8 * Cn + 4) * ε) * (U * V) := by
  have h1 : Pr * (U + Ssp) ≤ Vg * (1 + ε) * (U * (1 + ε)) := by
    apply mul_le_mul hPr (by linarith) (by positivity) (by positivity)
  have h2 : Vg * (1 + ε) * (U * (1 + ε)) ≤ V * (1 + 2 * lam) * (1 + ε) * (U * (1 + ε)) := by
    have : 0 ≤ (1 + ε) * (U * (1 + ε)) := by positivity
    nlinarith
  have h3 : (1 + 2 * lam) * (1 + ε) * (1 + ε) ≤ 1 + (8 * Cn + 3) * ε := by
    have hl : 1 + 2 * lam ≤ 1 + 2 * Cn * ε := by linarith
    have hq : (1 + ε) * (1 + ε) ≤ 1 + 3 * ε := by nlinarith
    calc (1 + 2 * lam) * (1 + ε) * (1 + ε) = (1 + 2 * lam) * ((1 + ε) * (1 + ε)) := by ring
      _ ≤ (1 + 2 * Cn * ε) * (1 + 3 * ε) := mul_le_mul hl hq (by positivity) (by positivity)
      _ ≤ 1 + (8 * Cn + 3) * ε := by nlinarith [mul_nonneg hCn hε0, mul_nonneg (mul_nonneg hCn hε0) hε0]
  have h4 : V * (1 + 2 * lam) * (1 + ε) * (U * (1 + ε)) ≤ (1 + (8 * Cn + 3) * ε) * (U * V) := by
    have : V * (1 + 2 * lam) * (1 + ε) * (U * (1 + ε)) = ((1 + 2 * lam) * (1 + ε) * (1 + ε)) * (U * V) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  nlinarith

/-! ## Real-variable estimates for the final step -/

lemma sqrt_rpow (L c : ℝ) (hL : 0 ≤ L) : (2 * Real.sqrt L) ^ c = (2 : ℝ) ^ c * L ^ (c / 2) := by
  rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hL]
  ring_nf

/-- The sparse-removal term is `≤ U₀/L²`. -/
lemma sparse_rel (L c C_A : ℝ) (hL : 1 ≤ L) (hc : 0 ≤ c) (hCA : 0 ≤ C_A)
    (hLbig : (2 : ℝ) ^ (c + 1) * C_A + 1 ≤ L) :
    2 * C_A / (L ^ (c + 10)) ^ 2 ≤ (2 * Real.sqrt L) ^ (-c) * (1 / L ^ 2) := by
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_neg (by positivity), sqrt_rpow L c hL0.le]
  have hY : (L ^ (c + 10)) ^ 2 = L ^ (2 * c + 20) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; ring_nf
  rw [hY]
  have h1 : L ^ (2 * c + 20) = L ^ (c / 2 + 2) * (L ^ ((3 / 2) * c) * L ^ (18 : ℝ)) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; ring_nf
  have h2 : (1 : ℝ) ≤ L ^ ((3 / 2) * c) := Real.one_le_rpow hL (by positivity)
  have h3 : L ≤ L ^ (18 : ℝ) := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ (18 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h4 : L ^ (c / 2 + 2) = L ^ (c / 2) * L ^ 2 := by
    rw [Real.rpow_add hL0]; norm_cast
  have hpos1 : 0 < L ^ (c / 2) := Real.rpow_pos_of_pos hL0 _
  have hpos2 : 0 < (2 : ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) _
  have h2c : (2 : ℝ) ^ (c + 1) = 2 ^ c * 2 := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  rw [h1, h4, div_le_iff₀ (by positivity)]
  have key : 2 * C_A ≤ (2 ^ c * L ^ (c / 2))⁻¹ * (1 / L ^ 2) *
      (L ^ (c / 2) * L ^ 2 * (L ^ ((3 / 2) * c) * L ^ (18 : ℝ))) := by
    have e : (2 ^ c * L ^ (c / 2))⁻¹ * (1 / L ^ 2) * (L ^ (c / 2) * L ^ 2 * (L ^ ((3 / 2) * c) * L ^ (18 : ℝ)))
        = (L ^ ((3 / 2) * c) * L ^ (18 : ℝ)) / 2 ^ c := by field_simp
    rw [e, le_div_iff₀ hpos2]
    have : 2 ^ c * 2 * C_A ≤ L := by rw [← h2c]; linarith
    nlinarith
  exact key

/-- The touching-error term is `≤ U₀ V / L²`. -/
lemma touch_rel (L c Kt Bm Bv : ℝ) (hL : 1 ≤ L) (hc : 0 ≤ c) (hKt : 0 ≤ Kt) (hBv : 0 ≤ Bv)
    (hLbig : Kt * 100 * Real.exp (2 * (Bv + 1)) * (2 : ℝ) ^ c + 1 ≤ L) :
    Kt * L ^ 3 / L ^ (c + 10) ≤ (2 * Real.sqrt L) ^ (-c) * (Real.exp (-2 * (Bv + 1)) * (1 / (10 * L) ^ 2)) * (1 / L ^ 2) := by
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_neg (by positivity), sqrt_rpow L c hL0.le]
  have hpos1 : 0 < L ^ (c / 2) := Real.rpow_pos_of_pos hL0 _
  have hpos2 : 0 < (2 : ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) _
  have hE : Real.exp (-2 * (Bv + 1)) * Real.exp (2 * (Bv + 1)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hEp : 0 < Real.exp (2 * (Bv + 1)) := Real.exp_pos _
  have h1 : L ^ (c + 10) = L ^ (c / 2) * L ^ 7 * (L ^ (c / 2) * L ^ 3) := by
    rw [show c + 10 = c / 2 + 7 + (c / 2 + 3) by ring, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0]
    norm_cast
  have h2 : (1 : ℝ) ≤ L ^ (c / 2) := Real.one_le_rpow hL (by positivity)
  have h3 : L ≤ L ^ 3 := le_self_pow₀ hL (by norm_num)
  rw [h1, div_le_iff₀ (by positivity)]
  have e : (2 ^ c * L ^ (c / 2))⁻¹ * (Real.exp (-2 * (Bv + 1)) * (1 / (10 * L) ^ 2)) * (1 / L ^ 2)
      * (L ^ (c / 2) * L ^ 7 * (L ^ (c / 2) * L ^ 3))
      = Real.exp (-2 * (Bv + 1)) * L ^ 3 * (L ^ (c / 2) * L ^ 3) / (100 * 2 ^ c) := by
    field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have hk : Kt * 100 * 2 ^ c ≤ Real.exp (-2 * (Bv + 1)) * L := by
    have : Kt * 100 * Real.exp (2 * (Bv + 1)) * 2 ^ c ≤ L := by linarith
    have h5 : Kt * 100 * 2 ^ c = (Kt * 100 * Real.exp (2 * (Bv + 1)) * 2 ^ c) * Real.exp (-2 * (Bv + 1)) := by
      rw [mul_comm (Kt * 100 * Real.exp (2 * (Bv + 1)) * 2 ^ c), ← mul_assoc, ← mul_assoc, ← mul_assoc]
      rw [show Real.exp (-2 * (Bv + 1)) * Kt * 100 * Real.exp (2 * (Bv + 1)) * 2 ^ c
        = Kt * 100 * 2 ^ c * (Real.exp (-2 * (Bv + 1)) * Real.exp (2 * (Bv + 1))) by ring, hE, mul_one]
    rw [h5]
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le |>.trans (le_of_eq (mul_comm _ _))
  have hEn : 0 < Real.exp (-2 * (Bv + 1)) := Real.exp_pos _
  have h7 : Kt * L ^ 3 * (100 * 2 ^ c) ≤ Real.exp (-2 * (Bv + 1)) * L * L ^ 3 := by
    have hL3 : 0 ≤ L ^ 3 := by positivity
    calc Kt * L ^ 3 * (100 * 2 ^ c) = (Kt * 100 * 2 ^ c) * L ^ 3 := by ring
      _ ≤ (Real.exp (-2 * (Bv + 1)) * L) * L ^ 3 := mul_le_mul_of_nonneg_right hk hL3
  have h6 : L ≤ L ^ (c / 2) * L ^ 3 := by nlinarith
  calc Kt * L ^ 3 * (100 * 2 ^ c) ≤ Real.exp (-2 * (Bv + 1)) * L * L ^ 3 := h7
    _ ≤ Real.exp (-2 * (Bv + 1)) * (L ^ (c / 2) * L ^ 3) * L ^ 3 := by gcongr
    _ = Real.exp (-2 * (Bv + 1)) * L ^ 3 * (L ^ (c / 2) * L ^ 3) := by ring

/-! ## The main theorem -/

lemma hitProb_nonneg (K p : ℕ) (t : ℕ → ℕ) : 0 ≤ hitProb K p t := by
  unfold hitProb
  exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

set_option maxHeartbeats 1000000 in
/-- **Theorem 10.20 (3b), upper half**, from the upper half of Mertens' estimate. -/
theorem oneStepUpper_core (hB : BourgainArbitrary) (hA : AtomLemma) (hMU : MertensUpper)
    (K_univ : ℕ) (C₀ : ℝ) (h5 : Bound5 K_univ C₀) (hFH : FibreHit) (hTW : TouchWeight)
    (hNPE : NewPrimeExclusion) :
    ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → Even K → OneStepUpper K := by
  obtain ⟨K₁d, C_F, C_T, hCF, hCT, hdet⟩ := det_upper hB hFH hTW
  obtain ⟨K_A, C_A, hCA, hsp⟩ := sparse_old_le hA
  obtain ⟨Bv, hBv, hV⟩ := Vprod_lower hMU
  obtain ⟨Bm, hBm, hmer⟩ := hMU
  obtain ⟨K_N, hNPE'⟩ := hNPE
  refine ⟨max (max K₁d K_A) (max K_N K_univ), fun K hK hKe => ?_⟩
  have hK1 : K₁d ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hKA : K_A ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hKN : K_N ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hKu : K_univ ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
  set c := max C₀ 0 with hcdef
  have hc0 : 0 ≤ c := le_max_right _ _
  have h5K : Bound5 K c := bound5_mono_C (bound5_mono h5 hKu) (le_max_left _ _)
  set B := c + 10 with hBdef
  obtain ⟨C_N', z_N, hN⟩ := hNPE' K hKN hKe B 2 (by positivity) (by norm_num)
  set C_N := max C_N' 0 with hCNdef
  have hCN0 : 0 ≤ C_N := le_max_right _ _
  set Kt := 176 * C_T * (10 + Bm) with hKtdef
  have hKt0 : 0 ≤ Kt := by positivity
  set L₀ := max (max 2 ((1440 * C_F + 2) ^ 2))
    (max (2 * C_N + 1) (max ((2 : ℝ) ^ (c + 1) * C_A + 1) (Kt * 100 * Real.exp (2 * (Bv + 1)) * (2 : ℝ) ^ c + 1)))
    with hL₀def
  refine ⟨8 * C_N + 4, max (Real.exp L₀) z_N, by positivity, fun z hz P t hP => ?_⟩
  classical
  -- sizes
  have hz0 : 0 < z := lt_of_lt_of_le (Real.exp_pos _) (le_trans (le_max_left _ _) hz)
  set L := Real.log z with hLdef
  have hLL₀ : L₀ ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hz0]; exact le_trans (le_max_left _ _) hz
  have hL2 : 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL₀
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLs : (1440 * C_F + 2) ^ 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL₀
  have hLN : 2 * C_N + 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLL₀
  have hLA : (2 : ℝ) ^ (c + 1) * C_A + 1 ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hLL₀
  have hLK : Kt * 100 * Real.exp (2 * (Bv + 1)) * (2 : ℝ) ^ c + 1 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hLL₀
  have hzN : z_N ≤ z := le_trans (le_max_right _ _) hz
  have hzexp : z = Real.exp L := (Real.exp_log hz0).symm
  have hz3 : 3 ≤ z := by rw [hzexp]; linarith [Real.add_one_le_exp L]
  have hz10 : 3 ≤ z ^ 10 := by
    have : z ≤ z ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  set sL := Real.sqrt L with hsLdef
  set z₀ := Real.exp sL with hz₀def
  have hsL : 1440 * C_F + 2 ≤ sL := (Real.le_sqrt (by positivity) hL0.le).2 hLs
  have hsL2 : sL ^ 2 = L := Real.sq_sqrt hL0.le
  have hz₀big : 12 * C_F * L ^ 2 ≤ z₀ := by
    have h1 := Real.pow_div_factorial_le_exp sL (Real.sqrt_nonneg _) 5
    have h5f : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [h5f] at h1
    have h2 : 12 * C_F * L ^ 2 = 12 * C_F * sL ^ 4 := by rw [← hsL2]; ring
    rw [h2]
    have h3 : 0 ≤ sL ^ 4 := by positivity
    have h4 : 12 * C_F * sL ^ 4 ≤ sL ^ 5 / 120 := by
      have : sL ^ 5 / 120 = sL ^ 4 * (sL / 120) := by ring
      rw [this]
      have : 12 * C_F ≤ sL / 120 := by linarith
      nlinarith
    linarith
  have hz₀3 : 3 ≤ z₀ := by have := Real.add_one_le_exp sL; linarith
  have hz₀CF : C_F ≤ z₀ := by have := Real.add_one_le_exp sL; linarith
  set Y := L ^ B with hYdef
  have hY2 : 2 ≤ Y := by
    calc (2 : ℝ) ≤ L := hL2
      _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ B := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  -- the deterministic inequality
  have hdet' := hdet K hK1 B z P t (by linarith) hz10 hz₀CF hP
  set Old := oldPart P z with hOlddef
  set New := newPart P z with hNewdef
  set Good := goodNew B z P with hGooddef
  set Bad := badPart B z New with hBaddef
  set Sold := sparseOld P z Y with hSolddef
  set U₀ := headProb K Old t with hU₀def
  set V := Vprod New with hVdef
  set Vg := Vprod Good with hVgdef
  set Pr := ∏ q ∈ Good, (1 - (1 / (q : ℝ) - C_F / (q : ℝ) ^ 2)) with hPrdef
  set Ssp := ∑ p ∈ Sold, hitProb K p t with hSspdef
  set W := C_T * (1 + Real.log (Real.log (z ^ 10))) / (Y - 1) with hWdef
  set Et := ∑ q ∈ Good, 4 / (q : ℝ) * ((bigPrimes Y q).card * W) with hEtdef
  set lam := ∑ p ∈ Bad, (1 : ℝ) / p with hlamdef
  have hOldP : Old ⊆ P := filter_subset _ _
  have hNewP : New ⊆ P := filter_subset _ _
  have hGoodNew : Good ⊆ New := sdiff_subset
  have hNewprop : ∀ q ∈ New, q.Prime ∧ q ≠ 2 ∧ Real.exp (Real.sqrt (Real.log z)) < ord2 q ∧ (ord2 q : ℝ) ≤ z := by
    intro q hq
    have hqP := hNewP hq
    have h := (mem_filter.1 hq).2
    push_neg at h
    exact ⟨(hP q hqP).1, (hP q hqP).2.1, h, (hP q hqP).2.2⟩
  have hGoodprop : ∀ q ∈ Good, q.Prime ∧ q ≠ 2 ∧ GoodNew B z q ∧ z₀ < ord2 q ∧ (ord2 q : ℝ) ≤ z := by
    intro q hq
    have h1 := (mem_goodNew.1 hq)
    obtain ⟨a, b, c', d⟩ := hNewprop q h1.1
    exact ⟨a, b, h1.2, c', d⟩
  have hL2pos : 0 < L ^ 2 := by positivity
  -- (a) the product of the step factors
  set N := ⌊z₀⌋₊ + 1 with hNdef
  have hN2 : 2 ≤ N := by
    have : 3 ≤ ⌊z₀⌋₊ := Nat.le_floor (by exact_mod_cast hz₀3)
    omega
  have hGoodN : ∀ q ∈ Good, N ≤ q := by
    intro q hq
    obtain ⟨hqp, hq2, _, hz₀q, _⟩ := hGoodprop q hq
    have h1 : ord2 q < q := by
      have := Nat.le_of_dvd (by have := hqp.two_le; omega) (ord2_dvd_sub_one hqp hq2)
      have := hqp.two_le; omega
    have h2 : z₀ < q := lt_trans hz₀q (by exact_mod_cast h1)
    have : ⌊z₀⌋₊ < q := (Nat.floor_lt (by positivity)).2 h2
    omega
  have hPr : Pr ≤ Vg * (1 + 1 / L ^ 2) := by
    have h1 := prod_factor_le Good C_F hCF N hN2 hGoodN
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Vprod_nonneg _ (fun q hq => (hGoodprop q hq).1.one_le)))
    have hN1 : z₀ / 2 ≤ (N : ℝ) - 1 := by
      have := Nat.lt_floor_add_one z₀
      push_cast [hNdef]; linarith
    have hu : 2 * C_F / ((N : ℝ) - 1) ≤ 1 / (3 * L ^ 2) := by
      calc 2 * C_F / ((N : ℝ) - 1) ≤ 2 * C_F / (z₀ / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hN1
        _ = 4 * C_F / z₀ := by field_simp; ring
        _ ≤ 1 / (3 * L ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hu0 : 0 ≤ 2 * C_F / ((N : ℝ) - 1) := by
      apply div_nonneg (by positivity); linarith
    have hu1 : 1 / (3 * L ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : L ≤ L ^ 2 := le_self_pow₀ hL1 (by norm_num); linarith
    calc Real.exp (2 * C_F / ((N : ℝ) - 1)) ≤ 1 + 2 * (2 * C_F / ((N : ℝ) - 1)) :=
          exp_le_one_add_two_mul _ hu0 (hu.trans hu1)
      _ ≤ 1 + 2 * (1 / (3 * L ^ 2)) := by linarith
      _ ≤ 1 + 1 / L ^ 2 := by
          have : 2 * (1 / (3 * L ^ 2)) ≤ 1 / L ^ 2 := by
            rw [show 2 * (1 / (3 * L ^ 2)) = (2 / 3) * (1 / L ^ 2) by field_simp]
            have : 0 ≤ 1 / L ^ 2 := by positivity
            linarith
          linarith
  -- (c) the bad new primes
  have hlam : lam ≤ C_N * (1 / L ^ 2) := by
    have h := (hN z hzN New t hNewprop).1
    have e : Real.log z ^ (2 : ℝ) = L ^ 2 := by rw [hLdef]; norm_cast
    rw [e] at h
    calc lam ≤ C_N' / L ^ 2 := h
      _ ≤ C_N / L ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) hL2pos.le
      _ = C_N * (1 / L ^ 2) := by ring
  have hlam0 : 0 ≤ lam := sum_nonneg (fun p _ => by positivity)
  have hlam_half : lam ≤ 1 / 2 := by
    refine hlam.trans ?_
    have : L ≤ L ^ 2 := le_self_pow₀ hL1 (by norm_num)
    rw [show C_N * (1 / L ^ 2) = C_N / L ^ 2 by ring, div_le_div_iff₀ hL2pos (by norm_num)]
    linarith
  -- (b) good vs all new
  have hVg : Vg ≤ V * (1 + 2 * lam) :=
    Vprod_sdiff_le New Bad (filter_subset _ _) (fun q hq => (hNewprop q hq).1.one_le) hlam_half
  -- lower bound for `U₀`
  have hU₀ : (2 * sL) ^ (-c) ≤ U₀ := by
    have hOld : ∀ p ∈ Old, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z₀ := by
      intro p hp
      exact ⟨(hP p (hOldP hp)).1, (hP p (hOldP hp)).2.1, (mem_filter.1 hp).2⟩
    have h1 := h5K z₀ hz₀3 Old t hOld
    have hLo : (0 : ℝ) < (lcmOrd Old : ℝ) ^ K := by
      have := HU.lcmOrd_pos Old (fun p hp => ⟨(hOld p hp).1, (hOld p hp).2.1⟩)
      have : (0 : ℝ) < lcmOrd Old := by exact_mod_cast this
      positivity
    have h2 : Real.log (3 * z₀) ^ (-c) ≤ U₀ := by
      rw [hU₀def, headProb, le_div_iff₀ hLo]; exact h1
    refine le_trans ?_ h2
    have hlog3 : Real.log (3 * z₀) = Real.log 3 + sL := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have hl3 : Real.log 3 ≤ sL := by
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hpos : 0 < Real.log (3 * z₀) := by
      rw [hlog3]; have := Real.log_pos (show (1 : ℝ) < 3 by norm_num); linarith
    apply Real.rpow_le_rpow_of_nonpos hpos (by rw [hlog3]; linarith) (by linarith)
  have hU₀0 : 0 ≤ U₀ := headProb_nonneg K Old t
  have hV0 : 0 ≤ V := Vprod_nonneg _ (fun q hq => (hNewprop q hq).1.one_le)
  have hsqrt_pos : 0 ≤ (2 * sL) ^ (-c) := by positivity
  -- (d) the old sparse tests
  have hSsp : Ssp ≤ (1 / L ^ 2) * U₀ := by
    have h1 := hsp K hKA hKe Y Sold t hY2 (fun p hp => by
      have hpo := (mem_filter.1 hp)
      have hpP := hOldP hpo.1
      exact ⟨(hP p hpP).1, (hP p hpP).2.1, hpo.2.1, hpo.2.2⟩)
    have h2 := sparse_rel L c C_A hL1 hc0 hCA hLA
    calc Ssp ≤ 2 * C_A / Y ^ 2 := h1
      _ = 2 * C_A / (L ^ (c + 10)) ^ 2 := rfl
      _ ≤ (2 * Real.sqrt L) ^ (-c) * (1 / L ^ 2) := h2
      _ ≤ U₀ * (1 / L ^ 2) := mul_le_mul_of_nonneg_right hU₀ (by positivity)
      _ = (1 / L ^ 2) * U₀ := by ring
  have hSsp0 : 0 ≤ Ssp := sum_nonneg (fun p _ => hitProb_nonneg K p t)
  -- (e) the touching errors
  have hEt : Et ≤ (1 / L ^ 2) * (U₀ * V) := by
    have hlogz10 : Real.log (z ^ 10) = 10 * L := by rw [Real.log_pow]; push_cast; ring
    have h10L : (1 : ℝ) ≤ 10 * L := by linarith
    have hll0 : 0 ≤ Real.log (10 * L) := Real.log_nonneg h10L
    have hll : Real.log (10 * L) ≤ 10 * L := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 * L by linarith); linarith
    have hY1 : Y / 2 ≤ Y - 1 := by linarith
    have hW : W ≤ 22 * C_T * L / Y := by
      rw [hWdef, hlogz10]
      calc C_T * (1 + Real.log (10 * L)) / (Y - 1) ≤ C_T * (11 * L) / (Y / 2) := by
            apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hCT) (by positivity) hY1
        _ = 22 * C_T * L / Y := by field_simp; ring
    have hW0 : 0 ≤ W := by
      rw [hWdef]; apply div_nonneg _ (by linarith)
      rw [hlogz10]; positivity
    have hcard : ∀ q ∈ Good, ((bigPrimes Y q).card : ℝ) ≤ 2 * L := by
      intro q hq
      obtain ⟨hqp, hq2, _, _, hqz⟩ := hGoodprop q hq
      haveI : NeZero q := ⟨hqp.ne_zero⟩
      have hd := ord2_pos_of_odd (hqp.odd_of_ne_two hq2)
      have h1 := card_bigPrimes_le Y q hd.ne'
      have h2 : Real.log (ord2 q) ≤ L := Real.log_le_log (by exact_mod_cast hd) hqz
      have h3 := Real.log_two_gt_d9
      have h4 : Real.log (ord2 q) / Real.log 2 ≤ 2 * L := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ Real.log (ord2 q) := Real.log_nonneg (by exact_mod_cast hd)
        nlinarith
      linarith
    have hsumq : ∑ q ∈ Good, (1 : ℝ) / q ≤ Real.log (10 * L) + Bm := by
      have := hmer (z ^ 10) Good hz10 (fun q hq => by
        obtain ⟨hqp, _, hg, _, hqz⟩ := hGoodprop q hq
        exact ⟨hqp, hg.1.le.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hqz 10)⟩)
      rwa [hlogz10] at this
    have h1 : Et ≤ 8 * L * W * ∑ q ∈ Good, (1 : ℝ) / q := by
      rw [hEtdef, mul_sum]
      apply sum_le_sum
      intro q hq
      have hq0 : (0 : ℝ) < q := by exact_mod_cast (hGoodprop q hq).1.pos
      have := hcard q hq
      calc 4 / (q : ℝ) * ((bigPrimes Y q).card * W) ≤ 4 / (q : ℝ) * (2 * L * W) := by
            apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hW0) (by positivity)
        _ = 8 * L * W * (1 / (q : ℝ)) := by field_simp; ring
    have h2 : Et ≤ Kt * L ^ 3 / Y := by
      have hs0 : 0 ≤ Real.log (10 * L) + Bm := by linarith
      calc Et ≤ 8 * L * W * ∑ q ∈ Good, (1 : ℝ) / q := h1
        _ ≤ 8 * L * (22 * C_T * L / Y) * (Real.log (10 * L) + Bm) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hW (by positivity)) hsumq
              (sum_nonneg (fun q _ => by positivity)) (by positivity)
        _ ≤ 8 * L * (22 * C_T * L / Y) * ((10 + Bm) * L) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith
        _ = Kt * L ^ 3 / Y := by rw [hKtdef]; field_simp; ring
    have h3 := touch_rel L c Kt Bm Bv hL1 hc0 hKt0 hBv hLK
    have hVlow := hV z New hz10 (fun q hq => ⟨(hNewprop q hq).1, (hNewprop q hq).2.1, (hNewprop q hq).2.2.2⟩)
    have hexp : Real.exp (-2 * (Real.log (Real.log (z ^ 10)) + Bv + 1))
        = Real.exp (-2 * (Bv + 1)) * (1 / (10 * L) ^ 2) := by
      rw [hlogz10, show -2 * (Real.log (10 * L) + Bv + 1) = -2 * (Bv + 1) + -(((2 : ℕ) : ℝ) * Real.log (10 * L)) by
        push_cast; ring, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
      ring
    rw [hexp] at hVlow
    calc Et ≤ Kt * L ^ 3 / Y := h2
      _ = Kt * L ^ 3 / L ^ (c + 10) := rfl
      _ ≤ (2 * Real.sqrt L) ^ (-c) * (Real.exp (-2 * (Bv + 1)) * (1 / (10 * L) ^ 2)) * (1 / L ^ 2) := h3
      _ ≤ U₀ * V * (1 / L ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul hU₀ hVlow (by positivity) hU₀0
      _ = (1 / L ^ 2) * (U₀ * V) := by ring
  have hPr0 : 0 ≤ Pr := prod_nonneg (fun q hq => by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hGoodprop q hq).1.one_le
    have hqCF : C_F ≤ q := by
      have := hGoodN q hq
      have : (N : ℝ) ≤ q := by exact_mod_cast this
      have : z₀ < N := by have := Nat.lt_floor_add_one z₀; push_cast [hNdef]; linarith
      linarith
    have : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hq1
    have : 0 ≤ C_F / (q : ℝ) ^ 2 := by positivity
    linarith)
  have hVg0 : 0 ≤ Vg := Vprod_nonneg _ (fun q hq => (hGoodprop q hq).1.one_le)
  have hε1 : 1 / L ^ 2 ≤ 1 := by
    rw [div_le_one hL2pos]; have : L ≤ L ^ 2 := le_self_pow₀ hL1 (by norm_num); linarith
  have hfin := final_combine (headProb K P t) U₀ V Vg Pr Ssp Et lam (1 / L ^ 2) C_N hU₀0 hV0 (by positivity)
    hε1 hCN0 hlam0 hlam hdet' hPr0 hPr hVg0 hVg hSsp0 hSsp hEt
  rw [show (8 * C_N + 4) * (1 / L ^ 2) = (8 * C_N + 4) / L ^ 2 by ring] at hfin
  exact hfin

end HU

end E3

namespace E3

namespace HU

/-- **Theorem 10.20 (3b), upper half.** -/
theorem oneStepUpper_of_inputs (hB : BourgainArbitrary) (hA : AtomLemma) (hM : Mertens2)
    (K_univ : ℕ) (C₀ : ℝ) (h5 : Bound5 K_univ C₀) (hFH : FibreHit) (hTW : TouchWeight)
    (hNPE : NewPrimeExclusion) :
    ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → Even K → OneStepUpper K :=
  oneStepUpper_core hB hA (mertens_upper hM) K_univ C₀ h5 hFH hTW hNPE

/-- **Theorem 10.20 (3b), upper half, with `FibreHit` discharged by `E3.fibreHit` (from BGK).** -/
theorem oneStepUpper_of_inputs_BGK (hB : BourgainArbitrary) (hBGK : BGKPrime) (hA : AtomLemma)
    (hM : Mertens2) (K_univ : ℕ) (C₀ : ℝ) (h5 : Bound5 K_univ C₀) (hTW : TouchWeight)
    (hNPE : NewPrimeExclusion) :
    ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → Even K → OneStepUpper K :=
  oneStepUpper_of_inputs hB hA hM K_univ C₀ h5 (fibreHit hBGK) hTW hNPE

end HU

end E3

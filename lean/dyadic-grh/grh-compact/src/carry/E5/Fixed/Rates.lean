import E5.Fixed.Level

/-!
# Proposition 8.10: from box certificates to the level-set rate
-/

namespace E5

open Real Finset MeasureTheory

/-- the rate check: with `x = tλ − J·0.6931471808 ≥ 0`, `lamN/(2 lamD) ≤ T_8(x)` -/
def rateOK (P : XParams) (lN lD JN JD : ℕ) : Bool :=
  let X : ℤ := (P.tN * lN * JD * 10 ^ 10 : ℕ) - (JN * 6931471808 * P.tD * lD : ℕ)
  let Dx : ℕ := P.tD * lD * JD * 10 ^ 10
  decide (0 ≤ X) && decide (P.lamN * (XK.factorial * Dx ^ XK) ≤ 2 * P.lamD * tayNum (XK + 1) XK X.toNat Dx)

theorem rate_sound (P : XParams) (lN lD JN JD : ℕ) (hlD : 0 < lD) (hJD : 0 < JD) (htD : 0 < P.tD)
    (hlamD : 0 < P.lamD) (h : rateOK P lN lD JN JD = true) :
    (P.lamN : ℝ) / P.lamD / 2 * Real.exp (-((P.tN : ℝ) / P.tD * ((lN : ℝ) / lD))) ≤
      (2 : ℝ) ^ (-((JN : ℝ) / JD)) := by
  unfold rateOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hX, hT⟩ := h
  set X : ℤ := (P.tN * lN * JD * 10 ^ 10 : ℕ) - (JN * 6931471808 * P.tD * lD : ℕ)
  set Dx : ℕ := P.tD * lD * JD * 10 ^ 10
  have hDx : 0 < Dx := by positivity
  have hDx' : (0 : ℝ) < Dx := by exact_mod_cast hDx
  have hXr : ((X.toNat : ℕ) : ℝ) = (X : ℝ) := by
    have : ((X.toNat : ℤ) : ℝ) = (X : ℝ) := by rw [Int.toNat_of_nonneg hX]
    exact_mod_cast this
  set x : ℝ := ((X.toNat : ℕ) : ℝ) / Dx
  have hx0 : 0 ≤ x := by positivity
  have hxe : x = (P.tN : ℝ) / P.tD * ((lN : ℝ) / lD) - (JN : ℝ) / JD * (6931471808 / 10 ^ 10) := by
    simp only [x]; rw [hXr]
    simp only [X, Dx]; push_cast
    field_simp
    ring
  have hl2 := Real.log_two_lt_d9
  have hJ0 : 0 ≤ (JN : ℝ) / JD := by positivity
  have hxle : x ≤ (P.tN : ℝ) / P.tD * ((lN : ℝ) / lD) - (JN : ℝ) / JD * Real.log 2 := by
    rw [hxe]
    have : (JN : ℝ) / JD * Real.log 2 ≤ (JN : ℝ) / JD * (6931471808 / 10 ^ 10) :=
      mul_le_mul_of_nonneg_left (by norm_num at hl2 ⊢; linarith) hJ0
    linarith
  have hTr := tayNum_real (XK + 1) XK X.toNat Dx le_rfl hDx
  have hTe : ∑ i ∈ range (XK + 1), x ^ i / (i.factorial : ℝ) ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx0 _
  -- `lamN/(2 lamD) ≤ T(x)`
  have hT' : ((P.lamN * (XK.factorial * Dx ^ XK) : ℕ) : ℝ) ≤ ((2 * P.lamD * tayNum (XK + 1) XK X.toNat Dx : ℕ) : ℝ) := by
    exact_mod_cast hT
  push_cast at hT'
  have hlam : (P.lamN : ℝ) / P.lamD / 2 ≤ ∑ i ∈ range (XK + 1), x ^ i / (i.factorial : ℝ) := by
    rw [← hTr]
    have hQ : (0 : ℝ) < (XK.factorial : ℝ) * (Dx : ℝ) ^ XK := by positivity
    have hlD' : (0 : ℝ) < P.lamD := by exact_mod_cast hlamD
    rw [div_div, div_le_div_iff₀ (by positivity) hQ]
    linarith
  have h1 : (P.lamN : ℝ) / P.lamD / 2 ≤ Real.exp ((P.tN : ℝ) / P.tD * ((lN : ℝ) / lD) - (JN : ℝ) / JD * Real.log 2) :=
    hlam.trans (hTe.trans (Real.exp_le_exp.2 hxle))
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h2 : Real.exp ((P.tN : ℝ) / P.tD * ((lN : ℝ) / lD) - (JN : ℝ) / JD * Real.log 2) =
      Real.exp ((P.tN : ℝ) / P.tD * ((lN : ℝ) / lD)) * Real.exp (Real.log 2 * -((JN : ℝ) / JD)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2] at h1
  have hE := Real.exp_pos ((P.tN : ℝ) / P.tD * ((lN : ℝ) / lD))
  rw [Real.exp_neg]
  rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ hE]
  linarith

/-- coverage of the phase circle `[−1/2, 1/2]` by the boxes, cell by cell -/
def coverOK (m : ℕ) (boxes : List XParams) : Bool :=
  (List.range (2 * 2 ^ m)).all (fun g' =>
    boxes.any (fun P => decide (P.m = m) && decide (P.pa ≤ (g' : ℤ) - 2 ^ m) && decide ((g' : ℤ) - 2 ^ m + 1 ≤ P.pb)))

theorem cover_sound (m : ℕ) (boxes : List XParams) (h : coverOK m boxes = true) (φ : ℝ)
    (h1 : -(1 / 2) ≤ φ) (h2 : φ ≤ 1 / 2) :
    ∃ P ∈ boxes, φ ∈ Set.Icc ((P.pa : ℝ) / (2 * ((2 ^ P.m : ℕ) : ℝ))) ((P.pb : ℝ) / (2 * ((2 ^ P.m : ℕ) : ℝ))) := by
  unfold coverOK at h
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  set n := 2 ^ m
  have hn : (0 : ℝ) < n := by positivity
  set g : ℤ := min ⌊2 * n * φ⌋ (n - 1)
  have hg1 : -(n : ℤ) ≤ g := by
    apply le_min
    · apply Int.le_floor.2; push_cast; nlinarith
    · have : (1 : ℤ) ≤ n := by exact_mod_cast Nat.one_le_two_pow
      linarith
  have hg2 : g ≤ n - 1 := min_le_right _ _
  have hgs1 : (g : ℝ) ≤ 2 * n * φ := by
    have := Int.floor_le (2 * (n : ℝ) * φ)
    have hgf : g ≤ ⌊2 * (n : ℝ) * φ⌋ := min_le_left _ _
    have : (g : ℝ) ≤ (⌊2 * (n : ℝ) * φ⌋ : ℝ) := by exact_mod_cast hgf
    linarith
  have hgs2 : 2 * n * φ ≤ (g : ℝ) + 1 := by
    rcases min_choice ⌊2 * n * φ⌋ ((n : ℤ) - 1) with hm | hm
    · rw [show g = ⌊2 * n * φ⌋ from hm]; exact (Int.lt_floor_add_one _).le
    · rw [show g = (n : ℤ) - 1 from hm]; push_cast; nlinarith
  set g' : ℕ := (g + n).toNat
  have hg' : (g' : ℤ) = g + n := Int.toNat_of_nonneg (by linarith)
  have hg'lt : g' < 2 * n := by omega
  obtain ⟨P, hP, ⟨hPm, hpa⟩, hpb⟩ := h g' hg'lt
  have hn2 : ((n : ℕ) : ℤ) = 2 ^ m := by simp [n]
  refine ⟨P, hP, ?_, ?_⟩
  · rw [hPm, div_le_iff₀ (by positivity)]
    have : (P.pa : ℝ) ≤ g := by
      have : P.pa ≤ g := by rw [hg'] at hpa; linarith
      exact_mod_cast this
    nlinarith
  · rw [hPm, le_div_iff₀ (by positivity)]
    have : (g : ℝ) + 1 ≤ P.pb := by
      have : g + 1 ≤ P.pb := by rw [hg'] at hpb; linarith
      exact_mod_cast this
    nlinarith

lemma phU_range (L : ℕ) (α : ℝ) : -(1 / 2) ≤ phU L α ∧ phU L α ≤ 1 / 2 := by
  unfold phU
  have h1 := Complex.neg_pi_lt_arg (Uf L α)
  have h2 := Complex.arg_le_pi (Uf L α)
  have hp := Real.pi_pos
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

/-- **Assembly.** Accepted box certificates covering the circle, each passing the rate check, give
`|{α ∈ [0,1) : |U_L(α)| ≥ λL}| ≤ C 2^{−JL}`. -/
theorem level_bound (m : ℕ) (boxes : List XParams) (sig : ℕ → ℕ) (Ef Hf : XParams → ℕ → ℕ) (lo hi : XParams → ℕ)
    (lN lD JN JD : ℕ) (hlD : 0 < lD) (hJD : 0 < JD)
    (hall : ∀ P ∈ boxes, certXOK P sig (Ef P) (Hf P) (lo P) (hi P) = true ∧ rateOK P lN lD JN JD = true)
    (hcov : coverOK m boxes = true) :
    ∃ C : ℝ, ∀ L : ℕ, volume (levelSet L ((lN : ℝ) / lD)) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-((JN : ℝ) / JD) * L)) := by
  classical
  set K : XParams → ℝ := fun P => (2 ^ P.m : ℕ) * ((hi P : ℝ) / lo P) * ((P.lamN : ℝ) / P.lamD / 2) *
    Real.exp ((P.tN : ℝ) / P.tD)
  refine ⟨∑ P ∈ boxes.toFinset, K P, fun L => ?_⟩
  set lam : ℝ := (lN : ℝ) / lD
  have hsub : levelSet L lam ⊆ ⋃ P ∈ boxes.toFinset, boxSet P L lam := by
    intro α hα
    obtain ⟨r1, r2⟩ := phU_range L α
    obtain ⟨P, hP, hφ⟩ := cover_sound m boxes hcov (phU L α) r1 r2
    simp only [Set.mem_iUnion, List.mem_toFinset]
    exact ⟨P, hP, hα, hφ⟩
  have hbox : ∀ P ∈ boxes.toFinset, volume (boxSet P L lam) ≤ ENNReal.ofReal (K P * (2 : ℝ) ^ (-((JN : ℝ) / JD) * L)) := by
    intro P hP
    rw [List.mem_toFinset] at hP
    obtain ⟨hc, hr⟩ := hall P hP
    have hc' := hc
    unfold certXOK at hc'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
    have hlamD : 0 < P.lamD := by have := hc'.1.1.1.1.1.1.1.2; omega
    have hLo : 0 < lo P := by have := hc'.1.1.1.1.1.1.2; omega
    have heOK := hc'.1.1.1.2
    unfold eOK at heOK
    simp only [Bool.and_eq_true, decide_eq_true_eq] at heOK
    have htD : 0 < P.tD := by have := heOK.1.1.2; omega
    have hrate := rate_sound P lN lD JN JD hlD hJD htD hlamD hr
    refine (box_volume P sig (Ef P) (Hf P) (lo P) (hi P) hc L lam).trans (ENNReal.ofReal_le_ofReal ?_)
    set t : ℝ := (P.tN : ℝ) / P.tD
    set lc : ℝ := (P.lamN : ℝ) / P.lamD
    have hlc : 0 ≤ lc := by positivity
    have e1 : (2 ^ P.m : ℕ) * ((hi P : ℝ) / lo P) * lc ^ (L + 1) /
        (Real.exp (-t) * Real.exp (t * (lam * L)) * 2 ^ (L + 1)) =
        K P * (lc / 2 * Real.exp (-(t * lam))) ^ L := by
      have hK : K P = (2 ^ P.m : ℕ) * ((hi P : ℝ) / lo P) * (lc / 2) * Real.exp t := rfl
      rw [hK]
      clear_value lc t
      have hE1 : Real.exp (t * (lam * L)) = Real.exp (t * lam) ^ L := by rw [← Real.exp_nat_mul]; ring_nf
      have hE2 : Real.exp (-(t * lam)) = (Real.exp (t * lam))⁻¹ := Real.exp_neg _
      have hE3 : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg _
      rw [hE1, hE2, hE3, mul_pow, inv_pow, pow_succ, pow_succ, div_pow]
      have := Real.exp_pos t
      have := Real.exp_pos (t * lam)
      have h2 : (lo P : ℝ) ≠ 0 := by positivity
      field_simp
    rw [e1]
    apply mul_le_mul_of_nonneg_left _ (by simp only [K]; positivity)
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hrate L
  calc volume (levelSet L lam) ≤ volume (⋃ P ∈ boxes.toFinset, boxSet P L lam) := measure_mono hsub
    _ ≤ ∑ P ∈ boxes.toFinset, volume (boxSet P L lam) := measure_biUnion_finset_le _ _
    _ ≤ ∑ P ∈ boxes.toFinset, ENNReal.ofReal (K P * (2 : ℝ) ^ (-((JN : ℝ) / JD) * L)) := sum_le_sum hbox
    _ = ENNReal.ofReal (∑ P ∈ boxes.toFinset, K P * (2 : ℝ) ^ (-((JN : ℝ) / JD) * L)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro P hP
        rw [List.mem_toFinset] at hP
        have hc' := (hall P hP).1
        unfold certXOK at hc'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
        simp only [K]; positivity
    _ = ENNReal.ofReal ((∑ P ∈ boxes.toFinset, K P) * (2 : ℝ) ^ (-((JN : ℝ) / JD) * L)) := by rw [sum_mul]

end E5

import E5.Fixed.XCert

/-!
# Proposition 8.10: the level sets of `U(α) = Σ_{a=1}^{L} e(2^a α)` — measure bounds from certificates
-/

namespace E5

open Real Finset MeasureTheory

/-- `U_L(α) = Σ_{a=1}^{L} e(2^a α)` -/
noncomputable def Uf (L : ℕ) (α : ℝ) : ℂ := ∑ a ∈ range L, ee (2 ^ (a + 1) * α)

/-- `{α ∈ [0,1) : |U_L(α)| ≥ λ L}` -/
def levelSet (L : ℕ) (lam : ℝ) : Set ℝ := {α | α ∈ Set.Ico (0 : ℝ) 1 ∧ lam * L ≤ ‖Uf L α‖}

/-- the phase of `U` in turns, in `(−1/2, 1/2]` -/
noncomputable def phU (L : ℕ) (α : ℝ) : ℝ := Complex.arg (Uf L α) / (2 * π)

/-- the part of the level set whose phase lies in the box of `P` -/
def boxSet (P : XParams) (L : ℕ) (lam : ℝ) : Set ℝ :=
  {α | α ∈ levelSet L lam ∧
    phU L α ∈ Set.Icc ((P.pa : ℝ) / (2 * ((2 ^ P.m : ℕ) : ℝ))) ((P.pb : ℝ) / (2 * ((2 ^ P.m : ℕ) : ℝ)))}

lemma ee_re (s : ℝ) : (ee s).re = Real.cos (2 * π * s) := by
  unfold ee
  rw [show 2 * (π : ℂ) * Complex.I * (s : ℂ) = ((2 * π * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- `|U| = Σ_a cos 2π(2^{a+1}α − φ)` with `φ` the phase of `U` -/
lemma norm_U_eq (L : ℕ) (α : ℝ) :
    ‖Uf L α‖ = ∑ a ∈ range L, Real.cos (2 * π * (2 ^ (a + 1) * α - phU L α)) := by
  set z := Uf L α
  have hrot : (ee (-phU L α) * z).re = ‖z‖ := by
    have e1 : ee (-phU L α) = Complex.exp (-(Complex.arg z : ℂ) * Complex.I) := by
      unfold ee phU; congr 1; push_cast; field_simp; rfl
    rw [e1]
    nth_rewrite 2 [← Complex.norm_mul_exp_arg_mul_I z]
    rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    rw [show -(Complex.arg z : ℂ) * Complex.I + (Complex.arg z : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero, mul_one]
    exact Complex.ofReal_re _
  rw [← hrot]
  simp only [z, Uf, mul_sum, Complex.re_sum]
  apply sum_congr rfl; intro a _
  rw [← ee_add, ee_re]; ring_nf

lemma Cm_ge (P : XParams) (y φ : ℝ)
    (hφ : φ ∈ Set.Icc ((P.pa : ℝ) / (2 * ((2 ^ P.m : ℕ) : ℝ))) ((P.pb : ℝ) / (2 * ((2 ^ P.m : ℕ) : ℝ)))) :
    Real.cos (2 * π * (y - φ)) ≤ Cm P y := by
  unfold Cm
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro _ ⟨ψ, _, rfl⟩; exact Real.cos_le_one _
  · exact ⟨φ, hφ, rfl⟩

/-- **Pointwise:** on the box set, `Π_{a≤L} F(2^a α) ≥ e^{−t} e^{tλL}`. -/
theorem box_prod_ge (P : XParams) (L : ℕ) (lam : ℝ) (α : ℝ) (hα : α ∈ boxSet P L lam) :
    Real.exp (-((P.tN : ℝ) / P.tD)) * Real.exp ((P.tN : ℝ) / P.tD * (lam * L)) ≤
      ∏ a ∈ range (L + 1), Fbox P (2 ^ a * α) := by
  obtain ⟨⟨-, hlev⟩, hφ⟩ := hα
  set t : ℝ := (P.tN : ℝ) / P.tD
  have ht0 : 0 ≤ t := by positivity
  set φ := phU L α
  rw [prod_range_succ']
  simp only [pow_zero, one_mul]
  have h1 : Real.exp (t * (lam * L)) ≤ ∏ a ∈ range L, Fbox P (2 ^ (a + 1) * α) := by
    unfold Fbox
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.2
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ ht0
    refine hlev.trans ?_
    rw [norm_U_eq]
    exact sum_le_sum fun a _ => Cm_ge P _ φ hφ
  have h2 : Real.exp (-t) ≤ Fbox P α := by
    unfold Fbox
    apply Real.exp_le_exp.2
    have := (Real.neg_one_le_cos _).trans (Cm_ge P α φ hφ)
    nlinarith
  rw [mul_comm (Real.exp (-t))]
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (prod_nonneg fun a _ => (Real.exp_pos _).le)

/-- **Markov's inequality at witness points** (no measurability needed). -/
theorem volume_le_witness (T : Set ℝ) (hT : T ⊆ Set.Ico 0 1) (b : ℕ) (G : ℝ → ℝ) (hG0 : ∀ x, 0 ≤ G x)
    (c : ℝ) (hc : 0 < c) (hTG : ∀ α ∈ T, c ≤ G α) (B : ℝ)
    (hB : ∀ u : ℕ → ℝ, (∀ k, 0 ≤ u k) → (∀ k, u k < 1) → ∑ k ∈ range (2 ^ b), G ((k + u k) / 2 ^ b) ≤ B) :
    volume T ≤ ENNReal.ofReal (B / (c * 2 ^ b)) := by
  classical
  have h2b : (0 : ℝ) < 2 ^ b := by positivity
  set J : ℕ → Set ℝ := fun k => Set.Ico ((k : ℝ) / 2 ^ b) (((k : ℝ) + 1) / 2 ^ b)
  have hcov : T ⊆ ⋃ k ∈ range (2 ^ b), T ∩ J k := by
    intro α hα
    obtain ⟨h0, h1⟩ := hT hα
    set k := ⌊2 ^ b * α⌋₊
    have hk1 := Nat.floor_le (show 0 ≤ 2 ^ b * α by positivity)
    have hk2 := Nat.lt_floor_add_one (2 ^ b * α)
    simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_range]
    refine ⟨k, ?_, hα, ?_, ?_⟩
    · have : (k : ℝ) < 2 ^ b := by nlinarith
      exact_mod_cast this
    · rw [div_le_iff₀ h2b]; linarith
    · rw [lt_div_iff₀ h2b]; linarith
  set u : ℕ → ℝ := fun k => if h : (T ∩ J k).Nonempty then 2 ^ b * h.some - k else 0
  have hu0 : ∀ k, 0 ≤ u k := by
    intro k; simp only [u]; split_ifs with h
    · have := h.some_mem.2.1; simp only [J] at this; rw [div_le_iff₀ h2b] at this; linarith
    · exact le_rfl
  have hu1 : ∀ k, u k < 1 := by
    intro k; simp only [u]; split_ifs with h
    · have := h.some_mem.2.2; simp only [J] at this; rw [lt_div_iff₀ h2b] at this; linarith
    · norm_num
  have hterm : ∀ k ∈ range (2 ^ b), volume (T ∩ J k) ≤
      ENNReal.ofReal (G ((k + u k) / 2 ^ b) / (c * 2 ^ b)) := by
    intro k _
    by_cases h : (T ∩ J k).Nonempty
    · have hw : ((k : ℝ) + u k) / 2 ^ b = h.some := by
        have hu : u k = 2 ^ b * h.some - k := by simp only [u]; exact dif_pos h
        rw [hu]; field_simp; ring
      rw [hw]
      have hG := hTG _ h.some_mem.1
      calc volume (T ∩ J k) ≤ volume (J k) := measure_mono Set.inter_subset_right
        _ = ENNReal.ofReal (1 / 2 ^ b) := by
            simp only [J]; rw [Real.volume_Ico]; congr 1; field_simp; ring
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            rw [div_le_div_iff₀ h2b (by positivity)]; nlinarith
    · rw [Set.not_nonempty_iff_eq_empty.1 h, measure_empty]; exact bot_le
  calc volume T ≤ volume (⋃ k ∈ range (2 ^ b), T ∩ J k) := measure_mono hcov
    _ ≤ ∑ k ∈ range (2 ^ b), volume (T ∩ J k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ range (2 ^ b), ENNReal.ofReal (G ((k + u k) / 2 ^ b) / (c * 2 ^ b)) := sum_le_sum hterm
    _ = ENNReal.ofReal (∑ k ∈ range (2 ^ b), G ((k + u k) / 2 ^ b) / (c * 2 ^ b)) :=
        (ENNReal.ofReal_sum_of_nonneg fun k _ => by have := hG0 ((k + u k) / 2 ^ b); positivity).symm
    _ ≤ ENNReal.ofReal (B / (c * 2 ^ b)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← sum_div]
        exact div_le_div_of_nonneg_right (hB u hu0 hu1) (by positivity)

lemma prod_reflectF (F : ℝ → ℝ) (x : ℝ) (b : ℕ) :
    ∏ a ∈ range b, F (2 ^ a * (x / 2 ^ b)) = ∏ i ∈ range b, F (x / 2 ^ (i + 1)) := by
  rw [← prod_range_reflect]
  apply prod_congr rfl; intro j hj
  have hj' : j < b := mem_range.1 hj
  congr 1
  have hb : (2 : ℝ) ^ b = 2 ^ (b - 1 - j) * 2 ^ (j + 1) := by rw [← pow_add]; congr 1; omega
  rw [hb]; field_simp

/-- **The box bound.** `|box set| ≤ n (hHi/hLo) λ^{L+1} e^t e^{−tλL} / 2^{L+1}`. -/
theorem box_volume (P : XParams) (sig E h : ℕ → ℕ) (hLo hHi : ℕ) (hc : certXOK P sig E h hLo hHi = true)
    (L : ℕ) (lam : ℝ) :
    volume (boxSet P L lam) ≤ ENNReal.ofReal ((2 ^ P.m : ℕ) * ((hHi : ℝ) / hLo) * ((P.lamN : ℝ) / P.lamD) ^ (L + 1) /
      (Real.exp (-((P.tN : ℝ) / P.tD)) * Real.exp ((P.tN : ℝ) / P.tD * (lam * L)) * 2 ^ (L + 1))) := by
  apply volume_le_witness (boxSet P L lam) (fun α hα => hα.1.1) (L + 1)
    (fun α => ∏ a ∈ range (L + 1), Fbox P (2 ^ a * α))
    (fun x => prod_nonneg fun a _ => (Real.exp_pos _).le) _ (by positivity)
    (fun α hα => box_prod_ge P L lam α hα)
  intro u hu0 hu1
  have := certX_sound P sig E h hLo hHi hc (L + 1) u hu0 hu1
  refine le_trans (le_of_eq ?_) this
  unfold BvarF
  apply sum_congr rfl; intro k _
  exact prod_reflectF (Fbox P) _ _

end E5

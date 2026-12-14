import E3.HeadDimOne

/-!
# The head has dimension one in the box model, given head transfer

The transfer estimate is an explicit hypothesis. Its absolute error is absorbed
uniformly by the Mertens lower bound for the reference product.
-/

namespace E3

/-- The head order cutoff at box scale `H`. -/
noncomputable def boxHeadCutoff (δ : ℝ) (H : ℕ) : ℝ :=
  Real.exp (Real.log (H : ℝ) ^ δ)

/-- The additive comparison between box and complete head survival, uniform in
head primes, targets, and box lengths between `H/2` and `H`. -/
def BoxHeadTransfer (K : ℕ) (δ : ℝ) : Prop :=
  ∃ H₀ : ℕ, ∀ H E : ℕ, H₀ ≤ H → (H : ℝ) / 2 ≤ (E : ℝ) → E ≤ H →
    ∀ (P : Finset ℕ) (t : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ boxHeadCutoff δ H) →
      |boxMean K E (avoidI P t) - headProb K P t| ≤ 1 / Real.log (H : ℝ) ^ 3

/-- For any positive factor `ε`, the head transfer error is eventually bounded
by `ε * Vprod P`, uniformly over all sets below the head cutoff. -/
theorem boxHead_error_le {δ ε : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → 2 ≤ boxHeadCutoff δ H ∧
      ∀ P : Finset ℕ,
        (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ boxHeadCutoff δ H) →
        1 / Real.log (H : ℝ) ^ 3 ≤ ε * Vprod P := by
  obtain ⟨B, _, hB⟩ := HU.Vprod_lower HU.mertensUpper_proof
  let A : ℝ := Real.exp (-2 * (B + 1)) / 100
  have hA : 0 < A := by dsimp [A]; positivity
  let M : ℝ := max 1 (1 / (ε * A))
  refine ⟨⌈Real.exp M⌉₊, fun H hH => ?_⟩
  let L : ℝ := Real.log (H : ℝ)
  have hML : M ≤ L := by
    have h := Real.log_le_log (Real.exp_pos M) (Nat.ceil_le.mp hH)
    simpa only [L, Real.log_exp] using h
  have hL : 1 ≤ L := (le_max_left _ _).trans hML
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hpow : L ^ δ ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL hδ₁
  have hz : 2 ≤ boxHeadCutoff δ H := calc
    2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    _ ≤ boxHeadCutoff δ H := Real.exp_le_exp.mpr (Real.one_le_rpow hL hδ.le)
  refine ⟨hz, fun P hP => ?_⟩
  have hz10 : 3 ≤ (boxHeadCutoff δ H) ^ 10 := calc
    (3 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hz _
  have hlog : Real.log ((boxHeadCutoff δ H) ^ 10) = 10 * L ^ δ := by
    norm_num [boxHeadCutoff, Real.log_pow, L]
  have hloglog : Real.log (Real.log ((boxHeadCutoff δ H) ^ 10)) ≤ Real.log (10 * L) := by
    rw [hlog]
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hrecip : A / L ^ 2 ≤ Vprod P := calc
    A / L ^ 2 = Real.exp (-2 * (Real.log (10 * L) + B + 1)) := by
      have hpos : 0 < 10 * L := by positivity
      symm
      rw [show -2 * (Real.log (10 * L) + B + 1) =
        -2 * (B + 1) - 2 * Real.log (10 * L) by ring, Real.exp_sub, two_mul (Real.log (10 * L)),
        Real.exp_add, Real.exp_log hpos]
      dsimp [A]
      field_simp [hLp.ne']; ring
    _ ≤ Real.exp (-2 * (Real.log (Real.log ((boxHeadCutoff δ H) ^ 10)) + B + 1)) :=
      Real.exp_le_exp.mpr (by linarith only [hloglog])
    _ ≤ Vprod P := hB (boxHeadCutoff δ H) P hz10 hP
  have hmul : 1 ≤ (ε * A) * L := by
    have h : 1 / (ε * A) ≤ L := (le_max_right _ _).trans hML
    simpa only [mul_comm L (ε * A)] using (div_le_iff₀ (mul_pos hε hA)).mp h
  calc
    1 / Real.log (H : ℝ) ^ 3 = 1 / L ^ 3 := rfl
    _ ≤ (ε * A) / L ^ 2 := by
      apply (div_le_div_iff₀ (by positivity : 0 < L ^ 3) (by positivity : 0 < L ^ 2)).mpr
      calc
        1 * L ^ 2 ≤ ((ε * A) * L) * L ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg L)
        _ = (ε * A) * L ^ 3 := by ring
    _ = ε * (A / L ^ 2) := by ring
    _ ≤ ε * Vprod P := mul_le_mul_of_nonneg_left hrecip hε.le

/-- The fixed-`K` box comparison. The complete-model constants `c, C` become
`c/2, 2*C`. Since this is uniform at the head cutoff, the same threshold works
for primes with orders at most any smaller cutoff. -/
theorem headDimOne_box_bounds {K : ℕ} {δ c C : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1 / 3) (hc : 0 < c) (hC : 0 < C)
    (hhead : ∀ z : ℝ, 2 ≤ z → ∀ (P : Finset ℕ) (t : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z) →
      c * Vprod P ≤ headProb K P t ∧ headProb K P t ≤ C * Vprod P)
    (htransfer : BoxHeadTransfer K δ) :
    ∃ H₀ : ℕ, ∀ H E : ℕ, H₀ ≤ H → (H : ℝ) / 2 ≤ (E : ℝ) → E ≤ H →
      ∀ (P : Finset ℕ) (t : ℕ → ℕ),
        (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ boxHeadCutoff δ H) →
        (c / 2) * Vprod P ≤ boxMean K E (avoidI P t) ∧
          boxMean K E (avoidI P t) ≤ (2 * C) * Vprod P := by
  have hε : 0 < min (c / 2) C := lt_min (by positivity) hC
  obtain ⟨H₁, h₁⟩ := boxHead_error_le hδ (by linarith : δ ≤ 1) hε
  obtain ⟨H₂, h₂⟩ := htransfer
  refine ⟨max H₁ H₂, fun H E hH hE₁ hE₂ P t hP => ?_⟩
  obtain ⟨hz, herr⟩ := h₁ H ((le_max_left _ _).trans hH)
  have hV : 0 ≤ Vprod P := Vprod_nonneg P (fun p hp => (hP p hp).1.pos)
  have herrL := (herr P hP).trans (mul_le_mul_of_nonneg_right (min_le_left (c / 2) C) hV)
  have herrU := (herr P hP).trans (mul_le_mul_of_nonneg_right (min_le_right (c / 2) C) hV)
  obtain ⟨hlo, hhi⟩ := hhead (boxHeadCutoff δ H) hz P t hP
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp (h₂ H E ((le_max_right _ _).trans hH) hE₁ hE₂ P t hP)
  exact ⟨by linarith only [hlo, hdlo, herrL], by linarith only [hhi, hdhi, herrU]⟩

/-- Box-model dimension one. The constants can be chosen before the cutoff
exponent, with only the box threshold depending on that exponent. -/
def HeadDimOneBox : Prop :=
  ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → Even K → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 / 3 → ∃ H₀ : ℕ,
      ∀ H E : ℕ, H₀ ≤ H → (H : ℝ) / 2 ≤ (E : ℝ) → E ≤ H →
        ∀ (P : Finset ℕ) (t : ℕ → ℕ),
          (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ boxHeadCutoff δ H) →
          c * Vprod P ≤ boxMean K E (avoidI P t) ∧ boxMean K E (avoidI P t) ≤ C * Vprod P

/-- Passage from complete-model dimension one to box-model dimension one,
conditional on the stated additive transfer. -/
theorem headDimOneBox_of_transfer (hHead : HeadDimOne)
    (hTransfer : ∀ (K : ℕ) (δ : ℝ), Even K → 0 < δ → δ < 1 / 3 → BoxHeadTransfer K δ) :
    HeadDimOneBox := by
  obtain ⟨K₁, hHead⟩ := hHead
  refine ⟨K₁, fun K hK hEven => ?_⟩
  obtain ⟨c, C, hc, hC, hhead⟩ := hHead K hK hEven
  refine ⟨c / 2, 2 * C, by positivity, by positivity, fun δ hδ hδ₁ => ?_⟩
  exact headDimOne_box_bounds hδ hδ₁ hc hC hhead (hTransfer K δ hEven hδ hδ₁)

end E3

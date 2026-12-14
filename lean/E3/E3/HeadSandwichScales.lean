import E3.MSnatPieces

/-!
# Eventual scales for the head sandwich

The floor eventually exceeds any fixed cutoff. The sandwich budget grows
slower than every positive power of the box scale. The resulting transport
and Fourier errors are bounded by the middle-sieve interface's additive error.
-/

namespace E3.MS

open Filter
open scoped Topology

/-- Integer head order cutoff. -/
noncomputable def sandwichZ (c' : ℝ) (H : ℕ) : ℕ := ⌊Z1 c' H⌋₊

/-- The head sandwich budget at the integer cutoff. -/
noncomputable def sandwichB (C c' : ℝ) (H : ℕ) : ℝ :=
  Real.exp (C * Real.log (sandwichZ c' H : ℝ) ^ 3)

private theorem tendsto_nat_real : Tendsto (fun H : ℕ => (H : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private theorem tendsto_log_nat : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_nat_real

private theorem tendsto_Z1 {c' : ℝ} (hc' : 0 < c') : Tendsto (Z1 c') atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hc').comp tendsto_log_nat)

private theorem eventually_rpow_ge {s : ℝ} (hs : 0 < s) (D : ℝ) :
    ∀ᶠ H : ℕ in atTop, D ≤ (H : ℝ) ^ s :=
  ((tendsto_rpow_atTop hs).comp tendsto_nat_real).eventually_ge_atTop D

private theorem sandwichZ_le (c' : ℝ) (H : ℕ) : (sandwichZ c' H : ℝ) ≤ Z1 c' H :=
  Nat.floor_le (Real.exp_pos _).le

/-- The floored cutoff tends to infinity, stated for an arbitrary fixed cutoff. -/
theorem sandwichZ_eventually_ge {c' : ℝ} (hc' : 0 < c') (N : ℕ) :
    ∀ᶠ H : ℕ in atTop, N ≤ sandwichZ c' H := by
  filter_upwards [(tendsto_Z1 hc').eventually_ge_atTop (N : ℝ)] with H hH
  exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr hH

/-- Replacing the real cutoff by its floor costs at most a factor of two. -/
theorem sandwichZ_inv_eventually {c' : ℝ} (hc' : 0 < c') :
    ∀ᶠ H : ℕ in atTop, (1 : ℝ) / sandwichZ c' H ≤ 2 / Z1 c' H := by
  filter_upwards [(tendsto_Z1 hc').eventually_ge_atTop (2 : ℝ)] with H hH
  have hfloor : Z1 c' H < (sandwichZ c' H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhalf : Z1 c' H / 2 ≤ (sandwichZ c' H : ℝ) := by linarith only [hH, hfloor]
  calc
    (1 : ℝ) / sandwichZ c' H ≤ 1 / (Z1 c' H / 2) :=
      one_div_le_one_div_of_le (by linarith only [hH]) hhalf
    _ = 2 / Z1 c' H := by ring

/-- The inverse head cutoff is eventually smaller than every negative power of the logarithm. -/
theorem Z1_inv_eventually_le_log_rpow {c' m : ℝ} (hc' : 0 < c') (hm : 0 < m) :
    ∀ᶠ H : ℕ in atTop, 1 / Z1 c' H ≤ Real.log (H : ℝ) ^ (-m) := by
  have hsmall := tendsto_log_nat.eventually
    ((isLittleO_log_rpow_atTop hc').bound (show 0 < (1 : ℝ) / m by positivity))
  filter_upwards [tendsto_log_nat.eventually_ge_atTop 1, hsmall] with H hH h
  let L : ℝ := Real.log (H : ℝ)
  have hLp : 0 < L := zero_lt_one.trans_le hH
  change ‖Real.log L‖ ≤ (1 / m) * ‖L ^ c'‖ at h
  rw [Real.norm_of_nonneg (Real.log_nonneg hH),
    Real.norm_of_nonneg (Real.rpow_nonneg hLp.le _), div_mul_eq_mul_div] at h
  have hlog : Real.log L * m ≤ L ^ c' := by
    simpa only [one_mul] using (le_div_iff₀ hm).mp h
  change 1 / Real.exp (L ^ c') ≤ L ^ (-m)
  rw [one_div, ← Real.exp_neg, Real.rpow_def_of_pos hLp (-m)]
  exact Real.exp_le_exp.mpr (by linarith only [hlog])

private theorem eventually_exp_log_rpow_le {s C θ : ℝ} (hs : s < 1) (hθ : 0 < θ) :
    ∀ᶠ H : ℕ in atTop, Real.exp (C * Real.log (H : ℝ) ^ s) ≤ (H : ℝ) ^ θ := by
  have hsmall := ((tendsto_rpow_atTop (sub_pos.mpr hs)).comp tendsto_log_nat).eventually_ge_atTop
    (C / θ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), tendsto_log_nat.eventually_ge_atTop 1, hsmall]
    with H hH hlog h
  have hHp : (0 : ℝ) < H := by exact_mod_cast (zero_lt_one.trans_le hH)
  let L : ℝ := Real.log (H : ℝ)
  have hLp : 0 < L := zero_lt_one.trans_le hlog
  have hC : C ≤ L ^ (1 - s) * θ := (div_le_iff₀ hθ).mp h
  have hb : C * L ^ s ≤ L * θ := calc
    C * L ^ s ≤ (L ^ (1 - s) * θ) * L ^ s :=
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hLp.le _)
    _ = (L ^ (1 - s) * L ^ s) * θ := by ring
    _ = L * θ := by rw [← Real.rpow_add hLp, sub_add_cancel, Real.rpow_one]
  rw [Real.rpow_def_of_pos hHp]
  exact Real.exp_le_exp.mpr hb

/-- The logarithm of the integer cutoff is eventually at least one. -/
theorem sandwich_logZ_eventually_ge_one {c' : ℝ} (hc' : 0 < c') :
    ∀ᶠ H : ℕ in atTop, 1 ≤ Real.log (sandwichZ c' H : ℝ) := by
  filter_upwards [sandwichZ_eventually_ge hc' ⌈Real.exp 1⌉₊] with H hH
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (Nat.ceil_le.mp hH)

/-- The integer cutoff, independently of the budget, is smaller than any positive power of `H`. -/
theorem sandwichZ_eventually_le_rpow {c' θ : ℝ} (hc'₁ : c' < 1) (hθ : 0 < θ) :
    ∀ᶠ H : ℕ in atTop, (sandwichZ c' H : ℝ) ≤ (H : ℝ) ^ θ := by
  filter_upwards [eventually_exp_log_rpow_le (C := 1) hc'₁ hθ] with H h
  exact (sandwichZ_le c' H).trans (by simpa only [Z1, one_mul] using h)

/-- The sandwich budget is eventually at most any positive power of `H`. -/
theorem sandwichB_eventually_le_rpow {C c' θ : ℝ} (hC : 0 ≤ C) (hc' : 0 < c')
    (hc'₁ : c' < 1 / 3) (hθ : 0 < θ) :
    ∀ᶠ H : ℕ in atTop, sandwichB C c' H ≤ (H : ℝ) ^ θ := by
  have hsmall := eventually_exp_log_rpow_le (C := C) (s := 3 * c') (by linarith) hθ
  filter_upwards [sandwichZ_eventually_ge hc' 1, tendsto_log_nat.eventually_ge_atTop 1, hsmall]
    with H hZ hL hH
  have hZ₁ : (1 : ℝ) ≤ sandwichZ c' H := by exact_mod_cast hZ
  have hlog := Real.log_le_log (zero_lt_one.trans_le hZ₁) (sandwichZ_le c' H)
  rw [Z1, Real.log_exp] at hlog
  have hLp : 0 ≤ Real.log (H : ℝ) := zero_le_one.trans hL
  have hpow : (Real.log (H : ℝ) ^ c') ^ (3 : ℕ) = Real.log (H : ℝ) ^ (3 * c') := by
    rw [mul_comm (3 : ℝ) c', Real.rpow_mul hLp, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (Real.log_nonneg hZ₁) hlog 3).trans_eq hpow) hC)).trans hH

/-- A transport bound with the factor of two already reserved for a box of length `H/2`. -/
theorem sandwich_transport_doubled_eventually (K : ℕ) {C c' a : ℝ} (hC : 0 ≤ C)
    (hc' : 0 < c') (hc'₁ : c' < 1 / 3) (ha : a < 1 / 2) :
    ∀ᶠ H : ℕ in atTop,
      40 * ((K : ℝ) + 1) * (sandwichB C c' H) ^ 2 * (H : ℝ) ^ a / (H : ℝ) ≤ addErr a H := by
  let g : ℝ := (1 - 2 * a) / 4
  have hg : 0 < g := by dsimp [g]; linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ), sandwichB_eventually_le_rpow hC hc' hc'₁ hg,
    eventually_rpow_ge hg (40 * ((K : ℝ) + 1))] with H hH hB hK
  have hHp : (0 : ℝ) < H := by exact_mod_cast (zero_lt_one.trans_le hH)
  have hB₀ : 0 ≤ sandwichB C c' H := (Real.exp_pos _).le
  calc
    _ ≤ (H : ℝ) ^ g * ((H : ℝ) ^ g) ^ 2 * (H : ℝ) ^ a / (H : ℝ) := by gcongr
    _ = (H : ℝ) ^ (g + (g + g) + a - 1) := by
      rw [Real.rpow_sub hHp, Real.rpow_one, Real.rpow_add hHp, Real.rpow_add hHp,
        Real.rpow_add hHp, pow_two]
    _ = addErr a H := by unfold addErr; congr 1; dsimp [g]; ring

/-- The same eventual transport bound for every length `E ≥ H/2`, including `E = H`. -/
theorem sandwich_transport_eventually (K : ℕ) {C c' a : ℝ} (hC : 0 ≤ C)
    (hc' : 0 < c') (hc'₁ : c' < 1 / 3) (ha : a < 1 / 2) :
    ∀ᶠ H : ℕ in atTop, ∀ E : ℕ, (H : ℝ) / 2 ≤ (E : ℝ) →
      20 * ((K : ℝ) + 1) * (sandwichB C c' H) ^ 2 * (H : ℝ) ^ a / (E : ℝ) ≤ addErr a H := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    sandwich_transport_doubled_eventually K hC hc' hc'₁ ha] with H hH hdouble
  intro E hE
  have hHp : (0 : ℝ) < H := by exact_mod_cast (zero_lt_one.trans_le hH)
  calc
    _ ≤ 20 * ((K : ℝ) + 1) * (sandwichB C c' H) ^ 2 * (H : ℝ) ^ a / ((H : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hE
    _ = 40 * ((K : ℝ) + 1) * (sandwichB C c' H) ^ 2 * (H : ℝ) ^ a / (H : ℝ) := by ring
    _ ≤ addErr a H := hdouble

/-- The Fourier error for exponent `r+3`, including the factor `(A₁ H)^r`. -/
theorem sandwich_tail_eventually (r : ℕ) {C c' a A₁ : ℝ} (hC : 0 ≤ C)
    (hc' : 0 < c') (hc'₁ : c' < 1 / 3) (ha : a < 1 / 2) (hA₁ : 0 ≤ A₁) :
    ∀ᶠ H : ℕ in atTop,
      (sandwichB C c' H + ((sandwichZ c' H : ℝ) + 1) ^ 2) *
        (H : ℝ) ^ (-((r + 3 : ℕ) : ℝ)) * (A₁ * (H : ℝ)) ^ r ≤ addErr a H / 10 := by
  have hZsmall := sandwichZ_eventually_le_rpow (c' := c') (by linarith) zero_lt_one
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    sandwichB_eventually_le_rpow hC hc' hc'₁ zero_lt_one, hZsmall,
    eventually_rpow_ge (by norm_num : 0 < (1 : ℝ) / 2) (50 * A₁ ^ r)] with H hH hB hZ hA
  have hH₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHp : (0 : ℝ) < H := zero_lt_one.trans_le hH₁
  have hZH : (sandwichZ c' H : ℝ) ≤ H := by simpa only [Real.rpow_one] using hZ
  have hBH : sandwichB C c' H ≤ H := by simpa only [Real.rpow_one] using hB
  have hH₂ : (H : ℝ) ≤ (H : ℝ) ^ 2 := by
    simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hH₁ hHp.le
  have hquad := pow_le_pow_left₀ (by positivity : 0 ≤ (sandwichZ c' H : ℝ) + 1)
    (show (sandwichZ c' H : ℝ) + 1 ≤ 2 * (H : ℝ) by linarith only [hZH, hH₁]) 2
  have hsum : sandwichB C c' H + ((sandwichZ c' H : ℝ) + 1) ^ 2 ≤ 5 * (H : ℝ) ^ 2 := by
    nlinarith only [hBH, hH₂, hquad]
  have hpow : (H : ℝ) ^ (-((r + 3 : ℕ) : ℝ)) * (A₁ * (H : ℝ)) ^ r =
      A₁ ^ r / (H : ℝ) ^ 3 := by
    rw [Real.rpow_neg hHp.le, Real.rpow_natCast, mul_pow, pow_add]
    have hHr : (H : ℝ) ^ r ≠ 0 := (pow_pos hHp r).ne'
    field_simp [hHp.ne', hHr]
  have hhalf : (H : ℝ) ^ (1 / 2 : ℝ) / (H : ℝ) = (H : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [show (-(1 / 2 : ℝ)) = (1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hHp, Real.rpow_one]
  calc
    _ = (sandwichB C c' H + ((sandwichZ c' H : ℝ) + 1) ^ 2) * (A₁ ^ r / (H : ℝ) ^ 3) := by
      rw [mul_assoc, hpow]
    _ ≤ (5 * (H : ℝ) ^ 2) * (A₁ ^ r / (H : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = 5 * A₁ ^ r / (H : ℝ) := by field_simp [hHp.ne']
    _ ≤ (H : ℝ) ^ (-(1 / 2 : ℝ)) / 10 := by
      have h := div_le_div_of_nonneg_right hA hHp.le
      rw [hhalf] at h
      calc
        _ = (50 * A₁ ^ r / (H : ℝ)) / 10 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num)
    _ ≤ addErr a H / 10 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact Real.rpow_le_rpow_of_exponent_le hH₁ (by linarith)

/-- Every positive inverse power of `H` is eventually bounded by the inverse cube of its logarithm. -/
theorem rpow_neg_eventually_le_log_neg_three {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, (H : ℝ) ^ (-ε) ≤ Real.log (H : ℝ) ^ (-3 : ℝ) := by
  have hsmall := tendsto_nat_real.eventually
    ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) hε).bound (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [tendsto_log_nat.eventually_ge_atTop 1, hsmall] with H hL h
  have hLp : 0 < Real.log (H : ℝ) := zero_lt_one.trans_le hL
  have hlog3 := Real.rpow_pos_of_pos hLp (3 : ℝ)
  have hp : Real.log (H : ℝ) ^ (3 : ℝ) ≤ (H : ℝ) ^ ε := by
    simpa only [one_mul, Real.norm_of_nonneg hlog3.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg H) ε)] using h
  rw [Real.rpow_neg (Nat.cast_nonneg H), Real.rpow_neg hLp.le]
  simpa only [one_div] using one_div_le_one_div_of_le hlog3 hp

/-- All bounds for the head sandwich hold beyond a common natural threshold. -/
theorem headSandwichScales (K r N : ℕ) {C c' a θ A₁ : ℝ} (hC : 0 ≤ C)
    (hc' : 0 < c') (hc'₁ : c' < 1 / 3) (ha : a < 1 / 2) (hθ : 0 < θ) (hA₁ : 0 ≤ A₁) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      1 ≤ H ∧ N ≤ sandwichZ c' H ∧
      (1 : ℝ) / sandwichZ c' H ≤ 2 / Z1 c' H ∧
      1 / Z1 c' H ≤ Real.log (H : ℝ) ^ (-8 : ℝ) ∧
      1 ≤ Real.log (sandwichZ c' H : ℝ) ∧ (sandwichZ c' H : ℝ) ≤ (H : ℝ) ^ θ ∧
      sandwichB C c' H ≤ (H : ℝ) ^ θ ∧
      (∀ E : ℕ, (H : ℝ) / 2 ≤ (E : ℝ) →
        20 * ((K : ℝ) + 1) * (sandwichB C c' H) ^ 2 * (H : ℝ) ^ a / (E : ℝ) ≤ addErr a H) ∧
      (sandwichB C c' H + ((sandwichZ c' H : ℝ) + 1) ^ 2) *
        (H : ℝ) ^ (-((r + 3 : ℕ) : ℝ)) * (A₁ * (H : ℝ)) ^ r ≤ addErr a H / 10 := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1 : ℕ), sandwichZ_eventually_ge hc' N,
    sandwichZ_inv_eventually hc', Z1_inv_eventually_le_log_rpow hc' (by norm_num : 0 < (8 : ℝ)),
    sandwich_logZ_eventually_ge_one hc', sandwichZ_eventually_le_rpow (c' := c') (by linarith) hθ,
    sandwichB_eventually_le_rpow hC hc' hc'₁ hθ, sandwich_transport_eventually K hC hc' hc'₁ ha,
    sandwich_tail_eventually r hC hc' hc'₁ ha hA₁]
    with H hH hN hInv hInvLog hLog hZ hB hTransport hTail
  exact ⟨hH, hN, hInv, hInvLog, hLog, hZ, hB, hTransport, hTail⟩

end E3.MS

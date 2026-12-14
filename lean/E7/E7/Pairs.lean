import E7.KorobovGen

/-!
# E7 / Lemma 10.15 (`lem:barriers-pairs`): pairs of primes, one of small order

Paper v23, Lemma 10.15: `q ≠ q'` odd primes, `d = ord_q(2) ≤ H`, `d' = ord_{q'}(2)`,
`g = 2^d mod q'`, `d'' = ord_{q'}(g) = d'/gcd(d,d')`, `J = ⌈H/d⌉`, `q' ∤ t'`,
`Σ = Σ_{a<H} e(t2^a/q + t'2^a/q')`. Then
(a) `|Σ| ≤ d(J/d'' + 1 + log q')√q'`;
(b) `|Σ|² ≤ d[H + d(J²/d'' + J) + J²(d/d' + 1 + log q')√q']`.
Consequences (in the coordinator-corrected form, see the E7 report of 14 Dec 2026): with
`q' ≤ AH`, `d' ≥ √q'·H^{2η}`, for `H ≥ H₀(A, η)`:
(a) if `d'' ≥ 2√q'H^η` and `d ≤ H^{1/2−2η}/(√A log H)` then `|Σ| ≤ H^{1−η}`
    (the condition on `d''` is automatic for `d ≤ H^η/2`);
(b) if `d'' ≥ H^{2η}` and `√(AH)H^{2η} log H ≤ d ≤ H^{1−2η}` then `|Σ| ≤ 3H^{1−η}`.

This file: (a), the identity for `d''`, the automatic case, and consequence (a).
Tier T1 (kernel), via `E7.KorobovGen.korobov_gen` (Korobov for any unit ratio).
-/

open Finset Complex BigOperators E7.Char E7.Korobov Filter

namespace E7.Pairs

open E7.KorobovGen (ordB korobov_gen ordB_pos)

/-- `J_r = ⌈(H − r)/d⌉` -/
def Jr (H d r : ℕ) : ℕ := (H + d - 1 - r) / d

/-- `a = r + dj` decomposition of `[0, H)` -/
lemma sum_decomp (f : ℕ → ℂ) (H d : ℕ) (hd : 0 < d) (_hdH : d ≤ H) :
    ∑ a ∈ range H, f a = ∑ r ∈ range d, ∑ j ∈ range (Jr H d r), f (r + d * j) := by
  rw [Finset.sum_sigma']
  apply Finset.sum_bij' (fun a _ => (⟨a % d, a / d⟩ : Σ _ : ℕ, ℕ)) (fun x _ => x.1 + d * x.2)
  · intro a ha
    simp only [mem_range] at ha
    simp only [mem_sigma, mem_range]
    refine ⟨Nat.mod_lt a hd, ?_⟩
    unfold Jr
    apply (Nat.le_div_iff_mul_le hd).mpr
    have h1 := Nat.div_add_mod a d
    have h2 : a % d < d := Nat.mod_lt a hd
    have e : (a / d + 1) * d = d * (a / d) + d := by ring
    rw [e]; omega
  · intro x hx
    simp only [mem_sigma, mem_range] at hx
    obtain ⟨h1, h2⟩ := hx
    unfold Jr at h2
    have h3 : (x.2 + 1) * d ≤ H + d - 1 - x.1 := (Nat.le_div_iff_mul_le hd).mp h2
    have e : (x.2 + 1) * d = d * x.2 + d := by ring
    rw [e] at h3
    simp only [mem_range]
    omega
  · intro a _
    exact Nat.mod_add_div a d
  · intro x hx
    simp only [mem_sigma, mem_range] at hx
    have h1 : (x.1 + d * x.2) % d = x.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1]
    have h2 : (x.1 + d * x.2) / d = x.2 := by
      rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hx.1, zero_add]
    rw [h1, h2]
  · intro a _; simp only; rw [Nat.mod_add_div]

lemma Jr_le (H d r : ℕ) : Jr H d r ≤ (H + d - 1) / d := Nat.div_le_div_right (by omega)

/-- the `q`-part is `d`-periodic in the exponent -/
lemma q_part (q : ℕ) (t : ℤ) (x : ℝ) (r j : ℕ) :
    ee (t * 2 ^ (r + ordT q * j) / q + x) = ee (t * 2 ^ r / q + x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show r + ordT q * (j + 1) = (r + ordT q * j) + ordT q by ring, term_periodic, ih]

/-- `d'' = d'/gcd(d', d)` -/
lemma dpp_eq (q' d : ℕ) (hd : d ≠ 0) :
    ordB q' (2 ^ d) = ordT q' / Nat.gcd (ordT q') d := by
  unfold ordB ordT
  push_cast
  exact orderOf_pow' _ hd

lemma ordB_le (m β : ℕ) (hm : 0 < m) : ordB m β ≤ m := by
  haveI : NeZero m := ⟨hm.ne'⟩
  unfold ordB
  calc orderOf (β : ZMod m) ≤ Fintype.card (ZMod m) := orderOf_le_card_univ
    _ = m := ZMod.card m

/-- **Lemma 10.15 (a).** `|Σ| ≤ d(J/d'' + 1 + log q')√q'`. -/
theorem pairs_a (q q' : ℕ) (hq : q.Prime) (hq' : q'.Prime) (hq2 : q ≠ 2) (hq'2 : q' ≠ 2)
    (H : ℕ) (hdH : ordT q ≤ H) (t t' : ℤ) (ht' : ¬ (q' : ℤ) ∣ t') :
    ‖∑ a ∈ range H, ee (t * 2 ^ a / q + t' * 2 ^ a / q')‖ ≤
      ordT q * (((H + ordT q - 1) / ordT q : ℕ) / (ordB q' (2 ^ ordT q) : ℝ) + 1 + Real.log q') *
        Real.sqrt q' := by
  set d := ordT q
  set d'' := ordB q' (2 ^ d)
  set J := (H + d - 1) / d
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hq'odd : Odd q' := hq'.odd_of_ne_two hq'2
  have hd : 0 < d := ordT_pos hqodd
  have hq'0 : 0 < q' := hq'.pos
  have hβ : Nat.Coprime (2 ^ d) q' := Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr hq'odd)
  have hdpp : 0 < d'' := ordB_pos hq'0 hβ
  rw [sum_decomp _ H d hd hdH]
  -- each inner sum
  have hinner : ∀ r ∈ range d, ‖∑ j ∈ range (Jr H d r), ee (t * 2 ^ (r + d * j) / q + t' * 2 ^ (r + d * j) / q')‖ ≤
      (J / (d'' : ℝ) + 1 + Real.log q') * Real.sqrt q' := by
    intro r _
    have e : ∀ j, ee (t * 2 ^ (r + d * j) / q + t' * 2 ^ (r + d * j) / q') =
        ee (t * 2 ^ r / q) * ee (((t' * 2 ^ r : ℤ) : ℝ) * (((2 ^ d : ℕ) : ℤ) : ℝ) ^ j / q') := by
      intro j
      rw [q_part, ← ee_add]
      congr 1
      push_cast
      rw [pow_add, pow_mul]
      ring
    simp_rw [e]
    rw [← Finset.mul_sum, norm_mul, norm_ee, one_mul]
    have hcop : IsCoprime (t' * 2 ^ r) (q' : ℤ) := by
      apply IsCoprime.mul_left
      · exact ((Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hq').irreducible).mpr ht').symm
      · apply IsCoprime.pow_left
        have : IsCoprime ((2 : ℕ) : ℤ) (q' : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_two_left).mpr hq'odd)
        simpa using this
    have hK := korobov_gen q' (2 ^ d) hq'0 hβ (t' * 2 ^ r) hcop (Jr H d r)
    refine hK.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h1 : ((Jr H d r / d'' : ℕ) : ℝ) ≤ J / (d'' : ℝ) := by
      calc ((Jr H d r / d'' : ℕ) : ℝ) ≤ (Jr H d r : ℝ) / d'' := Nat.cast_div_le
        _ ≤ J / (d'' : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast Jr_le H d r
    have h2 : Real.log d'' ≤ Real.log q' :=
      Real.log_le_log (by exact_mod_cast hdpp) (by exact_mod_cast ordB_le q' _ hq'0)
    linarith
  calc ‖∑ r ∈ range d, ∑ j ∈ range (Jr H d r), ee (t * 2 ^ (r + d * j) / q + t' * 2 ^ (r + d * j) / q')‖
      ≤ ∑ r ∈ range d, ‖∑ j ∈ range (Jr H d r), ee (t * 2 ^ (r + d * j) / q + t' * 2 ^ (r + d * j) / q')‖ :=
        norm_sum_le _ _
    _ ≤ ∑ r ∈ range d, (J / (d'' : ℝ) + 1 + Real.log q') * Real.sqrt q' := Finset.sum_le_sum hinner
    _ = d * ((J / (d'' : ℝ) + 1 + Real.log q') * Real.sqrt q') := by simp
    _ = _ := by ring

/-- the automatic case: `d ≤ H^η/2` and `d' ≥ √q'H^{2η}` give `d'' ≥ 2√q'H^η` -/
lemma automatic (q q' : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (H η : ℝ) (hH : 0 < H)
    (hd : (ordT q : ℝ) ≤ H ^ η / 2) (hd' : Real.sqrt q' * H ^ (2 * η) ≤ ordT q') :
    2 * Real.sqrt q' * H ^ η ≤ ordB q' (2 ^ ordT q) := by
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hd0 : 0 < ordT q := ordT_pos hqodd
  have hd0r : (0:ℝ) < ordT q := by exact_mod_cast hd0
  -- d'' = d'/gcd(d', d) ≥ d'/d
  have hge : (ordT q' : ℝ) / ordT q ≤ ordB q' (2 ^ ordT q) := by
    rw [dpp_eq q' (ordT q) hd0.ne']
    have hg : Nat.gcd (ordT q') (ordT q) ≤ ordT q := Nat.le_of_dvd hd0 (Nat.gcd_dvd_right _ _)
    have hg0 : 0 < Nat.gcd (ordT q') (ordT q) := Nat.gcd_pos_of_pos_right _ hd0
    have hdiv : (ordT q' : ℝ) / Nat.gcd (ordT q') (ordT q) = ((ordT q' / Nat.gcd (ordT q') (ordT q) : ℕ) : ℝ) := by
      rw [Nat.cast_div (Nat.gcd_dvd_left _ _) (by exact_mod_cast hg0.ne')]
    rw [← hdiv]
    apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hg0) (by exact_mod_cast hg)
  have hHη : 0 < H ^ η := Real.rpow_pos_of_pos hH η
  have h2η : H ^ (2 * η) = H ^ η * H ^ η := by rw [two_mul, Real.rpow_add hH]
  calc 2 * Real.sqrt q' * H ^ η = Real.sqrt q' * H ^ (2 * η) / (H ^ η / 2) := by
        rw [h2η]; field_simp
    _ ≤ (ordT q' : ℝ) / ordT q := by
        apply div_le_div₀ (by positivity) hd' hd0r hd
    _ ≤ _ := hge

lemma fin_ineq (H d u : ℝ) (hu : 16 ≤ u) (hH : 0 ≤ H) (hd : d ≤ 3 * H / 4) :
    ((H + d) * u + 4 * H) * u ≤ H * (2 * u * u) := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : (H - d) * u ≥ (H / 4) * u := mul_le_mul_of_nonneg_right (by linarith) hu0
  have h2 : (H - d) * u * u ≥ (H / 4) * u * u := mul_le_mul_of_nonneg_right h1 hu0
  have h3 : (H / 4) * u * u ≥ (H / 4) * u * 16 :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  nlinarith

/-- **Lemma 10.15, consequence (a)**, corrected form: for every `A > 0` and `η > 0` there is
`H₀` such that for `H ≥ H₀`, if `q' ≤ AH`, `d' ≥ √q'·H^{2η}`, `d'' ≥ 2√q'·H^η` and
`d ≤ H^{1/2−2η}/(√A·log H)`, then `|Σ| ≤ H^{1−η}`. -/
theorem pairs_cons_a (A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ (q q' : ℕ), q.Prime → q'.Prime → q ≠ 2 → q' ≠ 2 → q ≠ q' →
      ∀ t t' : ℤ, ¬ (q' : ℤ) ∣ t' →
      (q' : ℝ) ≤ A * H → Real.sqrt q' * (H : ℝ) ^ (2 * η) ≤ ordT q' →
      2 * Real.sqrt q' * (H : ℝ) ^ η ≤ ordB q' (2 ^ ordT q) →
      (ordT q : ℝ) ≤ (H : ℝ) ^ ((1:ℝ) / 2 - 2 * η) / (Real.sqrt A * Real.log H) →
      ‖∑ a ∈ range H, ee (t * 2 ^ a / q + t' * 2 ^ a / q')‖ ≤ (H : ℝ) ^ (1 - η) := by
  -- H₀: H^{−η} ≤ 1/8, H ≥ 4, log H ≥ 1 + |log A|
  obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
    |>.eventually_ge_atTop 16)
  obtain ⟨H₂, hH₂⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    |>.eventually_ge_atTop (1 + |Real.log A|))
  refine ⟨max (max H₁ H₂) 4, fun H hH q q' hq hq' hq2 hq'2 hqq' t t' ht' hq'A hd' hdpp hdle => ?_⟩
  have hH4 : 4 ≤ H := le_of_max_le_right hH
  have hHr : (4:ℝ) ≤ H := by exact_mod_cast hH4
  have hH0 : (0:ℝ) < H := by linarith
  have hHη : (16:ℝ) ≤ (H : ℝ) ^ η := hH₁ H (le_trans (le_max_left _ _) (le_of_max_le_left hH))
  have hlogH : 1 + |Real.log A| ≤ Real.log H := hH₂ H (le_trans (le_max_right _ _) (le_of_max_le_left hH))
  have hlog0 : 0 < Real.log H := by have := abs_nonneg (Real.log A); linarith
  set d := ordT q
  set d'' := ordB q' (2 ^ d)
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hd0 : 0 < d := ordT_pos hqodd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd0
  have hq'3 : (3:ℝ) ≤ q' := by
    have := hq'.two_le
    have : 3 ≤ q' := by omega
    exact_mod_cast this
  have hsqA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  -- d ≤ H^{1/2} (so d ≤ H)
  have hHhalf : (H : ℝ) ^ ((1:ℝ) / 2 - 2 * η) ≤ (H : ℝ) ^ ((1:ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hAH : 3 ≤ A * H := hq'3.trans hq'A
  -- √A log H ≥ 1 (from AH ≥ 3 and log H ≥ 1 + |log A| ≥ ...): we only need d ≤ H
  have hdH : d ≤ H := by
    have h1 : (d : ℝ) * (Real.sqrt A * Real.log H) ≤ (H : ℝ) ^ ((1:ℝ) / 2) := by
      rw [le_div_iff₀ (by positivity)] at hdle; linarith
    -- √A·log H ≥ √(3/H)·1, and H^{1/2} = √H, so d ≤ H/√3 ≤ H
    have hsq : Real.sqrt (3 / H) ≤ Real.sqrt A := Real.sqrt_le_sqrt (by
      rw [div_le_iff₀ hH0]; linarith)
    have hlog1 : 1 ≤ Real.log H := by have := abs_nonneg (Real.log A); linarith
    have h2 : Real.sqrt (3 / H) * 1 ≤ Real.sqrt A * Real.log H :=
      mul_le_mul hsq hlog1 (by norm_num) hsqA.le
    have h3 : (H : ℝ) ^ ((1:ℝ) / 2) = Real.sqrt H := by rw [Real.sqrt_eq_rpow]
    have h4 : (d : ℝ) * Real.sqrt (3 / H) ≤ Real.sqrt H := by
      rw [← h3]; nlinarith [Real.sqrt_nonneg (3 / H)]
    have h5 : Real.sqrt (3 / H) = Real.sqrt 3 / Real.sqrt H := by
      rw [Real.sqrt_div (by norm_num)]
    rw [h5] at h4
    have hsH : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH0
    have h6 : (d : ℝ) * Real.sqrt 3 ≤ H := by
      rw [mul_div_assoc', div_le_iff₀ hsH] at h4
      rw [show Real.sqrt H * Real.sqrt H = H from Real.mul_self_sqrt hH0.le] at h4
      exact h4
    have h7 : (1:ℝ) ≤ Real.sqrt 3 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    have : (d : ℝ) ≤ H := by nlinarith
    exact_mod_cast this
  have hd34 : (d : ℝ) ≤ 3 * H / 4 := by
    have hsq : Real.sqrt (3 / H) ≤ Real.sqrt A := Real.sqrt_le_sqrt (by
      rw [div_le_iff₀ hH0]; linarith)
    have hlog1 : 1 ≤ Real.log H := by have := abs_nonneg (Real.log A); linarith
    have h1 : (d : ℝ) * (Real.sqrt A * Real.log H) ≤ (H : ℝ) ^ ((1:ℝ) / 2) := by
      rw [le_div_iff₀ (by positivity)] at hdle; linarith
    have h2 : Real.sqrt (3 / H) * 1 ≤ Real.sqrt A * Real.log H :=
      mul_le_mul hsq hlog1 (by norm_num) hsqA.le
    have h3 : (H : ℝ) ^ ((1:ℝ) / 2) = Real.sqrt H := by rw [Real.sqrt_eq_rpow]
    have h4 : (d : ℝ) * Real.sqrt (3 / H) ≤ Real.sqrt H := by
      rw [← h3]; nlinarith [Real.sqrt_nonneg (3 / H)]
    have h5 : Real.sqrt (3 / H) = Real.sqrt 3 / Real.sqrt H := by
      rw [Real.sqrt_div (by norm_num)]
    rw [h5] at h4
    have hsH : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH0
    have h6 : (d : ℝ) * Real.sqrt 3 ≤ H := by
      rw [mul_div_assoc', div_le_iff₀ hsH] at h4
      rw [show Real.sqrt H * Real.sqrt H = H from Real.mul_self_sqrt hH0.le] at h4
      exact h4
    have h7 : (4:ℝ) / 3 ≤ Real.sqrt 3 := by
      rw [show (4:ℝ) / 3 = Real.sqrt ((4 / 3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  have ha := pairs_a q q' hq hq' hq2 hq'2 H hdH t t' ht'
  refine ha.trans ?_
  -- bound d(J/d'' + 1 + log q')√q'
  set J := (H + d - 1) / d
  have hJ : (d : ℝ) * J ≤ H + d := by
    have : d * J ≤ H + d - 1 := Nat.mul_div_le _ _
    have : (d * J : ℕ) ≤ H + d := by omega
    exact_mod_cast this
  have hdpp0 : 0 < (d'' : ℝ) := by
    have := hdpp; have : 0 < 2 * Real.sqrt q' * (H : ℝ) ^ η := by positivity
    linarith
  have hsq' : 0 < Real.sqrt q' := Real.sqrt_pos.mpr (by linarith)
  -- first part: d·J/d''·√q' ≤ (H + d)/(2H^η)
  have hP1 : (d : ℝ) * ((J : ℝ) / d'') * Real.sqrt q' ≤ (H + d) / (2 * (H : ℝ) ^ η) := by
    have : (d : ℝ) * ((J : ℝ) / d'') * Real.sqrt q' = (d * J) * Real.sqrt q' / d'' := by ring
    rw [this, div_le_div_iff₀ hdpp0 (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hJ hsq'.le
    have h2 : ((H : ℝ) + d) * (2 * Real.sqrt q' * (H : ℝ) ^ η) ≤ ((H : ℝ) + d) * d'' :=
      mul_le_mul_of_nonneg_left hdpp (by positivity)
    nlinarith
  -- second part: d(1 + log q')√q' ≤ 2 H^{1−2η}
  have hP2 : (d : ℝ) * (1 + Real.log q') * Real.sqrt q' ≤ 2 * (H : ℝ) ^ (1 - 2 * η) := by
    have hlq : Real.log q' ≤ Real.log A + Real.log H := by
      rw [← Real.log_mul hA.ne' hH0.ne']; exact Real.log_le_log (by linarith) hq'A
    have hsq'' : Real.sqrt q' ≤ Real.sqrt A * Real.sqrt H := by
      rw [← Real.sqrt_mul hA.le]; exact Real.sqrt_le_sqrt hq'A
    have h1 : 1 + Real.log q' ≤ 2 * Real.log H := by
      have := le_abs_self (Real.log A); linarith
    have h1' : 0 ≤ 1 + Real.log q' := by
      have := Real.log_nonneg (show (1:ℝ) ≤ q' by linarith); linarith
    have hdsq : (d : ℝ) * (Real.sqrt A * Real.log H) ≤ (H : ℝ) ^ ((1:ℝ) / 2 - 2 * η) := by
      rw [le_div_iff₀ (by positivity)] at hdle; linarith
    have hsH : Real.sqrt H = (H : ℝ) ^ ((1:ℝ) / 2) := Real.sqrt_eq_rpow H
    calc (d : ℝ) * (1 + Real.log q') * Real.sqrt q' ≤ (d : ℝ) * (2 * Real.log H) * (Real.sqrt A * Real.sqrt H) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hsq'' hsq'.le (by positivity)
      _ = 2 * ((d : ℝ) * (Real.sqrt A * Real.log H)) * Real.sqrt H := by ring
      _ ≤ 2 * (H : ℝ) ^ ((1:ℝ) / 2 - 2 * η) * Real.sqrt H := by gcongr
      _ = 2 * (H : ℝ) ^ (1 - 2 * η) := by
          rw [hsH, mul_assoc, ← Real.rpow_add hH0]; congr 2; ring
  -- assemble: (H+d)/(2H^η) + 2H^{1−2η} ≤ H^{1−η}
  have hHη0 : 0 < (H : ℝ) ^ η := by positivity
  set u := (H : ℝ) ^ η
  have e1 : (H : ℝ) ^ (1 - η) = H / u := by
    rw [Real.rpow_sub hH0, Real.rpow_one]
  have e2 : (H : ℝ) ^ (1 - 2 * η) = H / (u * u) := by
    rw [Real.rpow_sub hH0, Real.rpow_one, two_mul, Real.rpow_add hH0]
  have hsplit : (d : ℝ) * ((J : ℝ) / d'' + 1 + Real.log q') * Real.sqrt q' =
      (d : ℝ) * ((J : ℝ) / d'') * Real.sqrt q' + (d : ℝ) * (1 + Real.log q') * Real.sqrt q' := by ring
  rw [hsplit, e1]
  rw [e2] at hP2
  have hfin : ((H : ℝ) + d) / (2 * u) + 2 * (H / (u * u)) ≤ H / u := by
    rw [show ((H:ℝ) + d) / (2 * u) + 2 * (H / (u * u)) = (((H:ℝ) + d) * u + 4 * H) / (2 * u * u) by
      field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) hHη0]
    exact fin_ineq H d u hHη hH0.le hd34
  linarith

end E7.Pairs

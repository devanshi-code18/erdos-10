import E3.MSnatPieces
import E3.HUMertens

/-!
# Numerical scales for the reference expectation

The two gate errors are made small by choosing the parameters in order. The
remaining logarithmic error is absorbed uniformly by the reference product.
-/

namespace E3.MS

open Finset Filter
open scoped Topology

private theorem exp_div_small {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (D : ℝ) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x ≤ δ →
      D * (x⁻¹) ^ n * Real.exp (10 - β / x) ≤ ε := by
  have hdecay : Tendsto (fun t : ℝ => t ^ n * Real.exp (-β * t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) β hβ
  have hlim : Tendsto (fun t : ℝ => (D * Real.exp 10) * (t ^ n * Real.exp (-β * t))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := D * Real.exp 10)).mul hdecay
  have hsmall : ∀ᶠ t : ℝ in atTop, (D * Real.exp 10) * (t ^ n * Real.exp (-β * t)) < ε :=
    hlim.eventually (Iio_mem_nhds hε)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hsmall
  let L : ℝ := max 1 T
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨1 / L, by positivity, fun x hx hxd => ?_⟩
  have hxL : L ≤ x⁻¹ := by
    rw [← one_div, le_div_iff₀ hx]
    simpa only [mul_comm L x] using (le_div_iff₀ hL).mp hxd
  calc
    D * (x⁻¹) ^ n * Real.exp (10 - β / x) =
        (D * Real.exp 10) * ((x⁻¹) ^ n * Real.exp (-β * x⁻¹)) := by
      rw [show (10 : ℝ) - β / x = 10 + (-β) * x⁻¹ by rw [div_eq_mul_inv, sub_eq_add_neg, neg_mul],
        Real.exp_add]
      ring
    _ ≤ ε := (hT _ ((le_max_right _ _).trans hxL)).le

/-- A uniform upper bound on the high gate error after choosing `η₀`. -/
theorem ref_high_gate_params (K : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < a / (40 * b) ∧ η₀ < 1 ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        Real.exp (10 - a / (2 * b * η)) * (K : ℝ) ^ 10 ≤ η ^ 3 / 4 := by
  obtain ⟨δ, hδ, hsmall⟩ := exp_div_small (β := a / (2 * b)) (ε := 1 / 4)
    (by positivity) (by norm_num) ((K : ℝ) ^ 10) 3
  let η₀ : ℝ := min δ (min (a / (80 * b)) (1 / 2))
  have hηδ : η₀ ≤ δ := min_le_left _ _
  have hηa : η₀ ≤ a / (80 * b) := (min_le_right _ _).trans (min_le_left _ _)
  have hηhalf : η₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hgap : a / (80 * b) < a / (40 * b) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_pos ha hb]
  refine ⟨η₀, lt_min hδ (lt_min (by positivity) (by norm_num)), hηa.trans_lt hgap,
    hηhalf.trans_lt (by norm_num), fun η hη hη₀ => ?_⟩
  have h := hsmall η hη (hη₀.trans hηδ)
  rw [div_div] at h
  have hinv : (η⁻¹) ^ (3 : ℕ) * η ^ (3 : ℕ) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hη.ne', one_pow]
  calc
    _ = (((K : ℝ) ^ 10 * (η⁻¹) ^ 3) * Real.exp (10 - a / (2 * b * η))) * η ^ 3 := by
      rw [show (((K : ℝ) ^ 10 * (η⁻¹) ^ 3) * Real.exp (10 - a / (2 * b * η))) * η ^ 3 =
        (Real.exp (10 - a / (2 * b * η)) * (K : ℝ) ^ 10) * ((η⁻¹) ^ 3 * η ^ 3) by ring,
        hinv, mul_one]
    _ ≤ (1 / 4 : ℝ) * η ^ 3 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = η ^ 3 / 4 := by ring

/-- A uniform upper bound on the low gate error at the enlarged sieve cutoff. -/
theorem ref_low_gate_params (K : ℕ) (C b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < η / 32 ∧ ω₀ ≤ η / 160 ∧
      ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
        C * (b * η / ω) ^ 2 * Real.exp (10 - η / (16 * ω)) * (K : ℝ) ^ 10 ≤ η ^ 3 / 4 := by
  obtain ⟨δ, hδ, hsmall⟩ := exp_div_small (β := η / 16) (ε := η ^ 3 / 4)
    (by positivity) (by positivity) (C * (b * η) ^ 2 * (K : ℝ) ^ 10) 2
  let ω₀ : ℝ := min δ (η / 160)
  have hωδ : ω₀ ≤ δ := min_le_left _ _
  have hωη : ω₀ ≤ η / 160 := min_le_right _ _
  refine ⟨ω₀, lt_min hδ (by positivity), hωη.trans_lt (by linarith), hωη,
    fun ω hω hω₀ => ?_⟩
  have h := hsmall ω hω (hω₀.trans hωδ)
  rw [div_div] at h
  calc
    _ = (C * (b * η) ^ 2 * (K : ℝ) ^ 10) * (ω⁻¹) ^ 2 * Real.exp (10 - η / (16 * ω)) := by
      rw [div_eq_mul_inv (b * η) ω, mul_pow]
      ring
    _ ≤ _ := h

/-- A middle prime is bounded by the height obtained by raising the order cap to `b`. -/
theorem isMid_le_rpow {c' η b : ℝ} {H q : ℕ} (hb : 0 ≤ b) (hq : IsMid c' η b H q) :
    (q : ℝ) ≤ (H : ℝ) ^ (b * η) := by
  obtain ⟨_, _, _, hord, hq⟩ := hq
  calc
    (q : ℝ) ≤ (ord2 q : ℝ) ^ b := hq.le
    _ ≤ ((H : ℝ) ^ η) ^ b := Real.rpow_le_rpow (Nat.cast_nonneg _) hord.le hb
    _ = (H : ℝ) ^ (b * η) := by rw [← Real.rpow_mul (Nat.cast_nonneg H), mul_comm η b]

/-- A uniform Mertens lower bound for the product of any set of primes of bounded height. -/
theorem ref_vprod_lower_by_height :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℝ, 3 ≤ X → ∀ Q : Finset ℕ,
      (∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ X) → D / Real.log X ^ 2 ≤ Vprod Q := by
  obtain ⟨B, _, hB⟩ := HU.mertensUpper_proof
  refine ⟨Real.exp (-2 * B), Real.exp_pos _, fun X hX Q hQ => ?_⟩
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hsum := hB X Q hX hQ
  have hfac : ∀ q ∈ Q, Real.exp (-2 * (1 / (q : ℝ))) ≤ 1 - 1 / (q : ℝ) := by
    intro q hq
    have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).1.two_le
    apply HU.one_sub_ge_exp _ (by positivity)
    exact one_div_le_one_div_of_le (by norm_num) hq₂
  calc
    Real.exp (-2 * B) / Real.log X ^ 2 = Real.exp (-2 * (Real.log (Real.log X) + B)) := by
      rw [show -2 * (Real.log (Real.log X) + B) = -2 * B - 2 * Real.log (Real.log X) by ring,
        Real.exp_sub, two_mul (Real.log (Real.log X)), Real.exp_add, Real.exp_log hL, pow_two]
    _ ≤ Real.exp (-2 * ∑ q ∈ Q, (1 : ℝ) / q) := Real.exp_le_exp.mpr (by linarith)
    _ = ∏ q ∈ Q, Real.exp (-2 * (1 / (q : ℝ))) := by rw [mul_sum, Real.exp_sum]
    _ ≤ Vprod Q := prod_le_prod₀ (fun q _ => (Real.exp_pos (-2 * (1 / (q : ℝ)))).le) hfac

/-- The logarithmic remainder is eventually at most one quarter of the desired
relative error, uniformly in the set of middle primes. -/
theorem ref_log_error_large (c' : ℝ) {b η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H → ∀ Q : Finset ℕ,
      (∀ q ∈ Q, IsMid c' η b H q) →
      2 * Real.log (H : ℝ) ^ (-12 : ℝ) ≤ (η ^ 3 / 4) * Vprod Q := by
  obtain ⟨D, hD, hlower⟩ := ref_vprod_lower_by_height
  let A : ℝ := D / (b * η) ^ 2
  let ε : ℝ := η ^ 3 / 4
  have hA : 0 < A := by dsimp [A]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεA : 0 < ε * A := mul_pos hε hA
  have hnat : Tendsto (fun H : ℕ => (H : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hpow := (tendsto_rpow_atTop (mul_pos hb hη)).comp hnat
  have hEventually : ∀ᶠ H : ℕ in atTop, ∀ Q : Finset ℕ,
      (∀ q ∈ Q, IsMid c' η b H q) →
      2 * Real.log (H : ℝ) ^ (-12 : ℝ) ≤ ε * Vprod Q := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hlog.eventually_ge_atTop 1,
      hlog.eventually_ge_atTop (2 / (ε * A)), hpow.eventually_ge_atTop 3] with H hH hL hlarge hX
    intro Q hQ
    let L : ℝ := Real.log (H : ℝ)
    have hHp : (0 : ℝ) < H := by exact_mod_cast (zero_lt_one.trans_le hH)
    have hLp : 0 < L := zero_lt_one.trans_le hL
    have hrecip : A / L ^ 2 ≤ Vprod Q := calc
      A / L ^ 2 = D / Real.log ((H : ℝ) ^ (b * η)) ^ 2 := by
        rw [Real.log_rpow hHp, mul_pow]
        exact div_div _ _ _
      _ ≤ Vprod Q := hlower _ hX Q (fun q hq => ⟨(hQ q hq).1, isMid_le_rpow hb.le (hQ q hq)⟩)
    have hmul : 2 ≤ L * (ε * A) := (div_le_iff₀ hεA).mp hlarge
    calc
      2 * Real.log (H : ℝ) ^ (-12 : ℝ) ≤ 2 * L ^ (-3 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num)
      _ = 2 / L ^ 3 := by
        rw [Real.rpow_neg hLp.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, div_eq_mul_inv]
      _ ≤ (ε * A) / L ^ 2 := by
        apply (div_le_div_iff₀ (by positivity : 0 < L ^ 3) (by positivity : 0 < L ^ 2)).mpr
        calc
          2 * L ^ 2 ≤ (L * (ε * A)) * L ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
          _ = (ε * A) * L ^ 3 := by ring
      _ = ε * (A / L ^ 2) := by ring
      _ ≤ ε * Vprod Q := mul_le_mul_of_nonneg_left hrecip hε.le
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp hEventually
  exact ⟨H₀, fun H hH => hH₀ H (by exact_mod_cast hH)⟩

end E3.MS

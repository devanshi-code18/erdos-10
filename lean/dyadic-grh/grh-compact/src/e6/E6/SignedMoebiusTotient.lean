module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic

/-! # The Möbius–totient sum in the first major-arc diagonal

Untwist the weight by multiplying by `n`, then take its Dirichlet convolution with
Möbius. After dividing the correction by `n`, the only nonconstant prime-power
coefficients are two opposite terms of size `1 / (p * (p - 1))`. Finite divisor sums
bound the series of absolute values; the Euler product then gives total mass one.
The convolution with the reciprocal function yields harmonic sums, to which we
apply dominated convergence.
-/

public section

namespace Erdos10.Explicit.Signed.MoebiusTotient

open ArithmeticFunction Finset Filter Nat
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Asymptotics Topology

noncomputable section

private def totientR : ArithmeticFunction ℝ :=
  ⟨fun n ↦ (n.totient : ℝ), by simp⟩

private theorem totientR_mult : totientR.IsMultiplicative :=
  ⟨by simp [totientR], fun h ↦ by simp [totientR, Nat.totient_mul h]⟩

/-- The original summand multiplied by its index. -/
def scaledWeight : ArithmeticFunction ℝ :=
  (((μ : ArithmeticFunction ℝ).ppow 2).pmul (ArithmeticFunction.id : ArithmeticFunction ℝ)).pdiv
    totientR

@[simp] theorem scaledWeight_apply (n : ℕ) :
    scaledWeight n = (μ n : ℝ)^2 * (n : ℝ) / (n.totient : ℝ) := by
  rw [scaledWeight, pdiv_apply, pmul_apply, ppow_apply (by decide : 0 < (2 : ℕ)),
    intCoe_apply, natCoe_apply, id_apply]
  rfl

private theorem scaledWeight_mult : scaledWeight.IsMultiplicative :=
  ((isMultiplicative_moebius.intCast.ppow).pmul isMultiplicative_id.natCast).pdiv totientR_mult

/-- The unweighted Dirichlet-convolution correction. -/
def correction : ArithmeticFunction ℝ := scaledWeight * (μ : ArithmeticFunction ℝ)

theorem correction_mult : correction.IsMultiplicative :=
  scaledWeight_mult.mul isMultiplicative_moebius.intCast

/-- The correction convolved with the constant-one function on positive integers. -/
theorem correction_mul_zeta : correction * (ζ : ArithmeticFunction ℝ) = scaledWeight := by
  rw [correction, mul_assoc, coe_moebius_mul_coe_zeta, mul_one]

private theorem correction_prime_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    correction (p ^ (k + 1)) = scaledWeight (p ^ (k + 1)) - scaledWeight (p ^ k) := by
  have h (j : ℕ) : (∑ i ∈ range (j + 1), correction (p ^ i)) = scaledWeight (p ^ j) := by
    rw [← Nat.sum_divisors_prime_pow hp, ← coe_mul_zeta_apply, correction_mul_zeta]
  have hs := h (k + 1)
  rw [sum_range_succ, h k] at hs
  linarith

private theorem scaledWeight_prime {p : ℕ} (hp : p.Prime) :
    scaledWeight p = (p : ℝ) / (p - 1) := by
  rw [scaledWeight_apply, moebius_apply_prime hp, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]
  norm_num

private theorem scaledWeight_prime_pow_ge_two {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    scaledWeight (p ^ k) = 0 := by
  simp [moebius_apply_prime_pow hp (by omega : k ≠ 0), show k ≠ 1 by omega]

private theorem cast_prime_sub_one_pos {p : ℕ} (hp : p.Prime) : 0 < (p : ℝ) - 1 := by
  exact sub_pos.mpr (by exact_mod_cast hp.one_lt)

/-- The first prime-power correction is `1 / (p - 1)`. -/
theorem correction_prime {p : ℕ} (hp : p.Prime) : correction p = 1 / ((p : ℝ) - 1) := by
  have h := correction_prime_pow_succ hp 0
  rw [zero_add, pow_zero, pow_one, scaledWeight_prime hp, scaledWeight_mult.map_one] at h
  rw [h]
  field_simp [(cast_prime_sub_one_pos hp).ne']
  ring

/-- The second prime-power correction is `-p / (p - 1)`. -/
theorem correction_prime_sq {p : ℕ} (hp : p.Prime) :
    correction (p ^ 2) = -(p : ℝ) / (p - 1) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, correction_prime_pow_succ hp,
    scaledWeight_prime_pow_ge_two hp (by decide), pow_one, scaledWeight_prime hp, zero_sub, neg_div]

/-- All higher prime-power corrections vanish. -/
theorem correction_prime_pow_ge_three {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k) :
    correction (p ^ k) = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [correction_prime_pow_succ hp, scaledWeight_prime_pow_ge_two hp (by omega),
      scaledWeight_prime_pow_ge_two hp (by omega), sub_zero]

/-- The coefficients used at the harmonic-sum stage: `correction n / n`. -/
@[expose] def coeff : ArithmeticFunction ℝ := correction.pdiv ArithmeticFunction.id

theorem coeff_apply (n : ℕ) : coeff n = correction n / (n : ℝ) := rfl

theorem coeff_mult : coeff.IsMultiplicative :=
  correction_mult.pdiv isMultiplicative_id.natCast

private def localSize (p : ℕ) : ℝ := 1 / ((p : ℝ) * ((p : ℝ) - 1))

private theorem localSize_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ localSize p :=
  div_nonneg zero_le_one (mul_nonneg (by positivity) (cast_prime_sub_one_pos hp).le)

private theorem coeff_prime {p : ℕ} (hp : p.Prime) : coeff p = localSize p := by
  simp [coeff, correction_prime hp, localSize, div_eq_mul_inv, mul_comm]

private theorem coeff_prime_sq {p : ℕ} (hp : p.Prime) : coeff (p ^ 2) = -localSize p := by
  simp only [coeff, pdiv_apply, natCoe_apply, id_apply, correction_prime_sq hp, Nat.cast_pow,
    localSize]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp [hp0, (cast_prime_sub_one_pos hp).ne']

private theorem coeff_prime_pow_ge_three {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k) :
    coeff (p ^ k) = 0 := by simp [coeff, correction_prime_pow_ge_three hp hk]

private def absCoeff : ArithmeticFunction ℝ := ⟨fun n ↦ |coeff n|, by simp⟩

private theorem absCoeff_mult : absCoeff.IsMultiplicative :=
  ⟨by simp [absCoeff, coeff_mult.map_one], fun h ↦ by
    simp [absCoeff, coeff_mult.map_mul_of_coprime h, abs_mul]⟩

private theorem absCoeff_local {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    (absCoeff * (ζ : ArithmeticFunction ℝ)) (p ^ k) = 1 + 2 * localSize p := by
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, ←
    sum_subset (range_mono (by omega : 3 ≤ k + 1))
      (fun i _ hi ↦ by simp [absCoeff, coeff_prime_pow_ge_three hp (by simpa using hi)])]
  simp [sum_range_succ, absCoeff, coeff_mult.map_one, coeff_prime hp, coeff_prime_sq hp,
    abs_of_nonneg (localSize_nonneg hp)]
  ring

private theorem localSize_le {p : ℕ} (hp : p.Prime) : 2 * localSize p ≤ 4 / (p : ℝ)^2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by positivity
  have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) := mul_pos hp0 (cast_prime_sub_one_pos hp)
  rw [localSize, mul_one_div, div_le_div_iff₀ hden (sq_pos_of_pos hp0)]
  nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 2 by linarith) hp0.le]

private theorem sq_factorization_ge_two {n p : ℕ} (hp : p ∈ (n ^ 2).primeFactors) :
    2 ≤ (n ^ 2).factorization p := by
  have hn : (n ^ 2).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hn ⊢
  omega

/-- The weighted correction is absolutely summable. -/
theorem summable_norm_coeff : Summable (fun n ↦ ‖coeff n‖) := by
  simp_rw [Real.norm_eq_abs]
  let majorant : ℕ → ℝ := fun p ↦ 4 / (p : ℝ)^2
  have hmajorant : Summable majorant := by
    simpa [majorant, div_eq_mul_inv] using
      (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).mul_left (4 : ℝ)
  refine summable_of_sum_range_le (fun n ↦ abs_nonneg _) (c := Real.exp (∑' p, majorant p)) ?_
  intro N
  by_cases hN : N = 0
  · simp [hN, (Real.exp_pos _).le]
  let m := (N.factorial)^2
  have hm : m ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero _)
  let F : ArithmeticFunction ℝ := absCoeff * (ζ : ArithmeticFunction ℝ)
  have hF : F.IsMultiplicative := absCoeff_mult.mul isMultiplicative_zeta.natCast
  have hupper : F m ≤ Real.exp (∑' p, majorant p) := by
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization F hF hm, Finsupp.prod,
      Nat.support_factorization]
    calc
      (∏ p ∈ m.primeFactors, F (p ^ m.factorization p))
          ≤ ∏ p ∈ m.primeFactors, Real.exp (majorant p) := by
            apply Finset.prod_le_prod₀
            · intro p hp
              rw [show F _ = 1 + 2 * localSize p from
                absCoeff_local (Nat.prime_of_mem_primeFactors hp) (sq_factorization_ge_two hp)]
              linarith [localSize_nonneg (Nat.prime_of_mem_primeFactors hp)]
            · intro p hp
              have hp' := Nat.prime_of_mem_primeFactors hp
              change (absCoeff * (ζ : ArithmeticFunction ℝ)) _ ≤ _
              rw [absCoeff_local hp' (sq_factorization_ge_two hp)]
              calc
                _ ≤ 1 + majorant p := add_le_add_right (localSize_le hp') 1
                _ ≤ _ := by linarith [Real.add_one_le_exp (majorant p)]
      _ ≤ _ := by
        rw [← Real.exp_sum, Real.exp_le_exp]
        exact hmajorant.sum_le_tsum _ (fun p _ ↦ by positivity)
  refine le_trans ?_ hupper
  change ∑ n ∈ range N, |coeff n| ≤ (absCoeff * (ζ : ArithmeticFunction ℝ)) m
  rw [coe_mul_zeta_apply, ← sum_erase_add _ _ (mem_range.mpr (Nat.pos_of_ne_zero hN))]
  simp only [ArithmeticFunction.map_zero, abs_zero, add_zero]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ abs_nonneg _)
  intro n hn
  have h := mem_erase.mp hn
  apply Nat.mem_divisors.mpr
  exact ⟨dvd_pow (Nat.dvd_factorial (Nat.pos_of_ne_zero h.1) (Nat.le_of_lt (mem_range.mp h.2)))
    (by decide : (2 : ℕ) ≠ 0), hm⟩

/-- Each signed local factor is exactly one. -/
theorem tsum_coeff_prime_powers {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, coeff (p ^ k)) = 1 := by
  rw [tsum_eq_sum (s := range 3) (fun i hi ↦ coeff_prime_pow_ge_three hp (by simpa using hi))]
  simp [sum_range_succ, coeff_mult.map_one, coeff_prime hp, coeff_prime_sq hp]

/-- The signed weighted correction has mass one, by the Euler product. -/
theorem tsum_coeff : (∑' n, coeff n) = 1 := by
  rw [← coeff_mult.eulerProduct_tprod summable_norm_coeff]
  have h (p : Nat.Primes) : (∑' k : ℕ, coeff ((p : ℕ) ^ k)) = 1 :=
    tsum_coeff_prime_powers p.property
  simp_rw [h, tprod_one]

private def reciprocal : ArithmeticFunction ℝ := ⟨fun n ↦ (n : ℝ)⁻¹, by simp⟩

private theorem coeff_mul_reciprocal (n : ℕ) :
    (coeff * reciprocal) n = (μ n : ℝ)^2 / (n.totient : ℝ) := by
  calc
    (coeff * reciprocal) n = (correction * (ζ : ArithmeticFunction ℝ)) n / (n : ℝ) := by
      rw [mul_apply, coe_mul_zeta_apply, sum_div, ←
        Nat.sum_divisorsAntidiagonal (fun d _ ↦ correction d / (n : ℝ))]
      apply sum_congr rfl
      intro x hx
      simp only [coeff, reciprocal, pdiv_apply, natCoe_apply, id_apply, coe_mk, div_eq_mul_inv]
      rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, Nat.cast_mul, mul_inv]
      ring
    _ = _ := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      rw [correction_mul_zeta, scaledWeight_apply]
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn']

/-- The partial Möbius–totient sum at real cutoff `Y`. -/
@[expose] def partialSum (Y : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 ⌊Y⌋₊, (μ q : ℝ)^2 / (q.totient : ℝ)

private theorem ioc_zero_eq_icc_one (n : ℕ) : Ioc 0 n = Icc 1 n := by
  ext k
  simp [Nat.succ_le_iff]

private theorem harmonic_cast_eq_sum (n : ℕ) :
    (harmonic n : ℝ) = ∑ i ∈ Icc 1 n, (i : ℝ)⁻¹ := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

/-- Exact convolution identity before taking the limit. -/
theorem partialSum_eq_sum_harmonic (Y : ℝ) :
    partialSum Y = ∑ d ∈ Icc 1 ⌊Y⌋₊, coeff d * (harmonic ⌊Y / (d : ℝ)⌋₊ : ℝ) := by
  unfold partialSum
  simp_rw [← ioc_zero_eq_icc_one, ← coeff_mul_reciprocal]
  rw [sum_Ioc_mul_eq_sum_sum]
  simp_rw [ioc_zero_eq_icc_one, Nat.floor_div_natCast, harmonic_cast_eq_sum, reciprocal, coe_mk]

private def harmonicRatio (Y : ℝ) (d : ℕ) : ℝ :=
  (harmonic ⌊Y / (d : ℝ)⌋₊ : ℝ) / Real.log Y

private theorem harmonic_nonneg' (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  rw [harmonic_cast_eq_sum]
  exact sum_nonneg fun _ _ ↦ by positivity

private theorem harmonic_upper {Y : ℝ} (hY : 1 ≤ Y) (d : ℕ) :
    (harmonic ⌊Y / (d : ℝ)⌋₊ : ℝ) ≤ 1 + Real.log Y := by
  by_cases hd : d = 0
  · simp [hd]; linarith [Real.log_nonneg hY]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  have hle : Y / (d : ℝ) ≤ Y := div_le_self (by linarith) hd'
  by_cases h : 1 ≤ Y / (d : ℝ)
  · exact (harmonic_floor_le_one_add_log _ h).trans
      (add_le_add_right (Real.log_le_log (by linarith) hle) 1)
  · have hz : ⌊Y / (d : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge h)
    simp only [hz, harmonic_zero, Rat.cast_zero]
    linarith [Real.log_nonneg hY]

private theorem tendsto_harmonicRatio {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun Y ↦ harmonicRatio Y d) atTop (𝓝 1) := by
  have hi : Tendsto (fun Y ↦ (Real.log Y)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have hl : Tendsto (fun Y ↦ 1 - Real.log (d : ℝ) / Real.log Y) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (hi.const_mul (Real.log (d : ℝ)))
  have hu : Tendsto (fun Y ↦ 1 + (Real.log Y)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hi
  have hlog : ∀ᶠ Y : ℝ in atTop, 1 < Y := eventually_gt_atTop 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hlog] with Y hY
    have hYlog := Real.log_pos hY
    have hdp : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    have h := log_le_harmonic_floor (Y / (d : ℝ)) (div_nonneg (by linarith) hdp.le)
    rw [Real.log_div (by linarith : Y ≠ 0) hdp.ne'] at h
    change 1 - Real.log (d : ℝ) / Real.log Y ≤
      (harmonic ⌊Y / (d : ℝ)⌋₊ : ℝ) / Real.log Y
    calc
      _ = (Real.log Y - Real.log (d : ℝ)) / Real.log Y := by
        rw [sub_div, div_self hYlog.ne']
      _ ≤ _ := div_le_div_of_nonneg_right h hYlog.le
  · filter_upwards [hlog] with Y hY
    have hYlog := Real.log_pos hY
    change (harmonic ⌊Y / (d : ℝ)⌋₊ : ℝ) / Real.log Y ≤ 1 + (Real.log Y)⁻¹
    calc
      _ ≤ (1 + Real.log Y) / Real.log Y :=
        div_le_div_of_nonneg_right (harmonic_upper hY.le d) hYlog.le
      _ = _ := by rw [add_div, div_self hYlog.ne', one_div, add_comm]

private theorem normalized_eq_tsum (Y : ℝ) :
    partialSum Y / Real.log Y = ∑' d, coeff d * harmonicRatio Y d := by
  rw [partialSum_eq_sum_harmonic, sum_div, tsum_eq_sum (s := Icc 1 ⌊Y⌋₊)]
  · exact sum_congr rfl fun d _ ↦ by rw [harmonicRatio, mul_div_assoc]
  · intro d hd
    by_cases hd0 : d = 0
    · simp [hd0]
    have hlt : ⌊Y⌋₊ < d := by
      have h₁ : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
      simpa [mem_Icc, h₁] using hd
    simp [harmonicRatio, Nat.floor_div_natCast, Nat.div_eq_of_lt hlt]

/-- The sum divided by `log Y` tends to one as the real cutoff tends to infinity. -/
theorem tendsto_partialSum_div_log :
    Tendsto (fun Y ↦ partialSum Y / Real.log Y) atTop (𝓝 1) := by
  simp_rw [normalized_eq_tsum]
  rw [← tsum_coeff]
  refine tendsto_tsum_of_dominated_convergence (bound := fun d ↦ 2 * ‖coeff d‖)
    (summable_norm_coeff.mul_left 2) ?_ ?_
  · intro d
    by_cases hd : d = 0
    · simp [hd]
    simpa using (tendsto_harmonicRatio hd).const_mul (coeff d)
  · filter_upwards [eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with Y hY hl d
    have hlog : 0 < Real.log Y := zero_lt_one.trans_le hl
    have hR : 0 ≤ harmonicRatio Y d := div_nonneg (harmonic_nonneg' _) hlog.le
    have hR' : harmonicRatio Y d ≤ 2 := by
      apply (div_le_iff₀ hlog).2
      linarith [harmonic_upper hY d]
    rw [norm_mul, Real.norm_of_nonneg hR, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hR' (norm_nonneg _)

/-- The first major-arc diagonal: `∑_{1 ≤ q ≤ ⌊Y⌋} μ(q)^2/φ(q) = log Y + o(log Y)`. -/
theorem partialSum_sub_log_isLittleO :
    (fun Y ↦ partialSum Y - Real.log Y) =o[atTop] Real.log := by
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).2
  · have h := tendsto_partialSum_div_log.sub (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [sub_self] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
    simp only [sub_div, div_self (Real.log_pos hY).ne']
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
    exact fun hz ↦ ((Real.log_pos hY).ne' hz).elim

/-- The first major-arc diagonal, with the summand and the real cutoff written explicitly. -/
theorem sum_moebius_sq_div_totient_sub_log_isLittleO :
    (fun Y : ℝ ↦ (∑ q ∈ Icc 1 ⌊Y⌋₊, (μ q : ℝ)^2 / (q.totient : ℝ)) - Real.log Y)
      =o[atTop] Real.log :=
  partialSum_sub_log_isLittleO

end
end Erdos10.Explicit.Signed.MoebiusTotient

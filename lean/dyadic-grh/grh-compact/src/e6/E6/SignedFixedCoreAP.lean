import E6.SignedModelRamanujan
import E6.SignedRamanujanTail
import PrimeNumberTheoremAnd.Wiener

/-! # Fixed-denominator prime approximation on bounded cores

The only prime-distribution input is the ordinary `WeakPNT_AP`. Remove higher prime
powers, add the finitely many reduced residue classes, and use discrete Abel summation.
The cutoff in `Erdos10.Uncond.PP` costs at most the Chebyshev mass up to the cutoff.
-/

namespace Erdos10.Explicit.Signed

open Finset Filter
open scoped Classical Topology

noncomputable section

private def primeLogWeight (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

/-- Chebyshev's θ for the residue class `a` modulo `q`, with the strict endpoint `p < N`. -/
def primeAPTheta (q a N : ℕ) : ℝ :=
  ∑ n ∈ range N, if n % q = a then primeLogWeight n else 0

/-- The exact prime-only, logarithmic normalization of `primeAPTheta`. -/
theorem primeAPTheta_eq_sum (q a N : ℕ) :
    primeAPTheta q a N = ∑ p ∈ (range N).filter (fun p => p.Prime ∧ p % q = a),
      Real.log (p : ℝ) := by
  rw [primeAPTheta, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime <;> by_cases ha : p % q = a <;> simp [primeLogWeight, hp, ha]

/-- The von Mangoldt to prime-only loss in any residue class is bounded by the *total*
prime-power mass, without requiring an estimate in a growing modulus. -/
private lemma primeAP_psi_sub_theta (q a N : ℕ) :
    0 ≤ cumsum (fun n => if n % q = a then ArithmeticFunction.vonMangoldt n else 0) N -
      primeAPTheta q a N ∧
    cumsum (fun n => if n % q = a then ArithmeticFunction.vonMangoldt n else 0) N -
      primeAPTheta q a N ≤ Chebyshev.psi N - Chebyshev.theta N := by
  let f : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
  have h : cumsum (fun n => if n % q = a then ArithmeticFunction.vonMangoldt n else 0) N -
      primeAPTheta q a N = ∑ n ∈ (range N).filter (fun n => n ≠ 0 ∧ ¬ n.Prime ∧ n % q = a), f n := by
    rw [cumsum, primeAPTheta, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hz : n = 0
    · subst n; simp [f, primeLogWeight]
    by_cases hp : n.Prime <;> by_cases ha : n % q = a <;>
      simp [f, primeLogWeight, hz, hp, ha, ArithmeticFunction.vonMangoldt_apply_prime]
  rw [h, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  refine ⟨sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg),
    sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)⟩
  intro n hn
  simp only [mem_filter, mem_range] at hn
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn.2.1, hn.1.le⟩, hn.2.2.1⟩

/-- Ordinary weighted prime number theorem in each fixed reduced residue class. -/
theorem primeAPTheta_div_tendsto {q a : ℕ} (hq : 1 ≤ q) (ha : Nat.Coprime a q) (haq : a < q) :
    Tendsto (fun N : ℕ => primeAPTheta q a N / (N : ℝ)) atTop (𝓝 (1 / (q.totient : ℝ))) := by
  let ψ : ℕ → ℝ := cumsum (fun n => if n % q = a then ArithmeticFunction.vonMangoldt n else 0)
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hψ : Tendsto (fun N : ℕ => ψ N / (N : ℝ)) atTop (𝓝 (1 / (q.totient : ℝ))) :=
    WeakPNT_AP hq ha haq
  have ht : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  have he : Tendsto (fun N : ℕ => (ψ N - primeAPTheta q a N) / (N : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · exact Eventually.of_forall fun N => div_nonneg (primeAP_psi_sub_theta q a N).1 (by positivity)
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have hn : 0 < (N : ℝ) := by exact_mod_cast hN
      calc
        _ ≤ C * Real.sqrt (N : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right ((primeAP_psi_sub_theta q a N).2.trans (hC N)) hn.le
        _ = _ := by
          rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub_one hn.ne']
          congr 2; norm_num
  convert hψ.sub he using 1
  · ext N; ring
  · simp

private lemma core_phase_add (s t : ℝ) : phase (s + t) = phase s * phase t :=
  Erdos10.Uncond.ex_add s t

private lemma core_phase_norm (t : ℝ) : ‖phase t‖ = 1 := Erdos10.Uncond.norm_ex t

private lemma core_phase_nat (k : ℕ) : phase (k : ℝ) = 1 := by
  unfold phase
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact_mod_cast Complex.exp_int_mul_two_pi_mul_I (k : ℤ)

private lemma phase_mod (q b n : ℕ) (hq : 0 < q) :
    phase ((n : ℝ) * ((b : ℝ) / q)) = phase (((n % q : ℕ) : ℝ) * ((b : ℝ) / q)) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.mod_add_div n q)
  push_cast at h
  have he : (n : ℝ) * ((b : ℝ) / q) = ((n % q : ℕ) : ℝ) * ((b : ℝ) / q) +
      ((n / q * b : ℕ) : ℝ) := by
    calc
      _ = (((n % q : ℕ) : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ)) * ((b : ℝ) / q) := by rw [h]
      _ = _ := by push_cast; field_simp
  rw [he, core_phase_add, core_phase_nat, mul_one]

private lemma coprime_ramanujan_phase (q b : ℕ) (hq : 0 < q) (hb : Nat.Coprime b q) :
    ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), phase ((a : ℝ) * ((b : ℝ) / q)) =
      (ArithmeticFunction.moebius q : ℂ) := by
  have h : Erdos10.Explicit.ramanujanSum q b = (ArithmeticFunction.moebius q : ℝ) := by
    rw [RamTail.ramanujanSum_eq q b hq]
    refine (sum_eq_single 1 (fun d hd hd1 => ?_) (fun hn => ?_)).trans (by simp)
    · have hnd : ¬ d ∣ b := by
        intro hdb
        exact hd1 (Nat.dvd_one.mp (hb.gcd_eq_one ▸ Nat.dvd_gcd hdb (Nat.dvd_of_mem_divisors hd)))
      simp [hnd]
    · exact (hn (Nat.mem_divisors.mpr ⟨one_dvd q, hq.ne'⟩)).elim
  calc
    _ = ∑ a ∈ Erdos10.GRH.cop q, phase ((b : ℝ) * ((a : ℝ) / q)) := by
      apply sum_congr rfl
      intro a _; congr 1; ring
    _ = (Erdos10.Explicit.ramanujanSum q b : ℂ) := by
      simpa only [Int.cast_natCast, Int.natAbs_natCast] using sum_cop_phase_int q (b : ℤ)
    _ = _ := by exact_mod_cast h

private def centerWeight (q b n : ℕ) : ℂ :=
  (primeLogWeight n : ℂ) * phase ((n : ℝ) * ((b : ℝ) / q))

private lemma center_reduced_sum (q b N : ℕ) (hq : 0 < q) :
    ∑ n ∈ (range N).filter (fun n => Nat.Coprime n q), centerWeight q b n =
      ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        (primeAPTheta q a N : ℂ) * phase ((a : ℝ) * ((b : ℝ) / q)) := by
  simp only [primeAPTheta, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero, sum_mul]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq]
  have hcop : Nat.Coprime (n % q) q ↔ Nat.Coprime n q := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec, Nat.gcd_comm q n]
  simp only [mem_filter, mem_range, Nat.mod_lt _ hq, true_and, hcop,
    centerWeight, phase_mod q b n hq]

private lemma center_excluded_norm_le (q b N : ℕ) (hq : 0 < q) :
    ‖∑ n ∈ (range N).filter (fun n => ¬ Nat.Coprime n q), centerWeight q b n‖ ≤
      ∑ n ∈ range (q + 1), primeLogWeight n := by
  have hw : ∀ n, 0 ≤ primeLogWeight n := by
    intro n; unfold primeLogWeight
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · exact le_rfl
  refine (norm_sum_le _ _).trans ?_
  simp only [centerWeight, norm_mul, core_phase_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (hw _)]
  let A := (range N).filter (fun n => ¬ Nat.Coprime n q)
  calc
    ∑ n ∈ A, primeLogWeight n = ∑ n ∈ A.filter Nat.Prime, primeLogWeight n := by
      rw [Finset.sum_filter (s := A) (p := Nat.Prime)]
      refine sum_congr rfl fun n _ => ?_
      by_cases hp : n.Prime <;> simp [primeLogWeight, hp]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hw n)
      intro n hn
      have ⟨hnc, hp⟩ := mem_filter.mp hn
      have hd : n ∣ q := not_not.mp ((hp.coprime_iff_not_dvd.not).mp (mem_filter.mp hnc).2)
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hq hd))

private lemma center_normalized_tendsto {q b : ℕ} (hq : 1 ≤ q) (hb : Nat.Coprime b q) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, centerWeight q b n) / (N : ℂ)) atTop
      (𝓝 (arcCoeff q)) := by
  let R := (range q).filter (fun a => Nat.Coprime a q)
  have hclass (a : ℕ) (ha : a ∈ R) :
      Tendsto (fun N : ℕ => ((primeAPTheta q a N : ℂ) / (N : ℂ)) *
        phase ((a : ℝ) * ((b : ℝ) / q))) atTop
        (𝓝 (((1 / (q.totient : ℝ) : ℝ) : ℂ) * phase ((a : ℝ) * ((b : ℝ) / q)))) := by
    have ht := primeAPTheta_div_tendsto hq (mem_filter.mp ha).2 (mem_range.mp (mem_filter.mp ha).1)
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast] using
      ((Complex.continuous_ofReal.tendsto _).comp ht).mul_const
        (phase ((a : ℝ) * ((b : ℝ) / q)))
  have hreduced : Tendsto (fun N : ℕ =>
      (∑ n ∈ (range N).filter (fun n => Nat.Coprime n q), centerWeight q b n) / (N : ℂ))
      atTop (𝓝 (arcCoeff q)) := by
    have ht := tendsto_finsetSum R hclass
    have hc : (∑ a ∈ R, ((1 / (q.totient : ℝ) : ℝ) : ℂ) * phase ((a : ℝ) * ((b : ℝ) / q))) =
        arcCoeff q := by
      rw [← mul_sum, coprime_ramanujan_phase q b hq hb, arcCoeff]
      push_cast
      ring
    rw [hc] at ht
    refine ht.congr fun N => ?_
    rw [center_reduced_sum q b N hq, sum_div]
    apply sum_congr rfl
    intro a _; ring
  let K := ∑ n ∈ range (q + 1), primeLogWeight n
  have hK : Tendsto (fun N : ℕ => K / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul K
  have hrest : Tendsto (fun N : ℕ =>
      (∑ n ∈ (range N).filter (fun n => ¬ Nat.Coprime n q), centerWeight q b n) / (N : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) hK
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (center_excluded_norm_le q b N hq) (by positivity)
  have ht : Tendsto (fun N : ℕ => (∑ n ∈ range N, centerWeight q b n) / (N : ℂ))
      atTop (𝓝 (arcCoeff q + 0)) := by
    refine (hreduced.add hrest).congr' (Eventually.of_forall fun N => ?_)
    dsimp
    rw [← add_div, sum_filter_add_sum_filter_not]
  simpa only [add_zero] using ht

private lemma core_phase_step (i : ℕ) (β : ℝ) :
    ‖phase (((i + 1 : ℕ) : ℝ) * β) - phase ((i : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
  rw [Nat.cast_succ, add_mul, one_mul, core_phase_add, ← mul_sub_one, norm_mul, core_phase_norm, one_mul]
  have he : phase β = Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) := by
    unfold phase; congr 1; push_cast; ring
  rw [he]
  calc
    _ ≤ ‖2 * Real.pi * β‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by rw [norm_mul, Real.norm_eq_abs β, Real.norm_of_nonneg (by positivity)]

private lemma eventual_small_prefixes (a : ℕ → ℂ)
    (ha : Tendsto (fun N : ℕ => (∑ n ∈ range N, a n) / (N : ℂ)) atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ 2 * X → ‖∑ n ∈ range N, a n‖ ≤ d * X := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ha (d / 2) (by positivity))
  let C := ∑ i ∈ range (N₀ + 1), ‖∑ n ∈ range i, a n‖
  filter_upwards [eventually_ge_atTop (C / d)] with X hX N hNX
  by_cases hN : N₀ < N
  · have hp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hh := hN₀ N hN.le
    rw [dist_zero_right, norm_div, Complex.norm_natCast] at hh
    exact ((div_lt_iff₀ hp).mp hh).le.trans (by nlinarith [mul_le_mul_of_nonneg_left hNX hd.le])
  · have hNC : ‖∑ n ∈ range N, a n‖ ≤ C :=
      single_le_sum (f := fun i => ‖∑ n ∈ range i, a n‖) (fun _ _ => norm_nonneg _)
        (mem_range.mpr (by omega))
    exact hNC.trans (by simpa [mul_comm] using (div_le_iff₀ hd).mp hX)

/-- Abel summation upgrades an `o(N)` prefix error to a bound uniform on `|β| ≤ T/X`. -/
private lemma abel_fixed_core (a : ℕ → ℂ)
    (ha : Tendsto (fun N : ℕ => (∑ n ∈ range N, a n) / (N : ℂ)) atTop (𝓝 0))
    {T η : ℝ} (hT : 0 < T) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ 2 * X → ∀ β : ℝ, |β| ≤ T / X →
      ‖∑ n ∈ range N, a n * phase ((n : ℝ) * β)‖ ≤ η * X := by
  let D : ℝ := 1 + 4 * Real.pi * T
  have hD : 0 < D := by dsimp [D]; positivity
  let d := η / D
  have hd : 0 < d := div_pos hη hD
  filter_upwards [eventual_small_prefixes a ha hd, eventually_gt_atTop (0 : ℝ)] with
    X hprefix hX N hNX β hβ
  have he := Finset.sum_range_by_parts' a (fun n => phase ((n : ℝ) * β)) N
  simp only [smul_eq_mul] at he
  rw [he]
  calc
    _ ≤ ‖(∑ n ∈ range N, a n) * phase (((N - 1 : ℕ) : ℝ) * β)‖ +
      ‖∑ i ∈ range (N - 1), (∑ n ∈ range (i + 1), a n) *
        (phase (((i + 1 : ℕ) : ℝ) * β) - phase ((i : ℝ) * β))‖ := norm_sub_le ..
    _ ≤ d * X + (∑ i ∈ range (N - 1), d * X * (2 * Real.pi * |β|)) := by
      apply add_le_add
      · simpa only [norm_mul, core_phase_norm, mul_one] using hprefix N hNX
      · refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
        rw [norm_mul]
        have hiN : i + 1 ≤ N := by have := mem_range.mp hi; omega
        exact mul_le_mul (hprefix (i + 1) ((by exact_mod_cast hiN : ((i + 1 : ℕ) : ℝ) ≤ N).trans hNX))
          (core_phase_step i β) (norm_nonneg _) (by positivity)
    _ ≤ d * X + (2 * X) * (d * X * (2 * Real.pi * (T / X))) := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      gcongr
      exact (Nat.cast_le.mpr (Nat.sub_le N 1)).trans hNX
    _ = η * X := by
      dsimp [d, D] at *
      field_simp [hX.ne', hD.ne']; ring

private def fullPrefixPrimes (X : ℝ) : Finset ℕ := (Erdos10.Uncond.upTo X).filter Nat.Prime

private lemma centered_prefix_eq (q b : ℕ) (X β : ℝ) :
    (∑ n ∈ range (⌊X⌋₊ + 1), (centerWeight q b n - arcCoeff q) * phase ((n : ℝ) * β)) =
      (primeSpectrum (fullPrefixPrimes X) ((b : ℝ) / q + β) - arcCoeff q * V .prefix X β) -
        arcCoeff q := by
  have hI : range (⌊X⌋₊ + 1) = insert 0 (Icc 1 ⌊X⌋₊) := by
    ext n; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hI, sum_insert (by simp)]
  have h0 : centerWeight q b 0 = 0 := by simp [centerWeight, primeLogWeight]
  have hphase : phase 0 = 1 := by simpa only [Nat.cast_zero] using core_phase_nat 0
  simp only [h0, Nat.cast_zero, zero_mul, hphase, mul_one]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, V, modelRange]
  have hsum : (∑ n ∈ Icc 1 ⌊X⌋₊, centerWeight q b n * phase ((n : ℝ) * β)) =
      primeSpectrum (fullPrefixPrimes X) ((b : ℝ) / q + β) := by
    unfold fullPrefixPrimes Erdos10.Uncond.upTo primeSpectrum
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hp : n.Prime
    · simp only [centerWeight, primeLogWeight, ite_eq_left hp, mul_add, core_phase_add, mul_assoc]
    · simp [centerWeight, primeLogWeight, hp]
  rw [hsum]
  ring

/-- The dropped primes have no more mass than θ at the lower cutoff. -/
private lemma cutoff_primes_error (ε₀ X α : ℝ) (hX : 0 ≤ X) :
    ‖primeSpectrum (fullPrefixPrimes X) α - primeSpectrum (Erdos10.Uncond.PP ε₀ X) α‖ ≤
      Real.log 4 * X ^ (1 - ε₀) := by
  let Y := X ^ (1 - ε₀)
  let F := fullPrefixPrimes X
  let f : ℕ → ℂ := fun p => (Real.log (p : ℝ) : ℂ) * phase ((p : ℝ) * α)
  have hp : Erdos10.Uncond.PP ε₀ X = F.filter (fun p : ℕ => Y < (p : ℝ)) := by
    ext p; simp [F, Y, fullPrefixPrimes, Erdos10.Uncond.PP, and_assoc]
  rw [hp, primeSpectrum, primeSpectrum]
  change ‖(∑ p ∈ F, f p) - ∑ p ∈ F.filter (fun p : ℕ => Y < (p : ℝ)), f p‖ ≤ _
  rw [← sum_filter_add_sum_filter_not F (fun p => Y < (p : ℝ)) f, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  have hnorm : ∀ p, ‖f p‖ = Real.log (p : ℝ) := by
    intro p
    by_cases h : p = 0
    · simp [f, h]
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
    simp only [f, norm_mul, core_phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hp)]
  simp only [hnorm]
  have hY : 0 ≤ Y := Real.rpow_nonneg hX _
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x hY)
  rw [Chebyshev.theta_eq_sum_Icc]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => ?_)
  · intro p hp
    have hprime : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
    have hpY : (p : ℝ) ≤ Y := le_of_not_gt (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff hY).mpr hpY⟩, hprime⟩
  · cases p with
    | zero => simp
    | succ p => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos p)

/-- On the fixed-denominator compact core, the unconditional cutoff-prime spectrum has
model `μ(q)/φ(q) · V .prefix X β`, with error `o(X)` uniform in `|β| ≤ T/X`.
No hypothesis of uniformity in the modulus (and no generalized Riemann hypothesis) is used. -/
theorem primeSpectrum_PP_fixedCore {ε₀ : ℝ} (hε₀ : 0 < ε₀) (_hε₁ : ε₀ < 1)
    {q b : ℕ} (hq : 1 ≤ q) (_hbq : b ≤ q) (hb : Nat.Coprime b q) {T : ℝ} (hT : 0 < T) :
    ∀ η > 0, ∀ᶠ X : ℝ in atTop, ∀ β : ℝ, |β| ≤ T / X →
      ‖primeSpectrum (Erdos10.Uncond.PP ε₀ X) ((b : ℝ) / q + β) -
        arcCoeff q * V .prefix X β‖ ≤ η * X := by
  intro η hη
  have hη₃ : 0 < η / 3 := by positivity
  let a : ℕ → ℂ := fun n => centerWeight q b n - arcCoeff q
  have ha : Tendsto (fun N : ℕ => (∑ n ∈ range N, a n) / (N : ℂ)) atTop (𝓝 0) := by
    have ht := (center_normalized_tendsto hq hb).sub (tendsto_const_nhds (x := arcCoeff q))
    simp only [sub_self] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [a, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div]
    field_simp
  have hcut : ∀ᶠ X : ℝ in atTop, Real.log 4 * X ^ (-ε₀) ≤ η / 3 := by
    have ht : Tendsto (fun X : ℝ => Real.log 4 * X ^ (-ε₀)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hε₀).const_mul (Real.log 4)
    exact ht.eventually (Iic_mem_nhds hη₃)
  filter_upwards [abel_fixed_core a ha hT hη₃, hcut, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (‖arcCoeff q‖ / (η / 3))] with X habel hcutX hX hcoeff β hβ
  have hX0 : 0 < X := by linarith
  have hNX : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * X := by
    rw [Nat.cast_succ]
    linarith [Nat.floor_le hX0.le]
  have hfull := habel (⌊X⌋₊ + 1) hNX β hβ
  dsimp [a] at hfull
  rw [centered_prefix_eq] at hfull
  have hconst : ‖arcCoeff q‖ ≤ (η / 3) * X := by
    simpa [mul_comm] using (div_le_iff₀ hη₃).mp hcoeff
  have htrunc : ‖primeSpectrum (fullPrefixPrimes X) ((b : ℝ) / q + β) -
      primeSpectrum (Erdos10.Uncond.PP ε₀ X) ((b : ℝ) / q + β)‖ ≤ (η / 3) * X := by
    refine (cutoff_primes_error ε₀ X _ hX0.le).trans ?_
    have hpow : X ^ (1 - ε₀) = X ^ (-ε₀) * X := by
      rw [show 1 - ε₀ = -ε₀ + 1 by ring, Real.rpow_add hX0, Real.rpow_one]
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcutX hX0.le
  set P := primeSpectrum (Erdos10.Uncond.PP ε₀ X) ((b : ℝ) / q + β)
  set F := primeSpectrum (fullPrefixPrimes X) ((b : ℝ) / q + β)
  set M := arcCoeff q * V .prefix X β
  calc
    ‖P - M‖ = ‖(P - F) + ((F - M) - arcCoeff q + arcCoeff q)‖ := by congr 1; ring
    _ ≤ ‖P - F‖ + (‖(F - M) - arcCoeff q‖ + ‖arcCoeff q‖) :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ η * X := by rw [norm_sub_rev P F]; linarith only [htrunc, hfull, hconst]

end
end Erdos10.Explicit.Signed

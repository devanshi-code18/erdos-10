import E6.Cantelli

/-!
# Corollary 8.12, the `D_∞` clauses: `Var D_∞ = Δ_K` and `Pr(D_∞ = 0) ≤ Δ_K/(1 + Δ_K)`

`D_∞` comes from Theorem 8.3(b) (`thm:fixed-local`): `D_z → D_∞` in `L²` on the probability
space of the residues `r ∈ \hat ℤ`, where `D_z(r)` depends only on `r mod P_z` and has the law of
the finite model `Dens (Q_z) K T r`, `r` uniform modulo `P_z`. These are taken as hypotheses
(`hlim`, `hm1`, `hm2`); the rest is kernel-checked:
* `Δ_{Q_z} → Δ_K` (the finite variances exhaust the series);
* first and second moments pass to the `L²` limit;
* Cantelli by Cauchy–Schwarz: `E D = E[D 1_{D ≠ 0}] ≤ ‖D‖₂ Pr(D ≠ 0)^{1/2}`.
-/

open Finset Filter MeasureTheory
open scoped Classical

namespace Erdos10.Variance

/-- The finite variance `Δ_Q = Σ_{e | P, e > 1}` (`e`-terms) equals the partial sum of `Δ_K`. -/
lemma finite_variance_eq (Q : Finset ℕ) [hQ : Fact (∀ q ∈ Q, q.Prime)] (hodd : ∀ q ∈ Q, q ≠ 2) (K : ℕ) :
    ∑ e ∈ (PP Q).divisors.filter (1 < ·),
      cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phi e (m : ZMod e)‖ ^ (2 * K) =
    ∑ e ∈ (PP Q).divisors.filter (1 < ·), deltaTerm K e := by
  refine sum_congr rfl (fun e he => ?_)
  simp only [mem_filter, Nat.mem_divisors] at he
  have hodde : Odd e := (odd_PP Q hodd).of_dvd_nat he.1.1
  have hsqe : Squarefree e := (squarefree_PP Q).squarefree_of_dvd he.1.1
  simp [deltaTerm, hodde, hsqe, he.2]

/-- `Δ_{Q_z} → Δ_K` as `z → ∞`, `Q_z` the odd primes up to `z`. -/
theorem finite_DeltaK_tendsto (K : ℕ) (hK : 1 ≤ K) :
    Tendsto (fun z => ∑ e ∈ (PP (Qy z)).divisors.filter (1 < ·), deltaTerm K e) atTop
      (nhds (DeltaK K)) := by
  have hsum : ∀ z, ∑ e ∈ (PP (Qy z)).divisors.filter (1 < ·), deltaTerm K e =
      ∑' e, (if e ∈ (PP (Qy z)).divisors.filter (1 < ·) then deltaTerm K e else 0) := by
    intro z
    rw [tsum_eq_sum (s := (PP (Qy z)).divisors.filter (1 < ·))]
    · exact sum_congr rfl (fun e he => by rw [if_pos he])
    · intro e he; rw [if_neg he]
  simp only [hsum]
  apply tendsto_tsum_of_dominated_convergence (summable_deltaTerm K hK)
  · intro e
    by_cases he : Odd e ∧ Squarefree e ∧ 1 < e
    · have he0 : 0 < e := by omega
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop e] with z hz
      have hdvd : e ∣ PP (Qy z) := by
        rw [← Nat.prod_primeFactors_of_squarefree he.2.1]
        apply Finset.prod_dvd_prod_of_subset
        intro q hq
        simp only [Qy, mem_filter, mem_range]
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqd := Nat.dvd_of_mem_primeFactors hq
        refine ⟨by have := Nat.le_of_dvd he0 hqd; omega, hqp, ?_⟩
        rintro rfl; exact (Nat.not_even_iff_odd.2 he.1) (even_iff_two_dvd.2 hqd)
      rw [if_pos (by simp only [mem_filter, Nat.mem_divisors]; exact ⟨⟨hdvd, PP_ne_zero _⟩, he.2.2⟩)]
    · have h0 : deltaTerm K e = 0 := by unfold deltaTerm; rw [if_neg he]
      simp [h0]
  · exact Eventually.of_forall (fun z e => by
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (deltaTerm_nonneg K e)]
      · simp [deltaTerm_nonneg K e])

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `∫ f = ⟪1, f⟫` in `L²` of a probability space. -/
lemma integral_eq_inner_one (f : Lp ℝ 2 μ) :
    ∫ ω, f ω ∂μ = @inner ℝ _ _ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℝ)) f := by
  rw [L2.inner_indicatorConstLp_one, Measure.restrict_univ]

lemma norm_sq_eq_integral (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ ω, (f ω) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1; ext ω; simp [sq]

/-- **Cantelli in `L²`.** If `E D = 1` and `E D² ≤ 1 + Δ` then `Pr(D = 0) ≤ Δ/(1 + Δ)`. -/
theorem cantelli_L2 (D : Lp ℝ 2 μ) (h1 : ∫ ω, D ω ∂μ = 1) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h2 : ∫ ω, (D ω) ^ 2 ∂μ ≤ 1 + Δ) : μ.real {ω | D ω = 0} ≤ Δ / (1 + Δ) := by
  have hmeas : MeasurableSet {ω | D ω ≠ 0} :=
    (Lp.stronglyMeasurable D).measurable (measurableSet_singleton 0).compl
  set A := {ω | D ω ≠ 0}
  have hA : ∫ ω in A, D ω ∂μ = ∫ ω, D ω ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun ω hω => by
      simp only [A, Set.mem_setOf_eq, not_not] at hω; exact hω)
  have hinner := L2.inner_indicatorConstLp_one hmeas (measure_ne_top μ A) D
  have hcs := real_inner_le_norm (indicatorConstLp 2 hmeas (measure_ne_top μ A) (1 : ℝ)) D
  rw [hinner, hA, h1, norm_indicatorConstLp (by norm_num) (by norm_num)] at hcs
  simp only [norm_one, one_mul, ENNReal.toReal_ofNat] at hcs
  -- `1 ≤ μ(A)^{1/2} ‖D‖`, so `1 ≤ μ(A) (1 + Δ)`
  have hD2 : ‖D‖ ^ 2 ≤ 1 + Δ := by rw [norm_sq_eq_integral]; exact h2
  have hμA : 0 ≤ μ.real A := measureReal_nonneg
  have hsq : (μ.real A ^ (1 / (2 : ℝ))) ^ 2 = μ.real A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμA]; norm_num
  have h3 : 1 ≤ μ.real A * (1 + Δ) := by
    have hpos : 0 ≤ μ.real A ^ (1 / (2 : ℝ)) * ‖D‖ := by positivity
    have := pow_le_pow_left₀ zero_le_one hcs 2
    rw [one_pow, mul_pow, hsq] at this
    nlinarith [mul_le_mul_of_nonneg_left hD2 hμA]
  have hcompl : μ.real {ω | D ω = 0} = 1 - μ.real A := by
    have : {ω | D ω = 0} = Aᶜ := by ext ω; simp [A]
    rw [this, measureReal_compl hmeas, probReal_univ]
  rw [hcompl]
  have h1Δ : 0 < 1 + Δ := by linarith
  rw [le_div_iff₀ h1Δ]
  nlinarith

/-- **Corollary 8.12, `D_∞` clauses, modulo Theorem 8.3(b).** Let `D z → D∞` in `L²`, where each
`D z` has the moments of the finite model `Dens (Q_z) K T_z` (`Q_z` the odd primes up to `z`,
`T_z = ord_{P_z}(2)`). Then `E D_∞ = 1`, `Var D_∞ = Δ_K`, and `Pr(D_∞ = 0) ≤ Δ_K/(1 + Δ_K)`. -/
theorem cor_fixed_cantelli_Dinf (K : ℕ) (hK : 1 ≤ K) (D : ℕ → Lp ℝ 2 μ) (Dinf : Lp ℝ 2 μ)
    (hlim : Tendsto D atTop (nhds Dinf))
    (hm1 : ∀ z, ∫ ω, D z ω ∂μ =
      ((PP (Qy z) : ℝ))⁻¹ * ∑ r, Dens (Qy z) K (ordTwo (PP (Qy z))) r)
    (hm2 : ∀ z, ∫ ω, (D z ω) ^ 2 ∂μ =
      ((PP (Qy z) : ℝ))⁻¹ * ∑ r, Dens (Qy z) K (ordTwo (PP (Qy z))) r ^ 2) :
    ∫ ω, Dinf ω ∂μ = 1 ∧ ∫ ω, (Dinf ω) ^ 2 ∂μ - (∫ ω, Dinf ω ∂μ) ^ 2 = DeltaK K ∧
      μ.real {ω | Dinf ω = 0} ≤ DeltaK K / (1 + DeltaK K) := by
  have hTV : ∀ z, ((PP (Qy z) : ℝ))⁻¹ * ∑ r, Dens (Qy z) K (ordTwo (PP (Qy z))) r = 1 ∧
      ((PP (Qy z) : ℝ))⁻¹ * ∑ r, Dens (Qy z) K (ordTwo (PP (Qy z))) r ^ 2 - 1 =
        ∑ e ∈ (PP (Qy z)).divisors.filter (1 < ·), deltaTerm K e := by
    intro z
    have hodd := Qy_odd z
    have h := thm_fixed_variance (Qy z) hodd K _ (ordTwo_pos (odd_PP (Qy z) hodd))
      (pow_orderOf_eq_one (2 : ZMod (PP (Qy z))))
    exact ⟨h.1, h.2.trans (finite_variance_eq (Qy z) hodd K)⟩
  -- first moment
  have hI1 : Tendsto (fun z => ∫ ω, D z ω ∂μ) atTop (nhds (∫ ω, Dinf ω ∂μ)) := by
    simp only [integral_eq_inner_one]
    exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp hlim
  have hE1 : ∫ ω, Dinf ω ∂μ = 1 := by
    have : ∀ z, ∫ ω, D z ω ∂μ = 1 := fun z => (hm1 z).trans (hTV z).1
    simp only [this] at hI1
    exact tendsto_nhds_unique hI1 tendsto_const_nhds
  -- second moment
  have hI2 : Tendsto (fun z => ∫ ω, (D z ω) ^ 2 ∂μ) atTop (nhds (∫ ω, (Dinf ω) ^ 2 ∂μ)) := by
    simp only [← norm_sq_eq_integral]
    exact ((continuous_norm.pow 2).tendsto Dinf).comp hlim
  have hE2 : ∫ ω, (Dinf ω) ^ 2 ∂μ = 1 + DeltaK K := by
    have hz : ∀ z, ∫ ω, (D z ω) ^ 2 ∂μ =
        1 + ∑ e ∈ (PP (Qy z)).divisors.filter (1 < ·), deltaTerm K e := by
      intro z; rw [hm2 z]; linarith [(hTV z).2]
    simp only [hz] at hI2
    exact tendsto_nhds_unique hI2 ((finite_DeltaK_tendsto K hK).const_add 1)
  refine ⟨hE1, by rw [hE2, hE1]; ring, ?_⟩
  exact cantelli_L2 Dinf hE1 (DeltaK_nonneg K) hE2.le

end Erdos10.Variance

namespace Erdos10.Variance

/-- `Δ_K/(1 + Δ_K) → 0` as `K → ∞`. -/
theorem DeltaK_ratio_tendsto_zero : Tendsto (fun K => DeltaK K / (1 + DeltaK K)) atTop (nhds 0) := by
  have h := DeltaK_tendsto_zero
  have := h.div (tendsto_const_nhds.add h) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  rw [zero_div] at this
  exact this

/-- **Corollary 8.12, last sentence, deduction.** If (Theorem 8.3(b), under Hypothesis 8.2) the
upper density of odd `n` that are not `p + (at most K powers of 2)` is at most `Pr(D_∞ = 0)`, then
it is at most `Δ_K/(1 + Δ_K)`, which tends to `0` as `K → ∞` (`DeltaK_ratio_tendsto_zero`). -/
theorem cor_fixed_cantelli_last {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (K : ℕ) (Dinf : MeasureTheory.Lp ℝ 2 μ)
    (hE1 : ∫ ω, Dinf ω ∂μ = 1) (hE2 : ∫ ω, (Dinf ω) ^ 2 ∂μ = 1 + DeltaK K)
    (udens : ℝ) (h83b : udens ≤ μ.real {ω | Dinf ω = 0}) :
    udens ≤ DeltaK K / (1 + DeltaK K) :=
  h83b.trans (cantelli_L2 Dinf hE1 (DeltaK_nonneg K) hE2.le)

end Erdos10.Variance

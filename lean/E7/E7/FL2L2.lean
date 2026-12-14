import E1.FixedLocalInterface
import E6.Dinfty

/-!
# E7 / Theorem 8.3 (b): `D_z → D_∞` in `L²`, with the finite-model moments

Paper v23, Theorem 8.3(b): "the limit `D_∞ = lim_z D_z` exists almost surely and in `L²`". E1 proved
the almost-sure convergence (`Erdos10.E1.densityLimit_ae`). Here (`fixedLocal_L2`):
* `D_z = profiniteDensity k z` lies in `L²(residueMeasure)` and has the moments of E6's finite
  model `Dens (Q_z) k (ord_{P_z} 2)` (`Q_z` = E6's `Qy z`, the odd primes `≤ z`);
* `D_z → D_∞` in `L²`, and `D_∞ = densityLimit k` almost everywhere.
This is exactly the hypothesis package (`hlim`, `hm1`, `hm2`) of E6's
`Erdos10.Variance.cor_fixed_cantelli_Dinf`; `cantelli_densityLimit` plugs it in.

Proof: martingale differences are orthogonal (`E[D_n D_m] = E[D_n²]`, `n ≤ m`, by the
conditional expectation of E1's martingale), so `‖D_m − D_n‖₂² = Δ_{Q_m} − Δ_{Q_n}`, and
`Δ_{Q_z} ↑ Δ_K < ∞` (E6's variance identity and Romanoff) makes `(D_z)` Cauchy in `L²`; the `L²`
limit agrees a.e. with the a.e. limit along a subsequence.
Tier T1 (kernel, given E1/E6).
-/

open MeasureTheory Filter Topology Finset

namespace E7.FL2

open Erdos10.E1

lemma oddPrimesLE_eq_Qy (z : ℕ) : oddPrimesLE z = Erdos10.Variance.Qy z := by
  ext q
  simp only [oddPrimesLE, Erdos10.Variance.Qy, Finset.mem_erase, Nat.primesLE, Nat.primesBelow,
    Finset.mem_filter, Finset.mem_range]
  tauto

abbrev Qe (z : ℕ) : Finset ℕ := oddPrimesLE z

instance factQe (z : ℕ) : Fact (∀ q ∈ Qe z, q.Prime) := ⟨fun q hq => (oddPrimesLE_spec z q hq).1⟩

lemma pd_eq (k z : ℕ) (r : Residues) : profiniteDensity k z r =
    Erdos10.Variance.Dens (Qe z) k (Erdos10.Variance.ordTwo (Erdos10.Variance.PP (Qe z)))
      (finiteProjection (Qe z) (oddPrimesLE_spec z) r) := rfl

lemma pd_le (k z : ℕ) (r : Residues) : profiniteDensity k z r ≤ (Erdos10.Variance.VV (Qe z))⁻¹ := by
  rw [pd_eq]
  unfold Erdos10.Variance.Dens
  set T := Erdos10.Variance.ordTwo (Erdos10.Variance.PP (Qe z))
  have hV : 0 < Erdos10.Variance.VV (Qe z) :=
    Erdos10.Variance.VV_pos (Qe z) (fun q hq => ne_of_gt (oddPrimesLE_spec z q hq).2)
  have hc : ((univ.filter fun a : Fin k → Fin T => IsUnit
      (finiteProjection (Qe z) (oddPrimesLE_spec z) r - Erdos10.Variance.shift (Erdos10.Variance.PP (Qe z)) a)).card : ℝ)
      ≤ (T : ℝ) ^ k := by
    have := card_filter_le (univ : Finset (Fin k → Fin T)) (fun a => IsUnit
      (finiteProjection (Qe z) (oddPrimesLE_spec z) r - Erdos10.Variance.shift (Erdos10.Variance.PP (Qe z)) a))
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
    exact_mod_cast this
  have h1 : ((T : ℝ) ^ k)⁻¹ * ((univ.filter fun a : Fin k → Fin T => IsUnit
      (finiteProjection (Qe z) (oddPrimesLE_spec z) r - Erdos10.Variance.shift (Erdos10.Variance.PP (Qe z)) a)).card : ℝ) ≤ 1 := by
    rcases eq_or_lt_of_le (show (0:ℝ) ≤ (T : ℝ) ^ k by positivity) with h | h
    · rw [← h]; simp
    · rw [inv_mul_le_iff₀ h, mul_one]; exact hc
  calc _ ≤ (Erdos10.Variance.VV (Qe z))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hV.le)
    _ = _ := mul_one _

lemma pd_memLp (k z : ℕ) : MemLp (profiniteDensity k z) 2 residueMeasure :=
  MemLp.of_bound (profiniteDensity_measurable k z).aestronglyMeasurable (Erdos10.Variance.VV (Qe z))⁻¹
    (ae_of_all _ (fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (profiniteDensity_nonneg k z r)]; exact pd_le k z r))

lemma pd_integrable (k z : ℕ) : Integrable (profiniteDensity k z) residueMeasure :=
  (pd_memLp k z).integrable (by norm_num)

lemma pd_mul_integrable (k n m : ℕ) : Integrable (fun r => profiniteDensity k n r * profiniteDensity k m r) residueMeasure :=
  (pd_memLp k n).integrable_mul (pd_memLp k m)

/-- the `L²` elements -/
noncomputable def DL2 (k z : ℕ) : Lp ℝ 2 residueMeasure := (pd_memLp k z).toLp _

lemma DL2_ae (k z : ℕ) : (DL2 k z : Residues → ℝ) =ᵐ[residueMeasure] profiniteDensity k z :=
  (pd_memLp k z).coeFn_toLp

/-- integrals of functions of the finite projection -/
lemma integral_proj (z : ℕ) (f : ZMod (Erdos10.Variance.PP (Qe z)) → ℝ) :
    ∫ r, f (finiteProjection (Qe z) (oddPrimesLE_spec z) r) ∂residueMeasure =
      ((Erdos10.Variance.PP (Qe z) : ℝ))⁻¹ * ∑ x, f x := by
  rw [← integral_map (finiteProjection_measurable (Qe z) (oddPrimesLE_spec z)).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, finiteProjection_measure, integral_smul_measure,
    integral_count]
  simp [ENNReal.toReal_inv]

/-- martingale differences are orthogonal: `E[D_n D_m] = E[D_n²]` for `n ≤ m` -/
lemma integral_mul_eq (k n m : ℕ) (h : n ≤ m) :
    ∫ r, profiniteDensity k n r * profiniteDensity k m r ∂residueMeasure =
      ∫ r, profiniteDensity k n r ^ 2 ∂residueMeasure := by
  have hmart := (profiniteDensity_martingale k).2 n m h
  have hsm : StronglyMeasurable[residueFiltration n] (profiniteDensity k n) := (profiniteDensity_martingale k).1 n
  have h1 := condExp_stronglyMeasurable_mul_of_bound (residueFiltration.le n) hsm (pd_integrable k m)
    (Erdos10.Variance.VV (Qe n))⁻¹ (ae_of_all _ (fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (profiniteDensity_nonneg k n r)]; exact pd_le k n r))
  calc ∫ r, profiniteDensity k n r * profiniteDensity k m r ∂residueMeasure
      = ∫ r, (residueMeasure[profiniteDensity k n * profiniteDensity k m | residueFiltration n]) r ∂residueMeasure :=
        (integral_condExp (residueFiltration.le n)).symm
    _ = ∫ r, (profiniteDensity k n * residueMeasure[profiniteDensity k m | residueFiltration n]) r ∂residueMeasure :=
        integral_congr_ae h1
    _ = ∫ r, profiniteDensity k n r ^ 2 ∂residueMeasure := by
        apply integral_congr_ae
        filter_upwards [hmart] with r hr
        simp only [Pi.mul_apply, hr, sq]

/-- the finite variance `Δ_Q` (partial sum of `Δ_K`) -/
noncomputable def DeltaFin (k : ℕ) (Q : Finset ℕ) : ℝ :=
  ∑ e ∈ (Erdos10.Variance.PP Q).divisors.filter (1 < ·), Erdos10.Variance.deltaTerm k e

lemma Qe_odd (z : ℕ) : ∀ q ∈ Qe z, q ≠ 2 := fun q hq => ne_of_gt (oddPrimesLE_spec z q hq).2

lemma moment1_fin (k z : ℕ) : ∫ r, profiniteDensity k z r ∂residueMeasure =
    ((Erdos10.Variance.PP (Qe z) : ℝ))⁻¹ * ∑ x, Erdos10.Variance.Dens (Qe z) k
      (Erdos10.Variance.ordTwo (Erdos10.Variance.PP (Qe z))) x := by
  rw [show (fun r => profiniteDensity k z r) = fun r => Erdos10.Variance.Dens (Qe z) k
      (Erdos10.Variance.ordTwo (Erdos10.Variance.PP (Qe z))) (finiteProjection (Qe z) (oddPrimesLE_spec z) r)
      from funext (pd_eq k z)]
  exact integral_proj z _

lemma moment2_fin (k z : ℕ) : ∫ r, profiniteDensity k z r ^ 2 ∂residueMeasure =
    ((Erdos10.Variance.PP (Qe z) : ℝ))⁻¹ * ∑ x, Erdos10.Variance.Dens (Qe z) k
      (Erdos10.Variance.ordTwo (Erdos10.Variance.PP (Qe z))) x ^ 2 := by
  rw [show (fun r => profiniteDensity k z r ^ 2) = fun r => Erdos10.Variance.Dens (Qe z) k
      (Erdos10.Variance.ordTwo (Erdos10.Variance.PP (Qe z))) (finiteProjection (Qe z) (oddPrimesLE_spec z) r) ^ 2
      from funext (fun r => by rw [pd_eq])]
  exact integral_proj z (fun x => Erdos10.Variance.Dens (Qe z) k
      (Erdos10.Variance.ordTwo (Erdos10.Variance.PP (Qe z))) x ^ 2)

lemma moment2_eq (k z : ℕ) : ∫ r, profiniteDensity k z r ^ 2 ∂residueMeasure = 1 + DeltaFin k (Qe z) := by
  rw [moment2_fin]
  have hodd := Qe_odd z
  have h := Erdos10.Variance.thm_fixed_variance (Qe z) hodd k _
    (Erdos10.Variance.ordTwo_pos (Erdos10.Variance.odd_PP (Qe z) hodd))
    (pow_orderOf_eq_one (2 : ZMod (Erdos10.Variance.PP (Qe z))))
  have h2 := h.2.trans (Erdos10.Variance.finite_variance_eq (Qe z) hodd k)
  unfold DeltaFin
  linarith

lemma DL2_sub_norm_sq (k n m : ℕ) (h : n ≤ m) :
    ‖DL2 k m - DL2 k n‖ ^ 2 = DeltaFin k (Qe m) - DeltaFin k (Qe n) := by
  rw [Erdos10.Variance.norm_sq_eq_integral]
  have hae : ((DL2 k m - DL2 k n : Lp ℝ 2 residueMeasure) : Residues → ℝ) =ᵐ[residueMeasure]
      fun r => profiniteDensity k m r - profiniteDensity k n r := by
    filter_upwards [Lp.coeFn_sub (DL2 k m) (DL2 k n), DL2_ae k m, DL2_ae k n] with r h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hint : ∫ r, ((DL2 k m - DL2 k n : Lp ℝ 2 residueMeasure) r) ^ 2 ∂residueMeasure =
      ∫ r, (profiniteDensity k m r - profiniteDensity k n r) ^ 2 ∂residueMeasure := by
    apply integral_congr_ae
    filter_upwards [hae] with r hr; rw [hr]
  rw [hint]
  have e : ∀ r, (profiniteDensity k m r - profiniteDensity k n r) ^ 2 =
      profiniteDensity k m r ^ 2 - 2 * (profiniteDensity k n r * profiniteDensity k m r) +
        profiniteDensity k n r ^ 2 := fun r => by ring
  simp_rw [e]
  have i1 : Integrable (fun r => profiniteDensity k m r ^ 2) residueMeasure := by
    have := pd_mul_integrable k m m; simpa [sq] using this
  have i2 : Integrable (fun r => profiniteDensity k n r ^ 2) residueMeasure := by
    have := pd_mul_integrable k n n; simpa [sq] using this
  have i3 : Integrable (fun r => 2 * (profiniteDensity k n r * profiniteDensity k m r)) residueMeasure :=
    (pd_mul_integrable k n m).const_mul 2
  have i13 : Integrable (fun r => profiniteDensity k m r ^ 2 -
      2 * (profiniteDensity k n r * profiniteDensity k m r)) residueMeasure := i1.sub i3
  rw [integral_add i13 i2, integral_sub i1 i3, integral_const_mul, integral_mul_eq k n m h,
    moment2_eq, moment2_eq]
  ring

lemma DeltaFin_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun z => DeltaFin k (Qe z)) atTop (𝓝 (Erdos10.Variance.DeltaK k)) := by
  have h := Erdos10.Variance.finite_DeltaK_tendsto k hk
  have e : ∀ z, DeltaFin k (Qe z) = ∑ e ∈ (Erdos10.Variance.PP (Erdos10.Variance.Qy z)).divisors.filter (1 < ·),
      Erdos10.Variance.deltaTerm k e := by
    intro z; unfold DeltaFin; rw [show Qe z = Erdos10.Variance.Qy z from oddPrimesLE_eq_Qy z]
  simp_rw [e]; exact h

lemma DL2_cauchy (k : ℕ) (hk : 1 ≤ k) : CauchySeq (DL2 k) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hc := (DeltaFin_tendsto k hk).cauchySeq
  rw [Metric.cauchySeq_iff] at hc
  obtain ⟨N, hN⟩ := hc (ε ^ 2) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hd := hN m hm n hn
  rw [Real.dist_eq] at hd
  rw [dist_eq_norm]
  have hsq : ‖DL2 k m - DL2 k n‖ ^ 2 < ε ^ 2 := by
    rcases le_total n m with h | h
    · rw [DL2_sub_norm_sq k n m h]; exact lt_of_le_of_lt (le_abs_self _) hd
    · rw [norm_sub_rev, DL2_sub_norm_sq k m n h, abs_sub_comm] at *; exact lt_of_le_of_lt (le_abs_self _) hd
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

/-- **Theorem 8.3 (b), the `L²` limit, in the form of E6's hypotheses.** For `k ≥ 1` there are
`D : ℕ → L²` and `D_∞ ∈ L²` (on the profinite residue space) with `D z = profiniteDensity k z` and
`D_∞ = densityLimit k` almost everywhere, `D z → D_∞` in `L²`, and `D z` has the first two moments
of the finite model on `Q_z` (E6's `Qy z`). -/
theorem fixedLocal_L2 (k : ℕ) (hk : 1 ≤ k) :
    ∃ (D : ℕ → Lp ℝ 2 residueMeasure) (Dinf : Lp ℝ 2 residueMeasure),
      Tendsto D atTop (𝓝 Dinf) ∧
      (∀ z, (D z : Residues → ℝ) =ᵐ[residueMeasure] profiniteDensity k z) ∧
      ((Dinf : Residues → ℝ) =ᵐ[residueMeasure] densityLimit k) ∧
      (∀ z, ∫ ω, D z ω ∂residueMeasure = ((Erdos10.Variance.PP (Erdos10.Variance.Qy z) : ℝ))⁻¹ *
        ∑ r, Erdos10.Variance.Dens (Erdos10.Variance.Qy z) k
          (Erdos10.Variance.ordTwo (Erdos10.Variance.PP (Erdos10.Variance.Qy z))) r) ∧
      (∀ z, ∫ ω, (D z ω) ^ 2 ∂residueMeasure = ((Erdos10.Variance.PP (Erdos10.Variance.Qy z) : ℝ))⁻¹ *
        ∑ r, Erdos10.Variance.Dens (Erdos10.Variance.Qy z) k
          (Erdos10.Variance.ordTwo (Erdos10.Variance.PP (Erdos10.Variance.Qy z))) r ^ 2) := by
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete (DL2_cauchy k hk)
  refine ⟨DL2 k, G, hG, DL2_ae k, ?_, ?_, ?_⟩
  · -- the L² limit is the a.e. limit
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae
    have hall : ∀ᵐ r ∂residueMeasure, ∀ z, (DL2 k z : Residues → ℝ) r = profiniteDensity k z r :=
      ae_all_iff.mpr (DL2_ae k)
    filter_upwards [hae, hall, densityLimit_ae k] with r h1 h2 h3
    have h4 : Tendsto (fun i => profiniteDensity k (ns i) r) atTop (𝓝 (densityLimit k r)) :=
      h3.comp hns.tendsto_atTop
    simp only [h2] at h1
    exact tendsto_nhds_unique h1 h4
  · intro z
    rw [integral_congr_ae (DL2_ae k z), moment1_fin]
    have e : ∀ Q : Finset ℕ, Q = Qe z → ∀ (h : ∀ q ∈ Q, q.Prime),
        ((Erdos10.Variance.PP (Qe z) : ℝ))⁻¹ * ∑ x, Erdos10.Variance.Dens (Qe z) k
          (Erdos10.Variance.ordTwo (Erdos10.Variance.PP (Qe z))) x =
        @HMul.hMul ℝ ℝ ℝ _ ((Erdos10.Variance.PP Q : ℝ))⁻¹ (@Finset.sum _ _ _ (@Finset.univ (ZMod (Erdos10.Variance.PP Q))
          (@ZMod.fintype _ (@Erdos10.Variance.neZero_prod Q ⟨h⟩)))
          (fun x => @Erdos10.Variance.Dens Q ⟨h⟩ k (Erdos10.Variance.ordTwo (Erdos10.Variance.PP Q)) x)) := by
      rintro Q rfl h; rfl
    exact e _ (oddPrimesLE_eq_Qy z).symm (Erdos10.Variance.fact_Qy z).out
  · intro z
    have hsq : ∫ ω, (DL2 k z ω) ^ 2 ∂residueMeasure = ∫ r, profiniteDensity k z r ^ 2 ∂residueMeasure := by
      apply integral_congr_ae; filter_upwards [DL2_ae k z] with r hr; rw [hr]
    rw [hsq, moment2_fin]
    have e : ∀ Q : Finset ℕ, Q = Qe z → ∀ (h : ∀ q ∈ Q, q.Prime),
        ((Erdos10.Variance.PP (Qe z) : ℝ))⁻¹ * ∑ x, Erdos10.Variance.Dens (Qe z) k
          (Erdos10.Variance.ordTwo (Erdos10.Variance.PP (Qe z))) x ^ 2 =
        @HMul.hMul ℝ ℝ ℝ _ ((Erdos10.Variance.PP Q : ℝ))⁻¹ (@Finset.sum _ _ _ (@Finset.univ (ZMod (Erdos10.Variance.PP Q))
          (@ZMod.fintype _ (@Erdos10.Variance.neZero_prod Q ⟨h⟩)))
          (fun x => @Erdos10.Variance.Dens Q ⟨h⟩ k (Erdos10.Variance.ordTwo (Erdos10.Variance.PP Q)) x ^ 2)) := by
      rintro Q rfl h; rfl
    exact e _ (oddPrimesLE_eq_Qy z).symm (Erdos10.Variance.fact_Qy z).out

/-- **Corollary 8.12 for the actual `D_∞`** (E6's `cor_fixed_cantelli_Dinf` with the hypotheses
discharged by `fixedLocal_L2`): `E D_∞ = 1`, `Var D_∞ = Δ_K`, `Pr(D_∞ = 0) ≤ Δ_K/(1 + Δ_K)`. -/
theorem cantelli_densityLimit (k : ℕ) (hk : 1 ≤ k) :
    ∫ r, densityLimit k r ∂residueMeasure = 1 ∧
    ∫ r, densityLimit k r ^ 2 ∂residueMeasure - (∫ r, densityLimit k r ∂residueMeasure) ^ 2 =
      Erdos10.Variance.DeltaK k ∧
    residueMeasure.real {r | densityLimit k r = 0} ≤
      Erdos10.Variance.DeltaK k / (1 + Erdos10.Variance.DeltaK k) := by
  obtain ⟨D, Dinf, hlim, _, hinf, hm1, hm2⟩ := fixedLocal_L2 k hk
  obtain ⟨h1, h2, h3⟩ := Erdos10.Variance.cor_fixed_cantelli_Dinf k hk D Dinf hlim hm1 hm2
  have e1 : ∫ r, densityLimit k r ∂residueMeasure = ∫ ω, Dinf ω ∂residueMeasure :=
    integral_congr_ae hinf.symm
  have e2 : ∫ r, densityLimit k r ^ 2 ∂residueMeasure = ∫ ω, (Dinf ω) ^ 2 ∂residueMeasure := by
    apply integral_congr_ae; filter_upwards [hinf] with r hr; rw [hr]
  have e3 : residueMeasure.real {r | densityLimit k r = 0} = residueMeasure.real {ω | Dinf ω = 0} := by
    apply measureReal_congr
    filter_upwards [hinf] with r hr
    rw [hr]
  refine ⟨e1 ▸ h1, by rw [e1, e2]; exact h2, e3 ▸ h3⟩

end E7.FL2

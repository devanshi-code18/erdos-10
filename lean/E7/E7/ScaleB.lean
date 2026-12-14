import E7.ScaleP3
import E7.P1Parseval
import E7.DyadicMass

/-!
# E7 / Theorem 8.6 (b), the necessity direction (`FixedScaleB`)

Tools: `integral_norm_sq_expsum` (Parseval for finite exponential sums,
`∫_0^1 |Σ_m t_m e(mα)|² = Σ t_m²`), `layer_split` (the layer-cake split of `∫|T|²|U|^{2k}` at the level
set of Lemma 8.4).
-/

open Finset Filter Real MeasureTheory

namespace E7.Scale

open E7.Char

lemma continuous_ee : Continuous ee := by
  unfold ee; fun_prop

/-- `∫_0^1 e(nα) dα = [n = 0]` -/
lemma integral_ee_int (n : ℤ) : ∫ α in (0 : ℝ)..1, ee (n * α) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [ee_zero]
  · unfold ee
    have hc : (2 * Real.pi * Complex.I * n : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, h]
    have e : ∀ α : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * ((n * α : ℝ) : ℂ)) =
        Complex.exp ((2 * Real.pi * Complex.I * n) * α) := by intro α; congr 1; push_cast; ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * Complex.I * n) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * Real.pi * Complex.I * n) * ((1 : ℝ) : ℂ) = n * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    have h2 : Complex.exp (2 * Real.pi * Complex.I * n) = 1 := by
      have := h1; push_cast at this; simpa using this
    simp [h2]

/-- **Parseval** for finite exponential sums -/
theorem integral_norm_sq_expsum (S : Finset ℕ) (t : ℕ → ℝ) :
    ∫ α in (0 : ℝ)..1, ‖∑ m ∈ S, (t m : ℂ) * ee (m * α)‖ ^ 2 = ∑ m ∈ S, t m ^ 2 := by
  have hpt : ∀ α : ℝ, (((‖∑ m ∈ S, (t m : ℂ) * ee (m * α)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ m ∈ S, ∑ m' ∈ S, ((t m * t m' : ℝ) : ℂ) * ee (((m : ℤ) - m' : ℤ) * α) := by
    intro α
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
    refine sum_congr rfl (fun m _ => sum_congr rfl (fun m' _ => ?_))
    rw [map_mul, Complex.conj_ofReal, ← ee_neg]
    have : ((((m : ℤ) - m' : ℤ) : ℝ) * α) = m * α + -(m' * α) := by push_cast; ring
    rw [this, ee_add]; push_cast; ring
  have hc : ∀ m m' : ℕ, Continuous
      (fun α : ℝ => ((t m * t m' : ℝ) : ℂ) * ee (((m : ℤ) - m' : ℤ) * α)) := fun m m' =>
    continuous_const.mul (continuous_ee.comp (continuous_const.mul continuous_id))
  have hint : ∀ m ∈ S, ∀ m' ∈ S, IntervalIntegrable
      (fun α : ℝ => ((t m * t m' : ℝ) : ℂ) * ee (((m : ℤ) - m' : ℤ) * α)) volume 0 1 :=
    fun m _ m' _ => (hc m m').intervalIntegrable _ _
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum (fun m _ =>
    (continuous_finsetSum S (fun m' _ => hc m m')).intervalIntegrable _ _)]
  rw [Complex.ofReal_sum]
  refine sum_congr rfl (fun m hm => ?_)
  rw [intervalIntegral.integral_finsetSum (fun m' hm' => hint m hm m' hm')]
  rw [sum_eq_single m]
  · rw [intervalIntegral.integral_const_mul, integral_ee_int]; simp; ring
  · intro m' _ hne
    rw [intervalIntegral.integral_const_mul, integral_ee_int]
    have : ((m : ℤ) - m' : ℤ) ≠ 0 := by omega
    simp [this]
  · intro h; exact absurd (by assumption) h

lemma continuous_Usum (L : ℕ) : Continuous (E7.Level.Usum L) := by
  unfold E7.Level.Usum
  exact continuous_finsetSum _ (fun a _ => continuous_ee.comp (continuous_const.mul continuous_id))

lemma norm_Usum_le (L : ℕ) (α : ℝ) : ‖E7.Level.Usum L α‖ ≤ L := by
  unfold E7.Level.Usum
  calc ‖∑ a ∈ Icc 1 L, ee (2 ^ a * α)‖ ≤ ∑ a ∈ Icc 1 L, ‖ee (2 ^ a * α)‖ := norm_sum_le _ _
    _ = L := by simp [norm_ee]

/-- **layer-cake split** of `∫_0^1 |T|²|U|^{2k}` at `𝓗(η₁)`, with Lemma 8.4 for `meas 𝓗(η₁)` -/
theorem layer_split (hMc : E7.Level.McDiarmid) (k L : ℕ) (hk : 1 ≤ k) (hL : 1 ≤ L) (η₁ B₀ : ℝ)
    (hη₁ : 0 < η₁) (T : ℝ → ℂ) (hT : Continuous T) (hTB : ∀ α, ‖T α‖ ≤ B₀) :
    ∫ α in (0 : ℝ)..1, ‖T α‖ ^ 2 * ‖E7.Level.Usum L α‖ ^ (2 * k) ≤
      η₁ ^ 2 * ((L : ℝ) ^ k) ^ 2 * (∫ α in (0 : ℝ)..1, ‖T α‖ ^ 2) +
        B₀ ^ 2 * ((L : ℝ) ^ k) ^ 2 * (4 * Real.exp (-η₁ ^ (2 / k : ℝ) * L / (4 * Real.pi ^ 2))) := by
  set N : ℝ := (L : ℝ) ^ k
  set c := η₁ ^ (1 / k : ℝ) * L
  set H' : Set ℝ := {α | c ≤ ‖E7.Level.Usum L α‖}
  have hU := continuous_Usum L
  have hH' : MeasurableSet H' :=
    measurableSet_le measurable_const (continuous_norm.comp hU).measurable
  have hB0 : 0 ≤ B₀ := (norm_nonneg _).trans (hTB 0)
  have hpow : (η₁ ^ (1 / k : ℝ)) ^ (2 * k) = η₁ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη₁.le]
    have : (1 / (k : ℝ)) * ((2 * k : ℕ) : ℝ) = 2 := by
      push_cast; field_simp
    rw [this]; norm_num
  -- pointwise
  have hpt : ∀ α : ℝ, ‖T α‖ ^ 2 * ‖E7.Level.Usum L α‖ ^ (2 * k) ≤
      η₁ ^ 2 * N ^ 2 * ‖T α‖ ^ 2 + B₀ ^ 2 * N ^ 2 * H'.indicator (1 : ℝ → ℝ) α := by
    intro α
    have hT2 : ‖T α‖ ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hTB α) 2
    have hN2 : N ^ 2 = (L : ℝ) ^ (2 * k) := by simp only [N]; rw [← pow_mul, mul_comm]
    by_cases hα : α ∈ H'
    · rw [Set.indicator_of_mem hα, Pi.one_apply, mul_one]
      have hU2 : ‖E7.Level.Usum L α‖ ^ (2 * k) ≤ (L : ℝ) ^ (2 * k) :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_Usum_le L α) _
      have h1 : ‖T α‖ ^ 2 * ‖E7.Level.Usum L α‖ ^ (2 * k) ≤ B₀ ^ 2 * N ^ 2 := by
        rw [hN2]; exact mul_le_mul hT2 hU2 (by positivity) (by positivity)
      have h2 : 0 ≤ η₁ ^ 2 * N ^ 2 * ‖T α‖ ^ 2 := by positivity
      linarith
    · rw [Set.indicator_of_notMem hα, mul_zero, add_zero]
      have hlt : ‖E7.Level.Usum L α‖ < c := lt_of_not_ge hα
      have hU2 : ‖E7.Level.Usum L α‖ ^ (2 * k) ≤ c ^ (2 * k) :=
        pow_le_pow_left₀ (norm_nonneg _) hlt.le _
      have hc : c ^ (2 * k) = η₁ ^ 2 * N ^ 2 := by
        simp only [c, N]; rw [mul_pow, hpow, ← pow_mul, mul_comm k 2]
      rw [hc] at hU2
      calc ‖T α‖ ^ 2 * ‖E7.Level.Usum L α‖ ^ (2 * k) ≤ ‖T α‖ ^ 2 * (η₁ ^ 2 * N ^ 2) :=
            mul_le_mul_of_nonneg_left hU2 (by positivity)
        _ = η₁ ^ 2 * N ^ 2 * ‖T α‖ ^ 2 := by ring
  have hcT : Continuous (fun α => ‖T α‖ ^ 2) := (continuous_norm.comp hT).pow 2
  have hint1 : IntervalIntegrable (fun α => ‖T α‖ ^ 2 * ‖E7.Level.Usum L α‖ ^ (2 * k)) volume 0 1 :=
    (hcT.mul ((continuous_norm.comp hU).pow _)).intervalIntegrable _ _
  have hind : IntervalIntegrable (H'.indicator (1 : ℝ → ℝ)) volume 0 1 := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (by simp) ).indicator hH'
  have hint2 : IntervalIntegrable (fun α => η₁ ^ 2 * N ^ 2 * ‖T α‖ ^ 2 + B₀ ^ 2 * N ^ 2 * H'.indicator (1 : ℝ → ℝ) α)
      volume 0 1 :=
    ((hcT.const_mul _).intervalIntegrable _ _).add (hind.const_mul _)
  have hmono := intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 (fun α _ => hpt α)
  rw [intervalIntegral.integral_add ((hcT.const_mul _).intervalIntegrable _ _) (hind.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  -- the measure of the level set
  have hmeas : ∫ α in (0 : ℝ)..1, H'.indicator (1 : ℝ → ℝ) α ≤
      4 * Real.exp (-η₁ ^ (2 / k : ℝ) * L / (4 * Real.pi ^ 2)) := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_indicator_one hH',
      Measure.real, Measure.restrict_apply hH']
    have hsub : H' ∩ Set.Ioc 0 1 ⊆ {α : ℝ | α ∈ Set.Ico 0 1 ∧ η₁ ^ (1 / k : ℝ) * L ≤ ‖E7.Level.Usum L α‖} ∪ {1} := by
      intro α ⟨h1, h2⟩
      by_cases h : α = 1
      · right; exact h
      · left; exact ⟨⟨h2.1.le, lt_of_le_of_ne h2.2 h⟩, h1⟩
    have hlev := E7.Level.level_set_H hMc L k hL η₁ hη₁
    have hle : volume (H' ∩ Set.Ioc 0 1) ≤ ENNReal.ofReal (4 * Real.exp (-η₁ ^ (2 / k : ℝ) * L / (4 * Real.pi ^ 2))) :=
      calc volume (H' ∩ Set.Ioc 0 1) ≤ volume ({α : ℝ | α ∈ Set.Ico 0 1 ∧ η₁ ^ (1 / k : ℝ) * L ≤ ‖E7.Level.Usum L α‖} ∪ {1}) :=
            measure_mono hsub
        _ ≤ volume {α : ℝ | α ∈ Set.Ico 0 1 ∧ η₁ ^ (1 / k : ℝ) * L ≤ ‖E7.Level.Usum L α‖} + volume ({1} : Set ℝ) :=
            measure_union_le _ _
        _ = volume {α : ℝ | α ∈ Set.Ico 0 1 ∧ η₁ ^ (1 / k : ℝ) * L ≤ ‖E7.Level.Usum L α‖} := by
            rw [Real.volume_singleton, add_zero]
        _ ≤ _ := hlev
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hfin := mul_le_mul_of_nonneg_left hmeas (show 0 ≤ B₀ ^ 2 * N ^ 2 by positivity)
  linarith


/-! ## The arithmetic of the exponents -/

/-- eventually `log X ≤ 4L log 2` -/
lemma log_le_four_box (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ X : ℕ in atTop, Real.log X ≤ 4 * Erdos10.E1.exponentBoxLength k X * Real.log 2 := by
  have hl2 := Real.log_two_gt_d9
  set M : ℝ := (Real.log (16 * k) + 1) / (4 * Real.log 2 - 1)
  have hden : 0 < 4 * Real.log 2 - 1 := by linarith
  filter_upwards [E7.FL2.box_ge k hk (⌈M⌉₊), eventually_ge_atTop 1] with X hL hX
  set L := Erdos10.E1.exponentBoxLength k X
  have h1 := E7.FL2.log_le_box k X hk hX
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have h2 : Real.log X ≤ Real.log (2 * X) := Real.log_le_log (by linarith) (by linarith)
  have hLM : M ≤ L := (Nat.le_ceil M).trans (by exact_mod_cast hL)
  have h3 : Real.log (16 * k) + 1 ≤ (4 * Real.log 2 - 1) * L := by
    have := mul_le_mul_of_nonneg_left hLM hden.le
    simp only [M] at this; rwa [mul_div_cancel₀ _ hden.ne'] at this
  nlinarith

/-- `A ≤ BL ⟹ A^{1/k} L^{1−1/k} ≤ B^{1/k} L` -/
lemma rpow_expo_le (k : ℕ) (hk : 1 ≤ k) (A B L : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 < L) (h : A ≤ B * L) :
    A ^ (1 / (k : ℝ)) * L ^ (1 - 1 / (k : ℝ)) ≤ B ^ (1 / (k : ℝ)) * L := by
  have hk0 : (0 : ℝ) < 1 / (k : ℝ) := by
    have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    positivity
  rw [Real.rpow_sub hL, Real.rpow_one]
  have hLk : 0 < L ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hL _
  have h1 : A ^ (1 / (k : ℝ)) ≤ (B * L) ^ (1 / (k : ℝ)) := Real.rpow_le_rpow hA h hk0.le
  rw [Real.mul_rpow hB hL.le] at h1
  rw [mul_div_assoc', div_le_iff₀ hLk]
  have := mul_le_mul_of_nonneg_right h1 hL.le
  nlinarith

/-! ## `Var_Q` as a shifted sum of `t = (Λ − Λ_Q)1_{I'}` -/

/-- `t = (Λ − Λ_Q)·1_{I'}` -/
noncomputable def tfun (X Q : ℕ) (m : ℕ) : ℝ :=
  if m ∈ Ip X then (ArithmeticFunction.vonMangoldt m : ℝ) - E7.LS.LamQ Q m else 0

lemma tfun_supp (X Q m : ℕ) (h : tfun X Q m ≠ 0) : m ∈ Ip X := by
  unfold tfun at h; split_ifs at h with hm
  · exact hm
  · exact absurd rfl h

lemma VarQ_eq (k X Q : ℕ) (hk : 1 ≤ k) (hX : 4 * k ≤ X) :
    VarQ k X Q = ∑ n ∈ Ioc X (2 * X), (∑ a : Fin k → Fin (Erdos10.E1.exponentBoxLength k X),
      tfun X Q (n - Erdos10.E1.fixedShift k (Erdos10.E1.exponentBoxLength k X) a)) ^ 2 := by
  unfold VarQ
  refine sum_congr rfl (fun n hn => ?_)
  congr 1
  unfold E7.FL2.RR E7.LS.RS
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun a _ => ?_)
  have hs4 : 4 * Erdos10.E1.fixedShift k (Erdos10.E1.exponentBoxLength k X) a ≤ X :=
    le_trans (Nat.mul_le_mul_left 4 (E7.FL2.fixedShift_le k _ a)) (E7.FL2.box_le k X hk hX)
  have hnI := mem_Ioc.mp hn
  have hmem : n - Erdos10.E1.fixedShift k (Erdos10.E1.exponentBoxLength k X) a ∈ Ip X := by
    unfold Ip; rw [mem_Icc]; omega
  unfold tfun
  rw [if_pos hmem]
  rfl

lemma T_eq (X Q : ℕ) (α : ℝ) :
    ∑ m ∈ Ip X, (tfun X Q m : ℂ) * ee (m * α) = Sexp X α - SQexp Q X α := by
  unfold Sexp SQexp
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun m hm => ?_)
  unfold tfun; rw [if_pos hm]; push_cast; ring

lemma sum_tfun_sq (X Q : ℕ) :
    ∑ m ∈ Ip X, tfun X Q m ^ 2 = ∑ m ∈ Ip X, ((ArithmeticFunction.vonMangoldt m : ℝ) - E7.LS.LamQ Q m) ^ 2 :=
  sum_congr rfl (fun m hm => by unfold tfun; rw [if_pos hm])

/-! ## Theorem 8.6 (b) -/

open Erdos10.Variance E7.FL2 in
set_option maxHeartbeats 4000000 in
/-- **Theorem 8.6 (b)** (necessity), modulo the dual large sieve (for 8.5(iii)) and `McDiarmid`
(Lemma 8.4); `DyadicMass` (E7, proved) and `P1Parseval` (E7, proved) are used as theorems -/
theorem fixedScaleB (hLS : E7.LS.DualLargeSieve) (hMc : E7.Level.McDiarmid) (k : ℕ) (hk : 2 ≤ k) :
    FixedScaleB k := by
  have hG := E7.CollisionCons.dyadic_mass
  have hP1 := E7.P1.p1_parseval
  intro C₀ hC₀ hC₀b δ hδ hδF
  have hk1 : 1 ≤ k := by omega
  set μ0 := Erdos10.E1.residueMeasure.real {r | Erdos10.E1.densityLimit k r = 0}
  obtain ⟨η, hη, hη4⟩ := measure_zero_limit k (δ / 8) (by positivity)
  set ε := Real.sqrt 2 * η with hεdef
  have hε : 0 < ε := by positivity
  have hεη : δ / 2 * ε ^ 2 = δ * η ^ 2 := by
    simp only [ε]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  refine ⟨ε, hε, ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A := δ / 2 * ε ^ 2 / (64 * C₀ * Real.log 2) with hAdef
  have hA : 0 < A := by positivity
  set cδ := A ^ (1 / (k : ℝ)) / (8 * Real.pi ^ 2) with hcδdef
  have hcδ : 0 < cδ := by positivity
  set ε₁ := δ * η ^ 2 / 4 with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨z₀, hz₀⟩ := E7.LS.ls_iii hLS hG k hk ε₁ hε₁
  obtain ⟨z, hzz₀, hzm⟩ :=
    ((eventually_ge_atTop z₀).and (measure_small_density k η (δ / 8) hη (by positivity))).exists
  have hV : 0 < VV (Qz z) := Vz_pos z
  have hPn : 0 < PP (Qz z) := (Pz_odd z).pos
  have hP0 : (0:ℝ) < PP (Qz z) := by exact_mod_cast hPn
  set Ssm := univ.filter (fun x : ZMod (PP (Qz z)) => Dens (Qz z) k (ordTwo (PP (Qz z))) x < 3 * η)
  have hSsm : (Ssm.card : ℝ) ≤ PP (Qz z) * (μ0 + δ / 4) := by
    have hcyl := measure_cylinder k z (3 * η)
    have : (Ssm.card : ℝ) / PP (Qz z) ≤ μ0 + δ / 4 := by
      have e : (Ssm.card : ℝ) / PP (Qz z) =
          Erdos10.E1.residueMeasure.real {r | Erdos10.E1.profiniteDensity k z r < 3 * η} := hcyl.symm
      rw [e]; linarith
    rw [div_le_iff₀ hP0] at this; linarith
  set L₁ : ℕ := ⌈(k * ordTwo (PP (Qz z)) : ℝ) / (VV (Qz z) * η)⌉₊ + 1
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℕ, 16 * (PP (Qz z) : ℝ) / δ ≤ X₁ :=
    ⟨⌈16 * (PP (Qz z) : ℝ) / δ⌉₊, Nat.le_ceil _⟩
  have hp2X : ∀ᶠ X : ℕ in atTop, ∑ m ∈ Icc 1 (2 * X), hp m ≤ η * δ / 16 * ((2 * X : ℕ) : ℝ) :=
    (tendsto_atTop_mono (fun X => by omega : ∀ X : ℕ, X ≤ 2 * X) tendsto_id).eventually
      (hp_small (η * δ / 16) (by positivity))
  filter_upwards [hδF, hC₀b, Qc_ge k hk1 cδ hcδ (PP (Qz z)), Qc_sq k hk cδ hcδ, box_ge k hk1 L₁,
    eventually_ge_atTop (max (64 * k ^ 2) (X₁ + 3)), hp2X, log_le_four_box k hk1] with
    X hdens hCX hQge hQsq hLX hX hH hlog4
  set L := Erdos10.E1.exponentBoxLength k X
  set N : ℝ := (L : ℝ) ^ k
  set Q := Qc cδ k X
  have hX64 : 64 * k ^ 2 ≤ X := le_of_max_le_left hX
  have hX1 : X₁ + 3 ≤ X := le_of_max_le_right hX
  have hX4 : 4 * k ≤ X := by nlinarith
  have hXr : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX3 : (3:ℝ) ≤ X := by exact_mod_cast (show 3 ≤ X by omega)
  have hL1 : 1 ≤ L := by
    have : 1 ≤ L₁ := by simp only [L₁]; omega
    omega
  have hLr : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hN : 0 < N := by positivity
  have hLη : (VV (Qz z))⁻¹ * (k * ordTwo (PP (Qz z)) / L) ≤ η := by
    have h1 : (k * ordTwo (PP (Qz z)) : ℝ) / (VV (Qz z) * η) ≤ L := by
      have := Nat.le_ceil ((k * ordTwo (PP (Qz z)) : ℝ) / (VV (Qz z) * η))
      have h2 : (L₁ : ℝ) ≤ L := by exact_mod_cast hLX
      simp only [L₁] at h2; push_cast at h2; linarith
    rw [div_le_iff₀ (by positivity)] at h1
    rw [inv_mul_le_iff₀ hV, div_le_iff₀ hLr]
    linarith
  have hcount := count_failures k z X hk1 hX4 hL1 η hη hLη
  set W := ∑ n ∈ Ioc X (2 * X), (RR k L n - Rz k z L n) ^ 2
  -- the failures
  set F := Erdos10.E1.oddFailures k X
  have hFlow : (μ0 + δ) * X / 2 ≤ (F.card : ℝ) := by
    have h := hdens
    unfold Erdos10.E1.dyadicOddFailureDensity at h
    rw [le_div_iff₀ hXr] at h; linarith
  have hsm : (Ssm.card : ℝ) * ((X : ℝ) / (2 * (PP (Qz z) : ℕ)) + 1) ≤ (μ0 + δ / 4) * X / 2 + PP (Qz z) := by
    have hSsmP : (Ssm.card : ℝ) ≤ PP (Qz z) := by
      have : Ssm.card ≤ PP (Qz z) := (card_filter_le _ _).trans (by rw [card_univ, ZMod.card])
      exact_mod_cast this
    have e : (Ssm.card : ℝ) * ((X : ℝ) / (2 * (PP (Qz z) : ℕ)) + 1) =
        (Ssm.card : ℝ) / PP (Qz z) * (X / 2) + Ssm.card := by field_simp
    rw [e]
    have h1 : (Ssm.card : ℝ) / PP (Qz z) ≤ μ0 + δ / 4 := by rw [div_le_iff₀ hP0]; linarith
    have := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ X / 2 by positivity)
    linarith
  have hconst : (PP (Qz z) : ℝ) ≤ X * δ / 16 := by
    have h2 : (X₁ : ℝ) ≤ X := by exact_mod_cast (show X₁ ≤ X by omega)
    have h3 : 16 * (PP (Qz z) : ℝ) / δ ≤ X := hX₁.trans h2
    rw [div_le_iff₀ hδ] at h3; linarith
  have hHdiv : (∑ m ∈ Icc 1 (2 * X), hp m) / (2 * η) ≤ X * δ / 16 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast at hH
    nlinarith
  -- `Var(R − R_z) ≥ δη²XN²`
  have hWlow : δ * η ^ 2 * X * N ^ 2 ≤ W := by
    have h1 : δ * X / 4 ≤ W / (4 * η ^ 2 * N ^ 2) := by linarith
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  -- `Var(R − R_z) ≤ 2Var_Q + 2ε₁XN²`
  have hls := hz₀ z hzz₀ X Q hX64 hQsq hQge
  have hWup : W ≤ 2 * VarQ k X Q + 2 * (ε₁ * X * N ^ 2) := by
    have hpt : ∀ n ∈ Ioc X (2 * X), (RR k L n - Rz k z L n) ^ 2 ≤
        2 * (RR k L n - E7.LS.RS k L ((Icc 1 Q).filter Odd) n) ^ 2 +
          2 * (E7.LS.RS k L ((Icc 1 Q).filter Odd) n - E7.LS.RS k L (PP (Qz z)).divisors n) ^ 2 := by
      intro n _
      rw [RS_divisors_eq_Rz]
      nlinarith [sq_nonneg (RR k L n - 2 * E7.LS.RS k L ((Icc 1 Q).filter Odd) n + Rz k z L n)]
    calc W ≤ ∑ n ∈ Ioc X (2 * X), (2 * (RR k L n - E7.LS.RS k L ((Icc 1 Q).filter Odd) n) ^ 2 +
          2 * (E7.LS.RS k L ((Icc 1 Q).filter Odd) n - E7.LS.RS k L (PP (Qz z)).divisors n) ^ 2) :=
          sum_le_sum hpt
      _ = 2 * VarQ k X Q + 2 * ∑ n ∈ Ioc X (2 * X),
          (E7.LS.RS k L ((Icc 1 Q).filter Odd) n - E7.LS.RS k L (PP (Qz z)).divisors n) ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]; rfl
      _ ≤ 2 * VarQ k X Q + 2 * (ε₁ * X * N ^ 2) := by linarith [hls]
  have hVarlow : δ * η ^ 2 * X * N ^ 2 / 4 ≤ VarQ k X Q := by
    simp only [ε₁] at hWup; nlinarith
  -- the upper bound through the layer-cake split, by contradiction
  by_contra hcon
  push_neg at hcon
  set B₀ := Real.sqrt (δ / 2 * ε ^ 2 / 32) * Real.sqrt X * Real.exp (cδ * Lpow k X)
  have hcon' : ∀ α : ℝ, ‖Sexp X α - SQexp Q X α‖ ≤ B₀ := fun α => (hcon α).le
  set t := tfun X Q
  have hVeq := VarQ_eq k X Q hk1 hX4
  have hP := hP1 k X t hX4 (fun m hm => tfun_supp X Q m hm)
  have hTeq : ∀ α, ∑ m ∈ Ip X, (t m : ℂ) * E7.Char.ee (m * α) = Sexp X α - SQexp Q X α := T_eq X Q
  have hTc : Continuous (fun α : ℝ => ∑ m ∈ Ip X, (t m : ℂ) * E7.Char.ee (m * α)) :=
    continuous_finsetSum _ (fun m _ => continuous_const.mul (continuous_ee.comp (continuous_const.mul continuous_id)))
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  set η₁ := Real.sqrt (δ * η ^ 2 / (16 * C₀ * Real.log X))
  have hη₁ : 0 < η₁ := Real.sqrt_pos.mpr (by positivity)
  have hη₁sq : η₁ ^ 2 = δ * η ^ 2 / (16 * C₀ * Real.log X) := Real.sq_sqrt (by positivity)
  have hsplit := layer_split hMc k L hk1 hL1 η₁ B₀ hη₁ _ hTc (fun α => by rw [hTeq]; exact hcon' α)
  rw [integral_norm_sq_expsum] at hsplit
  have hSig : ∑ m ∈ Ip X, t m ^ 2 ≤ C₀ * X * Real.log X := by
    rw [sum_tfun_sq]; exact hCX Q hQsq
  set E := Real.exp (-η₁ ^ (2 / k : ℝ) * L / (4 * Real.pi ^ 2))
  have hVup : VarQ k X Q ≤ δ * η ^ 2 * X * N ^ 2 / 16 + B₀ ^ 2 * N ^ 2 * (4 * E) := by
    rw [hVeq]
    refine hP.trans (hsplit.trans ?_)
    have h1 : η₁ ^ 2 * N ^ 2 * ∑ m ∈ Ip X, t m ^ 2 ≤ η₁ ^ 2 * N ^ 2 * (C₀ * X * Real.log X) :=
      mul_le_mul_of_nonneg_left hSig (by positivity)
    have h2 : η₁ ^ 2 * N ^ 2 * (C₀ * X * Real.log X) = δ * η ^ 2 * X * N ^ 2 / 16 := by
      rw [hη₁sq]; field_simp
    linarith
  have hB₀sq : B₀ ^ 2 = δ * η ^ 2 / 32 * X * Real.exp (2 * (cδ * Lpow k X)) := by
    simp only [B₀]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hXr.le, ← Real.exp_nat_mul, hεη]
    push_cast; ring
  -- the exponents
  have hrpow : η₁ ^ (2 / k : ℝ) = (δ * η ^ 2 / (16 * C₀ * Real.log X)) ^ (1 / (k : ℝ)) := by
    rw [← hη₁sq, ← Real.rpow_natCast, ← Real.rpow_mul hη₁.le]
    congr 1; push_cast; ring
  have hexpo : 2 * (cδ * Lpow k X) ≤ η₁ ^ (2 / k : ℝ) * L / (4 * Real.pi ^ 2) := by
    have hAB : A ≤ δ * η ^ 2 / (16 * C₀ * Real.log X) * L := by
      simp only [A]; rw [hεη]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ δ * η ^ 2 * C₀ := by positivity
      nlinarith
    have h := rpow_expo_le k hk1 A _ L hA.le (by positivity) hLr hAB
    rw [hrpow]
    have hpi : 0 < Real.pi ^ 2 := by positivity
    simp only [cδ, Lpow]
    rw [le_div_iff₀ (by positivity)]
    calc 2 * (A ^ (1 / (k : ℝ)) / (8 * Real.pi ^ 2) * (L : ℝ) ^ (1 - 1 / (k : ℝ))) * (4 * Real.pi ^ 2) =
        A ^ (1 / (k : ℝ)) * (L : ℝ) ^ (1 - 1 / (k : ℝ)) := by field_simp; ring
      _ ≤ (δ * η ^ 2 / (16 * C₀ * Real.log X)) ^ (1 / (k : ℝ)) * L := h
  have hE : Real.exp (2 * (cδ * Lpow k X)) * E ≤ 1 := by
    simp only [E]
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have : -η₁ ^ (2 / k : ℝ) * L / (4 * Real.pi ^ 2) = -(η₁ ^ (2 / k : ℝ) * L / (4 * Real.pi ^ 2)) := by ring
    rw [this]; linarith
  have hPpos : 0 < δ * η ^ 2 * X * N ^ 2 := by positivity
  have hfin : B₀ ^ 2 * N ^ 2 * (4 * E) ≤ δ * η ^ 2 * X * N ^ 2 / 8 := by
    rw [hB₀sq]
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have e : δ * η ^ 2 / 32 * X * Real.exp (2 * (cδ * Lpow k X)) * N ^ 2 * (4 * E) =
        δ * η ^ 2 * X * N ^ 2 / 8 * (Real.exp (2 * (cδ * Lpow k X)) * E) := by ring
    rw [e]
    calc δ * η ^ 2 * X * N ^ 2 / 8 * (Real.exp (2 * (cδ * Lpow k X)) * E) ≤ δ * η ^ 2 * X * N ^ 2 / 8 * 1 :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = δ * η ^ 2 * X * N ^ 2 / 8 := by ring
  linarith

end E7.Scale

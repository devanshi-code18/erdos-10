import E8.EnergyBands
import E8.ParityModel
import E8.MajorConcrete

/-! # High minor-arc contribution, with the deterministic parity model bound -/
namespace E8
open Finset Set MeasureTheory Filter

lemma parityModel_eq_modelSum (w : Archimedes.Cutoff) {Y : ℝ} (hY : 0<Y) (α : ℝ) :
    ParityModel.S₀ w Y α = Romanoff.modelSum w.w Y α := by
  classical
  rw [ParityModel.S₀_eq_odd_sum,Romanoff.modelSum,Romanoff.polynomial,mul_sum]
  have hsub : (Finset.Ioc 0 ⌊3*Y⌋₊).filter Odd ⊆
      (range (2*ParityModel.count Y)).filter Odd := by
    intro m hm
    obtain ⟨hm₁,hm₂⟩ := mem_filter.mp hm
    have hmN : m ≤ ⌊3*Y⌋₊ := (Finset.mem_Ioc.mp hm₁).2
    have hmR : (m:ℝ) ≤ 2*(ParityModel.count Y:ℝ) :=
      (((by exact_mod_cast hmN : (m:ℝ)≤⌊3*Y⌋₊)).trans (Nat.floor_le (by positivity))).trans
        (ParityModel.count_lower Y)
    have hmN' : m ≤ 2*ParityModel.count Y := by exact_mod_cast hmR
    apply mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_,hm₂⟩
    obtain ⟨k,hk⟩ := hm₂
    omega
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro m hm
    rw [Romanoff.phase_eq_circleExp,circleExp_eq,Archimedes.mainInput]
    push_cast
    ring
  · intro m hm hn
    obtain ⟨hm₁,hm₂⟩ := mem_filter.mp hm
    have hmpos : 0 < m := by obtain ⟨k,hk⟩ := hm₂; omega
    have hmgt : ⌊3*Y⌋₊ < m := by
      contrapose! hn
      exact mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hmpos,hn⟩,hm₂⟩
    have ht := (Nat.floor_lt (by positivity : 0≤3*Y)).mp hmgt
    have hz : Archimedes.mainInput w Y (m:ℝ) = 0 :=
      Archimedes.mainInput_zero_off w hY (fun h => (not_lt_of_ge h.2 ht).elim)
    simp [hz]

theorem offParity_of_not_major {Y P α : ℝ} (hY : 0<Y) (hP : 2≤P) (hYP : 8*P≤Y)
    (hα : α∈Set.Icc 0 1) (hminor : ¬onMajorArc Y P α) : ParityModel.OffParity P Y α := by
  apply ParityModel.offParity_of_unitInterval hY (by linarith) hYP hα
  · by_contra! H
    exact hminor ⟨1,0,by norm_num; linarith,by decide,by simpa using H⟩
  · by_contra! H
    exact hminor ⟨2,1,by simpa using hP,by decide,by
      norm_num at ⊢
      convert H using 1 <;> ring⟩
  · by_contra! H
    exact hminor ⟨1,1,by norm_num; linarith,by decide,by simpa using H⟩

theorem measurableSet_onMajor (Y P : ℝ) : MeasurableSet {α | onMajorArc Y P α} := by
  have he : {α | onMajorArc Y P α} = ⋃ (q : ℕ+) (a : ℤ),
      ({α : ℝ | ((q:ℕ):ℝ)≤P ∧ Nat.Coprime a.natAbs (q:ℕ) ∧
        |α-(a:ℝ)/((q:ℕ):ℝ)| ≤ 2*P/(((q:ℕ):ℝ)*Y)}) := by
    ext α
    simp [onMajorArc]
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro a
  by_cases H : ((q:ℕ):ℝ)≤P ∧ Nat.Coprime a.natAbs (q:ℕ)
  · have hs : MeasurableSet {α:ℝ | |α-(a:ℝ)/((q:ℕ):ℝ)| ≤ 2*P/(((q:ℕ):ℝ)*Y)} :=
      (isClosed_le (((continuous_id : Continuous (id : ℝ→ℝ)).sub continuous_const).abs) continuous_const).measurableSet
    convert hs using 1
    ext α
    exact ⟨fun h => h.2.2,fun h => ⟨H.1,H.2,h⟩⟩
  · have hz : {α : ℝ | ((q:ℕ):ℝ)≤P ∧ Nat.Coprime a.natAbs (q:ℕ) ∧
        |α-(a:ℝ)/((q:ℕ):ℝ)| ≤ 2*P/(((q:ℕ):ℝ)*Y)} = ∅ := by
      ext α
      exact ⟨fun h => (H ⟨h.1,h.2.1⟩).elim,fun h => h.elim⟩
    rw [hz]
    exact MeasurableSet.empty

/-- The high minor arc term (71), at the exact asymptotic power and with only
I1 as a number-theoretic hypothesis. -/
theorem high_minor_energy (I₁ : I1) (w : Archimedes.Cutoff) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (h : ℕ), 0<h → (h:ℝ)≤(11/10:ℝ)*Real.log Y →
      ∀ (Q₀ Q₁ : ℝ→ℂ), (∀ α, ‖Q₀ α‖≤1) → (∀ α, ‖Q₁ α‖≤1) →
      let P := Y^(3/50:ℝ)
      let L := Romanoff.paperLength Y h
      (∫ α in {α : ℝ | α ∈ Set.Ico 0 1 ∧ 1-digitEta ≤ ‖lacunary α L‖ ∧ ¬onMajorArc Y P α},
        ‖(Romanoff.primeSum w.w Y α - Romanoff.modelSum w.w Y α) * (lacunary α L)^h * Q₀ α * Q₁ α‖^2) ≤
        C*Y^(1-7/1000:ℝ) := by
  have hSupp : Function.support w.w ⊆ Set.Icc (1/2:ℝ) 3 := by
    intro t ht
    by_contra H
    exact ht (w.zero_off t H)
  obtain ⟨A,hA,B,hB,hPrime⟩ := primeSum_minor_of_I1 I₁ w.w (w.smooth.of_le (by simp)) hSupp
  obtain ⟨D,hD,hModel⟩ := ParityModel.parity_model_bounds w
  let F := 81*A+B+D
  have hF : 0<F := by dsimp [F]; linarith
  have hLog := (isLittleO_log_rpow_rpow_atTop (s := (11/7000:ℝ)) 9 (by norm_num)).bound
    (show (0:ℝ)<1 by norm_num)
  refine ⟨(704/10:ℝ)*F^2,by positivity,?_⟩
  filter_upwards [Romanoff.paper_budget_eventually, Real.tendsto_log_atTop.eventually_ge_atTop 4000,
    hLog] with Y hBud hYlog hLog
  intro h hh hBudget Q₀ Q₁ h0 h1 P L
  have hY : 3≤Y := hBud.1
  have hY' : 0<Y := by linarith
  have hY₁ : 1≤Y := by linarith
  have hP : 0<P := by dsimp [P]; positivity
  have hP2 : 2≤P := by
    have h' := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    apply (Real.log_le_log_iff (by norm_num : (0:ℝ)<2) hP).mp
    dsimp [P]
    rw [Real.log_rpow hY']
    linarith
  have hY8 : 8*P≤Y := by
    have ht := Real.log_le_sub_one_of_pos (show (0:ℝ)<8 by norm_num)
    apply (Real.log_le_log_iff (by positivity : 0<8*P) hY').mp
    rw [Real.log_mul (by norm_num : (8:ℝ)≠0) hP.ne']
    dsimp [P]
    rw [Real.log_rpow hY']
    linarith
  obtain ⟨hL,hLow,hUpper,-⟩ := paper_digit_parameters Y h hY hh (hBud.2 h hBudget) hYlog
  let s : Set ℝ := {α : ℝ | α∈Set.Ico 0 1 ∧ 1-digitEta ≤ ‖lacunary α L‖ ∧ ¬onMajorArc Y P α}
  have hmeas : MeasurableSet s := by
    have hc : Continuous (fun α : ℝ => ‖lacunary α L‖) := by
      simp_rw [← romanoff_average_eq_lacunary]
      exact (Romanoff.powerAverage_continuous L).norm
    show MeasurableSet (Set.Ico (0:ℝ) 1 ∩ ({α | 1-digitEta ≤ ‖lacunary α L‖} ∩
      {α | onMajorArc Y P α}ᶜ))
    exact measurableSet_Ico.inter ((isClosed_le continuous_const hc).measurableSet.inter (measurableSet_onMajor Y P).compl)
  have hvolume : volume.real s ≤ 64*(h:ℝ)*Y^(-1+(9/175:ℝ)) := by
    have hle := (measure_mono (show s ⊆ {α : ℝ | α∈Set.Ico 0 1 ∧ 1-digitEta ≤ ‖lacunary α L‖}
      from fun _ ha => ⟨ha.1,ha.2.1⟩)).trans (highSet_volume_scale Y h L hL hY' hh hLow hUpper)
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    exact ENNReal.toReal_ofReal (by positivity)
  have hscale : Y / Real.sqrt P = Y^(97/100:ℝ) := by
    dsimp [P]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hY'.le,show (3/50:ℝ)*(1/2)=3/100 by norm_num]
    calc
      _ = Y^(1-3/100:ℝ) := by rw [Real.rpow_sub hY',Real.rpow_one]
      _ = _ := by norm_num
  have hPscale : Y/P ≤ Y^(97/100:ℝ) := by
    dsimp [P]
    calc
      _ = Y^(1-3/50:ℝ) := by rw [Real.rpow_sub hY',Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY₁ (by norm_num)
  have hSqrt : Real.sqrt Y ≤ Y^(97/100:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hY₁ (by norm_num)
  have hlog6 : Real.log (6*Y)^4 ≤ 81*(Real.log Y)^4 := by
    have ht := Real.log_le_sub_one_of_pos (show (0:ℝ)<6 by norm_num)
    have hw : Real.log (6*Y) ≤ 3*Real.log Y := by
      rw [Real.log_mul (by norm_num : (6:ℝ)≠0) hY'.ne']
      linarith
    calc
      _ ≤ (3*Real.log Y)^4 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hw 4
      _ = _ := by ring
  have hpowlog : 1 ≤ Real.log Y ^ (4:ℕ) := one_le_pow₀ (by linarith : 1≤Real.log Y)
  let M := F*Y^(97/100:ℝ)*Real.log Y^4
  have hM : 0≤M := by dsimp [M]; positivity
  have hpt (α : ℝ) (ha : α∈s) :
      ‖(Romanoff.primeSum w.w Y α - Romanoff.modelSum w.w Y α) * (lacunary α L)^h * Q₀ α * Q₁ α‖^2 ≤ M^2 := by
    have hn := hPrime Y P α (by linarith) (by linarith) (by linarith) (by
      dsimp [P]; exact Real.rpow_le_rpow_of_exponent_le hY₁ (by norm_num)) ha.2.2
    have hm := hModel.1 Y P α hY₁ hP (offParity_of_not_major hY' hP2 hY8 ⟨ha.1.1,ha.1.2.le⟩ ha.2.2)
    rw [parityModel_eq_modelSum w hY'] at hm
    have hSum : ‖Romanoff.primeSum w.w Y α - Romanoff.modelSum w.w Y α‖ ≤ M := by
      refine (norm_sub_le _ _).trans (add_le_add hn hm |>.trans ?_)
      dsimp [M,F]
      rw [hscale]
      have ha₁ := mul_le_mul_of_nonneg_left hlog6 (show 0≤A*Y^(97/100:ℝ) by positivity)
      have ha₂ : B*Real.sqrt Y ≤ B*Y^(97/100:ℝ)*Real.log Y^4 :=
        (mul_le_mul_of_nonneg_left hSqrt hB).trans (le_mul_of_one_le_right (by positivity) hpowlog)
      have ha₃ : D*(Y/P) ≤ D*Y^(97/100:ℝ)*Real.log Y^4 :=
        (mul_le_mul_of_nonneg_left hPscale hD.le).trans (le_mul_of_one_le_right (by positivity) hpowlog)
      linarith only [ha₁,ha₂,ha₃]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simp only [norm_mul,norm_pow]
    have hU := pow_le_one₀ (norm_nonneg _) (normalized_norm_le_one α L) (n := h)
    exact (mul_le_mul (mul_le_mul (mul_le_mul hSum hU (by positivity) hM) (h0 α)
      (by positivity) (by positivity)) (h1 α) (by positivity) (by positivity)).trans_eq (by ring)
  change (∫ α in s, _) ≤ _
  have hf : volume s ≠ ⊤ := by
    exact ne_top_of_le_ne_top (by simp : volume (Set.Ico (0:ℝ) 1) ≠ ⊤)
      (measure_mono (show s ⊆ Set.Ico 0 1 from fun _ ha => ha.1))
  letI : IsFiniteMeasure (volume.restrict s) := ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hf⟩
  have hIntegral : (∫ α in s,
    ‖(Romanoff.primeSum w.w Y α - Romanoff.modelSum w.w Y α) * (lacunary α L)^h * Q₀ α * Q₁ α‖^2) ≤ M^2 * volume.real s := by
    calc
      _ ≤ ∫ _α in s, M^2 := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) (integrable_const _)
        filter_upwards [ae_restrict_mem (μ := volume) hmeas] with α ha
        exact hpt α ha
      _ = _ := by simp [Measure.real,Measure.restrict_apply_univ,mul_comm]
  refine hIntegral.trans ((mul_le_mul_of_nonneg_left hvolume (sq_nonneg _)).trans ?_)
  have hlog : Real.log Y ^ (9:ℕ) ≤ Y^(11/7000:ℝ) := by
    have hp : 0≤Real.log Y ^ (9:ℕ) := pow_nonneg (by linarith) _
    simpa [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg hp,
      abs_of_nonneg (show 0≤Real.log Y by linarith),
      abs_of_nonneg (show 0≤Y^(11/7000:ℝ) by positivity)] using hLog
  have hm : M^2 * (64*(h:ℝ)*Y^(-1+9/175:ℝ)) ≤
      ((704/10:ℝ)*F^2)*Y^(1-3/350:ℝ)*Real.log Y^9 := by
    have hb : (64*(h:ℝ))*Y^(-1+9/175:ℝ) ≤ (64*((11/10:ℝ)*Real.log Y))*Y^(-1+9/175:ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBudget (by norm_num)) (by positivity)
    refine (mul_le_mul_of_nonneg_left hb (sq_nonneg M)).trans_eq ?_
    dsimp [M]
    have he : (Y^(97/100:ℝ))^2*Y^(-1+9/175:ℝ)=Y^(1-3/350:ℝ) := by
      rw [← Real.rpow_mul_natCast hY'.le,← Real.rpow_add hY']
      congr 1
      norm_num
    calc
      _ = ((704/10:ℝ)*F^2)*((Y^(97/100:ℝ))^2*Y^(-1+9/175:ℝ))*Real.log Y^9 := by ring
      _ = _ := by rw [he]
  refine hm.trans ((mul_le_mul_of_nonneg_left hlog (by positivity : 0≤((704/10:ℝ)*F^2)*Y^(1-3/350:ℝ))).trans_eq ?_)
  rw [mul_assoc,← Real.rpow_add hY']
  congr 1
  norm_num

end E8

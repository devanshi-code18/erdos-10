import E8.PatchAssembly

/-! # The first two regions at the exact shell parameters -/
namespace E8
open Finset Set MeasureTheory Filter Assembly FinalShell

lemma offDigit_periodic (L : ℕ) : Function.Periodic (fun x : ℝ => x ∈ (highDigit L)ᶜ) 1 := by
  intro x
  have H : (x+1∈highDigit L) = (x∈highDigit L) := highDigit_periodic L x
  change (¬ x+1∈highDigit L) = (¬ x∈highDigit L)
  rw [H]

theorem offHigh_period_of_I2 (h₂ : I2) (w : Archimedes.Cutoff) :
    ∃ C : ℝ, 0≤C ∧ ∀ (Y : ℝ) (k : ℕ), ShellScales.Bounds k Y → ∀ a : ℝ,
      let L := Romanoff.paperLength Y (longBudget k)
      let b := blockBits k
      let d := ShellScales.highExponent Y b
      let f := realFull w.w Y L (longBudget k) (2^b) (2^d) (2^b)
      (∫ x in Set.Ioc a (a+1), ‖(highDigit L)ᶜ.indicator f x‖^2) ≤
        C*Y*(1-(1:ℝ)/350)^(2*longBudget k-2) := by
  obtain ⟨C,hC⟩ := offHigh_energy_of_I2 h₂
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro Y k hs a L b d f
  have hη : 0≤1-(1:ℝ)/350 := by norm_num
  rw [period_indicator_energy (realFull_periodic _ _ _ _ _ _ _) (offDigit_periodic L) (measurableSet_highDigit L).compl]
  have hb := hC w.w Y (longBudget k) (fun t => ⟨w.nonneg t,w.le_one t⟩)
    hs.shell_large hs.long_pos hs.long_square (LowBlock.Q₀ (2^b)) (ParityArc.W (2^d) (2^b))
    (LowBlock.norm_Q₀_le_one _) (ParityArc.norm_W_le_one _ _)
  refine (show _ ≤ C*Y*(1-(1:ℝ)/350)^(2*longBudget k-2) from ?_).trans ?_
  · simpa only [realFull,paperWeight,← mul_assoc,highDigit,L,digitEta,Set.compl_setOf,Set.setOf_and,Set.setOf_mem_eq] using hb
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hs.shell_large]))
      (pow_nonneg hη _)

theorem highMinor_period_of_I1 (h₁ : I1) (w : Archimedes.Cutoff) :
    ∃ C Y₀ : ℝ, 0<C ∧ ∀ (Y : ℝ) (k : ℕ), Y₀≤Y → ShellScales.Bounds k Y → ∀ a : ℝ,
      let L := Romanoff.paperLength Y (longBudget k)
      let b := blockBits k
      let d := ShellScales.highExponent Y b
      let f := realFull w.w Y L (longBudget k) (2^b) (2^d) (2^b)
      (∫ x in Set.Ioc a (a+1), ‖(highMinor Y (paperP Y) L).indicator f x‖^2) ≤
        C*Y*Y^(-(7/1000:ℝ)) := by
  obtain ⟨C,hC,h⟩ := high_minor_energy h₁ w
  obtain ⟨Y₀,h⟩ := eventually_atTop.mp h
  refine ⟨C,Y₀,hC,?_⟩
  intro Y k hY hs a L b d f
  have hY' : 0<Y := by linarith [hs.shell_large]
  have hh : 0<longBudget k := by have hn := hs.long_pos; omega
  have hb := h Y hY (longBudget k) hh hs.long_log
    (LowBlock.Q₀ (2^b)) (ParityArc.W (2^d) (2^b)) (LowBlock.norm_Q₀_le_one _) (ParityArc.norm_W_le_one _ _)
  rw [period_indicator_energy (realFull_periodic _ _ _ _ _ _ _) (highMinor_periodic _ _ _)
    (measurableSet_highMinor _ _ _)]
  rw [show C*Y*Y^(-(7/1000:ℝ)) = C*Y^(1-7/1000:ℝ) by
    rw [sub_eq_add_neg,Real.rpow_add hY',Real.rpow_one,mul_assoc]]
  rw [← setIntegral_indicator (measurableSet_highMinor _ _ _),← integral_Ico_eq_integral_Ioc,
    setIntegral_indicator (measurableSet_highMinor _ _ _)]
  simpa only [realFull,paperWeight,← mul_assoc,paperP,highMinor,highDigit,Set.compl_setOf,
    Set.setOf_and,Set.setOf_mem_eq] using hb

end E8

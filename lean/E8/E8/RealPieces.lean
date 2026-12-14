import E8.ArcPatch
import E8.ParityModel

/-! # Transport the off-high and high-minor pieces to the chosen period -/
namespace E8
open Set Filter MeasureTheory Finset

set_option maxHeartbeats 1200000

lemma natAbs_coprime_iff_int {a : ℤ} {q : ℕ} : a.natAbs.Coprime q ↔ IsCoprime a (q:ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast]

lemma onMajorArc_periodic (Y P : ℝ) : Function.Periodic (onMajorArc Y P) 1 := by
  intro x
  apply propext
  constructor
  · rintro ⟨q,a,hq,ha,hβ⟩
    have hq0 : (q.val:ℝ)≠0 := by exact_mod_cast q.pos.ne'
    obtain ⟨u,v,h⟩ := natAbs_coprime_iff_int.mp ha
    refine ⟨q,a-(q.val:ℤ),hq,natAbs_coprime_iff_int.mpr ⟨u,v+u,by linear_combination h⟩,?_⟩
    have he : x-((a-(q.val:ℤ):ℤ):ℝ)/q.val = x+1-(a:ℝ)/q.val := by
      push_cast
      field_simp
      ring
    rwa [he]
  · rintro ⟨q,a,hq,ha,hβ⟩
    have hq0 : (q.val:ℝ)≠0 := by exact_mod_cast q.pos.ne'
    obtain ⟨u,v,h⟩ := natAbs_coprime_iff_int.mp ha
    refine ⟨q,a+(q.val:ℤ),hq,natAbs_coprime_iff_int.mpr ⟨u,v-u,by linear_combination h⟩,?_⟩
    have he : x+1-((a+(q.val:ℤ):ℤ):ℝ)/q.val = x-(a:ℝ)/q.val := by
      push_cast
      field_simp
      ring
    rwa [he]

def highDigit (L : ℕ) : Set ℝ := {x | 1-digitEta ≤ ‖lacunary x L‖}

theorem continuous_lacunary (L : ℕ) : Continuous (fun x : ℝ => lacunary x L) := by
  simp_rw [← romanoff_average_eq_lacunary]
  exact Romanoff.powerAverage_continuous L

theorem measurableSet_highDigit (L : ℕ) : MeasurableSet (highDigit L) :=
  (isClosed_le continuous_const (continuous_lacunary L).norm).measurableSet

lemma lacunary_periodic (L : ℕ) : Function.Periodic (fun x : ℝ => lacunary x L) 1 := by
  intro x
  simp only [← Assembly.longAtoms_apply_real]
  rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]

lemma highDigit_periodic (L : ℕ) : Function.Periodic (fun x : ℝ => x ∈ highDigit L) 1 := by
  intro x
  simp only [highDigit,Set.mem_setOf_eq,lacunary_periodic L x]

noncomputable def paperWeight (L h H₀ R H₁ : ℕ) (x : ℝ) : ℂ :=
  (lacunary x L)^h * LowBlock.Q₀ H₀ x * ParityArc.W R H₁ x

lemma paperWeight_norm_le (L h H₀ R H₁ : ℕ) (x : ℝ) : ‖paperWeight L h H₀ R H₁ x‖ ≤ 1 := by
  have hu := pow_le_one₀ (norm_nonneg _) (normalized_norm_le_one x L) (n := h)
  have h0 := LowBlock.norm_Q₀_le_one H₀ x
  have h1 := ParityArc.norm_W_le_one R H₁ x
  simp only [paperWeight,norm_mul,norm_pow]
  exact (mul_le_mul (mul_le_mul hu h0 (by positivity) zero_le_one) h1 (by positivity)
    (by positivity)).trans_eq (by norm_num)

lemma continuous_paperWeight (L h H₀ R H₁ : ℕ) : Continuous (paperWeight L h H₀ R H₁) :=
  (((continuous_lacunary L).pow h).mul (ConductorEnergy.continuous_Q₀ H₀)).mul
    (ParityArc.W_continuous R H₁)

noncomputable def realFull (w : ℝ→ℝ) (Y : ℝ) (L h H₀ R H₁ : ℕ) (x : ℝ) : ℂ :=
  (Romanoff.primeSum w Y x-Romanoff.modelSum w Y x) * paperWeight L h H₀ R H₁ x

lemma realFull_periodic (w : ℝ→ℝ) (Y : ℝ) (L h b₀ b₁ d : ℕ) :
    Function.Periodic (realFull w Y L h (2^b₀) (2^d) (2^b₁)) 1 := by
  intro x
  simp only [realFull,paperWeight,← mul_assoc,← Assembly.paperPolynomial_apply_real]
  rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]

lemma realFull_cont (w : ℝ→ℝ) (Y : ℝ) (L h H₀ R H₁ : ℕ) :
    Continuous (realFull w Y L h H₀ R H₁) :=
  ((Romanoff.polynomial_continuous _ _).sub (Romanoff.polynomial_continuous _ _)).mul
    (continuous_paperWeight L h H₀ R H₁)

def highMinor (Y P : ℝ) (L : ℕ) : Set ℝ := highDigit L ∩ {x : ℝ | onMajorArc Y P x}ᶜ

lemma measurableSet_highMinor (Y P : ℝ) (L : ℕ) : MeasurableSet (highMinor Y P L) :=
  (measurableSet_highDigit L).inter (measurableSet_onMajor Y P).compl

lemma highMinor_periodic (Y P : ℝ) (L : ℕ) : Function.Periodic (fun x : ℝ => x ∈ highMinor Y P L) 1 := by
  intro x
  change (x+1∈highDigit L ∧ ¬onMajorArc Y P (x+1)) = (x∈highDigit L ∧ ¬onMajorArc Y P x)
  have ha : (x+1∈highDigit L) = (x∈highDigit L) := highDigit_periodic L x
  have hb : onMajorArc Y P (x+1) = onMajorArc Y P x := onMajorArc_periodic Y P x
  rw [ha,hb]

lemma indicator_norm_pow_periodic {f : ℝ→ℂ} {s : Set ℝ}
    (hf : Function.Periodic f 1) (hs : Function.Periodic (fun x : ℝ => x∈s) 1) :
    Function.Periodic (fun x => ‖s.indicator f x‖^2) 1 := by
  intro x
  change ‖s.indicator f (x+1)‖^2 = ‖s.indicator f x‖^2
  have ha : (x+1∈s) = (x∈s) := hs x
  have hb : f (x+1) = f x := hf x
  by_cases hx : x∈s
  · have hx' : x+1∈s := ha.symm ▸ hx
    rw [indicator_of_mem hx',indicator_of_mem hx,hb]
  · have hx' : x+1∉s := fun H => hx (ha ▸ H)
    rw [indicator_of_notMem hx',indicator_of_notMem hx]

lemma period_indicator_energy {f : ℝ→ℂ} {s : Set ℝ} (hf : Function.Periodic f 1)
    (hs : Function.Periodic (fun x : ℝ => x∈s) 1) (hsm : MeasurableSet s) (a : ℝ) :
    (∫ x in Set.Ioc a (a+1), ‖s.indicator f x‖^2) = ∫ x in Set.Ioc 0 1 ∩ s, ‖f x‖^2 := by
  rw [← intervalIntegral.integral_of_le (by linarith),
    (indicator_norm_pow_periodic hf hs).intervalIntegral_add_eq a 0,zero_add,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have he (x : ℝ) : ‖s.indicator f x‖^2 = s.indicator (fun x => ‖f x‖^2) x := by
    by_cases hx : x∈s <;> simp [Set.indicator_apply,hx]
  simp_rw [he]
  rw [setIntegral_indicator hsm]

lemma masked_int_pow {Y P : ℝ} (L : ℕ) (j : ArcIndex) (F : ℝ→ℂ) (hF : Continuous F) (e : ℕ) (he : e≠0) :
    IntegrableOn (fun x => ‖(highDigit L).indicator (fun x => F (x-E5.pt j)) x‖^e)
      (rationalArc Y P j.1 j.2) := by
  have hx : ∀ x : ℝ, ‖(highDigit L).indicator (fun x => F (x-E5.pt j)) x‖^e =
      (highDigit L).indicator (fun x => ‖F (x-E5.pt j)‖^e) x := by
    intro x
    by_cases h : x∈highDigit L <;> simp [indicator_of_mem,indicator_of_notMem,h,zero_pow he]
  simp_rw [hx]
  exact (((hF.comp (continuous_id.sub continuous_const)).norm.pow e).continuousOn.integrableOn_compact
    isCompact_Icc).indicator (measurableSet_highDigit L)

noncomputable def patchHigh (Y P : ℝ) (L : ℕ) (S : Finset ArcIndex) (F : ArcIndex→ℝ→ℂ) : ℝ→ℂ :=
  (highDigit L).indicator (arcPatch Y P S F)

lemma patchHigh_eq (Y P : ℝ) (L : ℕ) (S : Finset ArcIndex) (F : ArcIndex→ℝ→ℂ) :
    patchHigh Y P L S F = arcPatch Y P S
      (fun j => ((fun β => E5.pt j+β) ⁻¹' highDigit L).indicator (F j)) := by
  classical
  funext x
  by_cases hx : x∈highDigit L
  · rw [patchHigh,indicator_of_mem hx,arcPatch,arcPatch]
    apply sum_congr rfl
    intro j _
    by_cases hj : x∈rationalArc Y P j.1 j.2
    · have ht : E5.pt j+(x-E5.pt j)=x := by ring
      have hx' : x-E5.pt j ∈ (fun β => E5.pt j+β) ⁻¹' highDigit L := by simpa only [Set.mem_preimage,ht] using hx
      rw [arcLocal,arcLocal,indicator_of_mem hj,indicator_of_mem hj,indicator_of_mem hx']
    · simp [arcLocal,indicator_of_notMem hj]
  · rw [patchHigh,indicator_of_notMem hx,arcPatch]
    symm
    apply sum_eq_zero
    intro j hj
    by_cases h : x∈rationalArc Y P j.1 j.2
    · rw [arcLocal,indicator_of_mem h,indicator_of_notMem]
      have ht : E5.pt j+(x-E5.pt j)=x := by ring
      simpa only [Set.mem_preimage,ht] using hx
    · simp [arcLocal,indicator_of_notMem h]

theorem patchHigh_power_le {Y P a : ℝ} (L : ℕ) (S : Finset ArcIndex) (F : ArcIndex→ℝ→ℂ)
    (hF : ∀ j∈S, Continuous (F j)) (hY : 0<Y) (hP : 0<P) (hsize : 4*P^2<Y) (hS : S⊆paperArcs P)
    (e : ℕ) (he : e≠0) :
    (∫ x in Set.Ioc a (a+1), ‖patchHigh Y P L S F x‖^e) ≤
      ∑ j ∈ S, ∫ β in Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1),
        ‖((fun β => E5.pt j+β) ⁻¹' highDigit L).indicator (F j) β‖^e := by
  rw [patchHigh_eq]
  let G := fun j : ArcIndex => ((fun β : ℝ => E5.pt j+β) ⁻¹' highDigit L).indicator (F j)
  have hg (j : ArcIndex) (hj : j∈S) :
      IntegrableOn (fun x => ‖G j (x-E5.pt j)‖^e) (rationalArc Y P j.1 j.2) := by
    refine (masked_int_pow (Y:=Y) (P:=P) L j (F j) (hF j hj) e he).congr ?_
    filter_upwards [] with x
    have hh : E5.pt j+(x-E5.pt j)=x := by ring
    by_cases hx : x∈highDigit L
    · have hx' : x-E5.pt j ∈ (fun β : ℝ => E5.pt j+β) ⁻¹' highDigit L := by
        change E5.pt j+(x-E5.pt j)∈highDigit L
        rwa [hh]
      simp only [indicator_of_mem hx,G,indicator_of_mem hx']
    · have hx' : x-E5.pt j ∉ (fun β : ℝ => E5.pt j+β) ⁻¹' highDigit L := by
        change E5.pt j+(x-E5.pt j)∉highDigit L
        rwa [hh]
      simp only [indicator_of_notMem hx,G,indicator_of_notMem hx']
  exact arcPatch_integral_pow_le (a:=a) G hY hP hsize hS e he hg

lemma patchHigh_memLp (Y P a : ℝ) (L : ℕ) (S : Finset ArcIndex) (F : ArcIndex→ℝ→ℂ)
    (hF : ∀ j∈S, Continuous (F j)) : Assembly.PeriodL2 a (patchHigh Y P L S F) := by
  classical
  let g (x : ℝ) := ∑ j ∈ S, ‖F j (x-E5.pt j)‖
  have hg : Continuous g := continuous_finsetSum _ (fun j hj => ((hF j hj).comp (continuous_id.sub continuous_const)).norm)
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=a) (b:=a+1)).exists_bound_of_continuousOn hg.continuousOn
  refine periodL2_of_bound ?_ K ?_
  · unfold patchHigh arcPatch
    apply (Measurable.indicator _ (measurableSet_highDigit L))
    apply Finset.measurable_sum
    intro j hj
    exact ((hF j hj).comp (continuous_id.sub continuous_const)).measurable.indicator measurableSet_Icc
  · intro x hx
    have hy := hK x (Set.Ioc_subset_Icc_self hx)
    have hz : ‖arcPatch Y P S F x‖ ≤ g x := (norm_sum_le _ _).trans (sum_le_sum fun j _ => by
      by_cases h : x∈rationalArc Y P j.1 j.2 <;> simp [arcLocal,Set.indicator_apply,h])
    by_cases h : x∈highDigit L
    · rw [patchHigh,indicator_of_mem h]
      exact hz.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hy))
    · rw [patchHigh,indicator_of_notMem h,norm_zero]
      exact (norm_nonneg _).trans hy

end E8

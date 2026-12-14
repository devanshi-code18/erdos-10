import E6.SignedSeed
import E6.Actual
import E6.Dinfty

/-! # The singular-series average for two powers of two

The pair sum excludes the diagonal before applying Romanoff domination. -/

namespace Erdos10.Explicit.Signed

open Finset Filter Erdos10.Variance
open scoped Topology Classical

noncomputable section

private lemma ww_nonneg_of_odd {d : ℕ} (hd : Odd d) : 0 ≤ ww d := by
  apply Finset.prod_nonneg
  intro p hp
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hpne : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  exact inv_nonneg.mpr (by linarith)

private lemma gap_cast_zero {d i j : ℕ} (hd : Odd d) :
    ((gap i j : ℕ) : ZMod d) = 0 ↔ (2 : ZMod d)^j = 2^i := by
  have hcast : ((gap i j : ℕ) : ZMod d) = 0 ↔
      (jump j : ZMod d) = (jump i : ZMod d) := by
    rcases le_total (jump i) (jump j) with h | h
    · rw [gap, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, sub_eq_zero]
    · rw [gap, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, sub_eq_zero, eq_comm]
  rw [hcast]
  simp only [jump, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  exact (isUnit_two hd).mul_left_inj

private lemma gap_modEq {d i j : ℕ} (hd : Odd d) :
    d ∣ gap i j ↔ j ≡ i [MOD ordTwo d] := by
  rw [← ZMod.natCast_eq_zero_iff, gap_cast_zero hd, two_pow_eq_iff hd]

private lemma class_floor_le (L T i : ℕ) (hT : 0 < T) :
    L / T ≤ ((range L).filter (fun j => j ≡ i [MOD T])).card := by
  let f := fun m : ℕ => T * m + i % T
  have hrem := Nat.mod_lt i hT
  have hinj : Set.InjOn f (range (L / T) : Set ℕ) := by
    intro a _ b _ hab
    exact (Nat.mul_left_cancel hT (Nat.add_right_cancel hab))
  have hsub : (range (L / T)).image f ⊆ (range L).filter (fun j => j ≡ i [MOD T]) := by
    intro j hj
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hj
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · have hm' : m + 1 ≤ L / T := mem_range.mp hm
      have h₁ : T * (m + 1) ≤ T * (L / T) := Nat.mul_le_mul_left _ hm'
      have h₂ := Nat.mod_add_div L T
      dsimp [f]
      rw [mul_add, mul_one] at h₁
      omega
    · simp [Nat.ModEq, f, Nat.add_mod]
  simpa only [card_image_of_injOn hinj, card_range] using card_le_card hsub

private def agreement (L T : ℕ) : ℝ :=
  (∑ i ∈ range L, ((((range L).erase i).filter (fun j => j ≡ i [MOD T])).card : ℝ)) /
    (L : ℝ)^2

private lemma agreement_nonneg (L T : ℕ) : 0 ≤ agreement L T := by
  unfold agreement
  positivity

private lemma agreement_bounds (L T : ℕ) (hL : 0 < L) (hT : 0 < T) :
    1 / (T : ℝ) - 2 / (L : ℝ) ≤ agreement L T ∧ agreement L T ≤ 1 / (T : ℝ) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hflo : (L : ℝ) / T - 1 ≤ ((L / T : ℕ) : ℝ) := by
    have ha : (L : ℝ) = ((L % T : ℕ) : ℝ) + (T : ℝ) * ((L / T : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div L T).symm
    have hb : ((L % T : ℕ) : ℝ) < T := by exact_mod_cast Nat.mod_lt L hT
    rw [sub_le_iff_le_add, div_le_iff₀ hTr]
    linarith
  have hrow (i : ℕ) (hi : i ∈ range L) :
      (L : ℝ) / T - 2 ≤ ((((range L).erase i).filter (fun j => j ≡ i [MOD T])).card : ℝ) ∧
        ((((range L).erase i).filter (fun j => j ≡ i [MOD T])).card : ℝ) ≤ (L : ℝ) / T := by
    let F := (range L).filter (fun j => j ≡ i [MOD T])
    have hmem : i ∈ F := mem_filter.mpr ⟨hi, Nat.ModEq.refl i⟩
    have herase : ((range L).erase i).filter (fun j => j ≡ i [MOD T]) = F.erase i := by
      ext j
      simp [F, and_assoc]
    have hcard : (F.erase i).card + 1 = F.card := by
      have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
      rw [card_erase_of_mem hmem]
      omega
    have hc : ((F.erase i).card : ℝ) + 1 = F.card := by exact_mod_cast hcard
    have hlo : ((L / T : ℕ) : ℝ) ≤ F.card := by exact_mod_cast class_floor_le L T i hT
    have hhi : (F.card : ℝ) ≤ ((L / T : ℕ) : ℝ) + 1 := by
      exact_mod_cast count_class_le L T i hT
    have hdiv : ((L / T : ℕ) : ℝ) ≤ (L : ℝ) / T := Nat.cast_div_le
    rw [herase]
    constructor <;> linarith
  have hlo := Finset.sum_le_sum (s := range L) (fun i hi => (hrow i hi).1)
  have hhi := Finset.sum_le_sum (s := range L) (fun i hi => (hrow i hi).2)
  simp only [sum_const, card_range, nsmul_eq_mul] at hlo hhi
  unfold agreement
  constructor
  · rw [le_div_iff₀ (sq_pos_of_pos hLr)]
    convert hlo using 1
    field_simp
  · rw [div_le_iff₀ (sq_pos_of_pos hLr)]
    convert hhi using 1
    ring

private lemma agreement_le (L T : ℕ) (hT : 0 < T) : agreement L T ≤ 1 / (T : ℝ) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [agreement]
  · exact (agreement_bounds L T hL hT).2

private lemma tendsto_agreement (T : ℕ) (hT : 0 < T) :
    Tendsto (fun L : ℕ => agreement L T) atTop (𝓝 (1 / (T : ℝ))) := by
  have hz : Tendsto (fun L : ℕ => 2 / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo := (tendsto_const_nhds (x := 1 / (T : ℝ))).sub hz
  rw [sub_zero] at hlo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    ((eventually_gt_atTop (0 : ℕ)).mono (fun L hL => (agreement_bounds L T hL hT).1))
    (Eventually.of_forall (fun L => agreement_le L T hT))

private lemma divisor_expansion (h M : ℕ) (hh : 0 < h) (hM : h < M) :
    singularSeries h = 2 * twinConstant *
      ∑ d ∈ range M, if Odd d ∧ Squarefree d ∧ d ∣ h then ww d else 0 := by
  let S := h.primeFactors.filter (2 < ·)
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hgt (p : ℕ) (hp : p ∈ S) : 2 < p := (mem_filter.mp hp).2
  have : Fact (∀ p ∈ S, p.Prime) := ⟨hprime⟩
  have hprod : PP S ∣ h :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd h)
  have hdiv : (PP S).divisors = (range M).filter (fun d => Odd d ∧ Squarefree d ∧ d ∣ h) := by
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_range]
    constructor
    · rintro ⟨hd, _⟩
      have hd' := hd.trans hprod
      refine ⟨(Nat.le_of_dvd hh hd').trans_lt hM, ?_, (squarefree_PP S).squarefree_of_dvd hd, hd'⟩
      exact (odd_PP S (fun p hp => (hgt p hp).ne')).of_dvd_nat hd
    · rintro ⟨_, ho, hs, hd⟩
      refine ⟨?_, NeZero.ne _⟩
      rw [← Nat.prod_primeFactors_of_squarefree hs]
      apply Finset.prod_dvd_prod_of_subset
      intro p hp
      refine mem_filter.mpr ⟨Nat.primeFactors_mono hd hh.ne' hp, ?_⟩
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      have hpne : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
      omega
  unfold singularSeries
  change 2 * twinConstant * (∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)) = _
  congr 1
  rw [← Finset.sum_filter, ← hdiv]
  have hf : ∀ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) = ((p : ℝ) - 2)⁻¹ + 1 := by
    intro p hp
    have hp' : (2 : ℝ) < p := by exact_mod_cast hgt p hp
    field_simp
    ring
  rw [prod_congr rfl hf, Finset.prod_add, divisors_eq S, Finset.sum_image (prod_injOn S)]
  refine sum_congr rfl (fun s hs => ?_)
  simp [ww, Nat.primeFactors_prod (fun p hp => hprime p (mem_powerset.mp hs hp))]

private def agreementWeight (L d : ℕ) : ℝ :=
  if Odd d ∧ Squarefree d then ww d * agreement L (ordTwo d) else 0

private def limitWeight (d : ℕ) : ℝ :=
  if Odd d ∧ Squarefree d then ww d / ordTwo d else 0

private lemma weight_eq_sum (L d : ℕ) :
    agreementWeight L d = (∑ i ∈ range L, ∑ j ∈ (range L).erase i,
      if Odd d ∧ Squarefree d ∧ d ∣ gap i j then ww d else 0) / (L : ℝ)^2 := by
  by_cases hd : Odd d ∧ Squarefree d
  · rw [agreementWeight, ite_eq_left hd]
    simp only [hd.1, hd.2, true_and, gap_modEq hd.1, agreement]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  · have hd' (i j : ℕ) : ¬ (Odd d ∧ Squarefree d ∧ d ∣ gap i j) :=
      fun h => hd ⟨h.1, h.2.1⟩
    simp [agreementWeight, hd, hd']

private lemma average_eq_tsum (L : ℕ) :
    singularAverage L = (2 * twinConstant) * ∑' d, agreementWeight L d := by
  let M := 2^L
  have hvan : ∀ d ∉ range M, agreementWeight L d = 0 := by
    intro d hd
    rw [weight_eq_sum]
    have hzero : ∀ i ∈ range L, ∀ j ∈ (range L).erase i,
        ¬ (Odd d ∧ Squarefree d ∧ d ∣ gap i j) := by
      intro i hi j hj hh
      have hpos := gap_pos (Ne.symm (ne_of_mem_erase hj))
      have hlt := gap_lt (mem_range.mp hi) (mem_range.mp (mem_of_mem_erase hj))
      exact hd (mem_range.mpr ((Nat.le_of_dvd hpos hh.2.2).trans_lt hlt))
    have hz : (∑ i ∈ range L, ∑ j ∈ (range L).erase i,
        if Odd d ∧ Squarefree d ∧ d ∣ gap i j then ww d else 0) = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun j hj => ite_eq_right (hzero i hi j hj)
    rw [hz, zero_div]
  rw [tsum_eq_sum hvan, singularAverage]
  have hexpand : ∀ i ∈ range L, ∀ j ∈ (range L).erase i,
      singularSeries (gap i j) = (2 * twinConstant) *
        ∑ d ∈ range M, if Odd d ∧ Squarefree d ∧ d ∣ gap i j then ww d else 0 := by
    intro i hi j hj
    exact divisor_expansion _ _ (gap_pos (Ne.symm (ne_of_mem_erase hj)))
      (gap_lt (mem_range.mp hi) (mem_range.mp (mem_of_mem_erase hj)))
  rw [sum_congr rfl (fun i hi => sum_congr rfl (hexpand i hi))]
  simp only [← Finset.mul_sum, weight_eq_sum, ← Finset.sum_div, mul_div_assoc]
  congr 2
  let r := fun i j d => if Odd d ∧ Squarefree d ∧ d ∣ gap i j then ww d else 0
  calc
    (∑ i ∈ range L, ∑ j ∈ (range L).erase i, ∑ d ∈ range M, r i j d) =
        ∑ i ∈ range L, ∑ d ∈ range M, ∑ j ∈ (range L).erase i, r i j d :=
      sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ d ∈ range M, ∑ i ∈ range L, ∑ j ∈ (range L).erase i, r i j d := Finset.sum_comm

/-- Exact limiting constant for the normalized off-diagonal singular-series average. -/
def singularAverageConstant : ℝ :=
  (2 * twinConstant) * ∑' d : ℕ, if Odd d ∧ Squarefree d then ww d / ordTwo d else 0

private lemma limitWeight_nonneg (d : ℕ) : 0 ≤ limitWeight d := by
  unfold limitWeight
  split_ifs with hd
  · exact div_nonneg (ww_nonneg_of_odd hd.1) (Nat.cast_nonneg _)
  · exact le_rfl

private lemma weight_nonneg (L d : ℕ) : 0 ≤ agreementWeight L d := by
  unfold agreementWeight
  split_ifs with hd
  · exact mul_nonneg (ww_nonneg_of_odd hd.1) (agreement_nonneg _ _)
  · exact le_rfl

private lemma weight_le (L d : ℕ) : agreementWeight L d ≤ limitWeight d := by
  by_cases hd : Odd d ∧ Squarefree d
  · rw [agreementWeight, limitWeight, ite_eq_left hd, ite_eq_left hd, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left (agreement_le _ _ (ordTwo_pos hd.1)) (ww_nonneg_of_odd hd.1)
  · simp [agreementWeight, limitWeight, hd]

private lemma twinConstant_nonneg : 0 ≤ twinConstant := by
  unfold twinConstant
  apply tprod_nonneg
  intro p
  split_ifs with hp
  · have hp' : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from hp.2)
    apply sub_nonneg.mpr
    apply (div_le_one (sq_pos_of_pos (show 0 < (p : ℝ) - 1 by linarith))).mpr
    nlinarith
  · exact zero_le_one

/-- The Romanoff-series constant is nonnegative. -/
theorem singularAverageConstant_nonneg : 0 ≤ singularAverageConstant :=
  mul_nonneg (mul_nonneg (by norm_num) twinConstant_nonneg) (tsum_nonneg limitWeight_nonneg)

/-- The off-diagonal average never exceeds its limiting constant, even at finite length. -/
theorem singularAverage_le_constant (L : ℕ) : singularAverage L ≤ singularAverageConstant := by
  rw [average_eq_tsum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) twinConstant_nonneg)
  exact (Summable.of_nonneg_of_le (weight_nonneg L) (weight_le L) romanoff_summable).tsum_le_tsum
    (weight_le L) romanoff_summable

/-- The exact limit along the natural power lengths. -/
theorem tendsto_singularAverage : Tendsto singularAverage atTop (𝓝 singularAverageConstant) := by
  have hlim (d : ℕ) : Tendsto (fun L : ℕ => agreementWeight L d) atTop (𝓝 (limitWeight d)) := by
    by_cases hd : Odd d ∧ Squarefree d
    · simpa [agreementWeight, limitWeight, hd, div_eq_mul_inv] using
        (tendsto_agreement _ (ordTwo_pos hd.1)).const_mul (ww d)
    · simp [agreementWeight, limitWeight, hd]
  have hdom (d L : ℕ) : ‖agreementWeight L d‖ ≤ limitWeight d := by
    by_cases hd : Odd d ∧ Squarefree d
    · rw [agreementWeight, limitWeight, ite_eq_left hd, ite_eq_left hd, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (ww_nonneg_of_odd hd.1) (agreement_nonneg _ _)), ← mul_one_div]
      exact mul_le_mul_of_nonneg_left (agreement_le _ _ (ordTwo_pos hd.1)) (ww_nonneg_of_odd hd.1)
    · simp [agreementWeight, limitWeight, hd]
  have h := tendsto_tsum_of_dominated_convergence romanoff_summable hlim
    (Eventually.of_forall (fun L d => hdom d L))
  change Tendsto (fun L : ℕ => singularAverage L) atTop
    (𝓝 ((2 * twinConstant) * ∑' d, limitWeight d))
  simpa only [← average_eq_tsum] using h.const_mul (2 * twinConstant)

/-- The signed-count length diverges at the real endpoint filter. -/
theorem tendsto_bitLength_atTop : Tendsto bitLength atTop atTop := by
  refine tendsto_atTop.mpr (fun N => ?_)
  filter_upwards [eventually_logb_ge (2 * N + 4)] with X ⟨hlog, _⟩
  have hlog' : (2 : ℝ) * N + 4 ≤ Real.logb 2 X := by exact_mod_cast hlog
  have hs : Real.sqrt (Real.logb 2 X) ≤ Real.logb 2 X / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hfloor := bitLength_gt X
  have : (N : ℝ) ≤ bitLength X := by linarith
  exact_mod_cast this

/-- The exact limit on the `bitLength` scale of `SignedSeed`. -/
theorem tendsto_singularAverage_bitLength :
    Tendsto (fun X : ℝ => singularAverage (bitLength X)) atTop (𝓝 singularAverageConstant) :=
  tendsto_singularAverage.comp tendsto_bitLength_atTop

/-- Discharges the named singular-average input with the Romanoff-series constant. -/
theorem singularAverageInput_exact : SingularAverageInput singularAverageConstant := by
  intro ε hε
  exact ((tendsto_order.mp tendsto_singularAverage_bitLength).2 _ (by linarith)).mono
    (fun _ hx => hx.le)

private def twinFactor (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1)^2

private def finiteTwin (Q : Finset ℕ) : ℝ := ∏ p ∈ Q, twinFactor p

private lemma prime_product_dvd_iff (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ S, p) ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  constructor
  · intro h p hp'
    exact (Finset.dvd_prod_of_mem id hp').trans h
  · intro h
    rcases eq_or_ne n 0 with rfl | hn
    · exact dvd_zero _
    exact (Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp' =>
      Nat.mem_primeFactors.mpr ⟨hp p hp', h p hp', hn⟩)).trans (Nat.prod_primeFactors_dvd n)

private lemma finite_divisor_expansion (Q : Finset ℕ) [hQ : Fact (∀ p ∈ Q, Nat.Prime p)] (n : ℕ) :
    (∏ q ∈ Q, ((if q ∣ n then ((q : ℝ) - 2)⁻¹ else 0) + 1)) =
      ∑ d ∈ (PP Q).divisors, if d ∣ n then ww d else 0 := by
  rw [Finset.prod_add, divisors_eq Q, Finset.sum_image (prod_injOn Q)]
  simp only [prod_const_one, mul_one]
  refine sum_congr rfl (fun S hS => ?_)
  have hp : ∀ p ∈ S, Nat.Prime p := fun p hp => hQ.out p (mem_powerset.mp hS hp)
  rw [Finset.prod_ite_zero, ww, Nat.primeFactors_prod hp]
  exact if_congr (prime_product_dvd_iff S hp n).symm rfl rfl

private lemma finite_corr (Q : Finset ℕ) [hQ : Fact (∀ p ∈ Q, Nat.Prime p)]
    (hodd : ∀ q ∈ Q, q ≠ 2) (i j : ℕ) :
    ((PP Q : ℝ))⁻¹ * ((VV Q)⁻¹)^2 *
        ((univ.filter fun r : ZMod (PP Q) => IsUnit r ∧
          IsUnit (r + ((2 : ZMod (PP Q))^i - 2^j))).card : ℝ) =
      finiteTwin Q * ∑ d ∈ (PP Q).divisors, if d ∣ gap i j then ww d else 0 := by
  rw [← finite_divisor_expansion, count_pair, VV, finiteTwin]
  simp only [PP]
  rw [Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine prod_congr rfl (fun q hq => ?_)
  have hp3 : 3 ≤ q := by have := (hQ.out q hq).two_le; have := hodd q hq; omega
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hp3
  have ho : Odd q := (hQ.out q hq).odd_of_ne_two (hodd q hq)
  have hmod : ((((2 : ZMod (∏ p ∈ Q, p))^i - 2^j).cast : ZMod q) = 0) ↔ q ∣ gap i j := by
    have hd : q ∣ ∏ p ∈ Q, p := Finset.dvd_prod_of_mem id hq
    rw [← ZMod.castHom_apply (h := hd)]
    simp only [map_sub, map_pow, map_ofNat, sub_eq_zero]
    rw [← ZMod.natCast_eq_zero_iff, gap_cast_zero ho, eq_comm]
  rw [if_congr hmod rfl rfl]
  unfold twinFactor
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have hq2 : (q : ℝ) - 2 ≠ 0 := by linarith
  have hf : 1 - (q : ℝ)⁻¹ = ((q : ℝ) - 1) / q := by field_simp
  rw [hf]
  split_ifs <;> field_simp [hq0, hq1, hq2] <;> ring

private lemma class_card_period (L t i : ℕ) (ht : 0 < t) (hdiv : t ∣ L) :
    ((range L).filter (fun j => j ≡ i [MOD t])).card = L / t := by
  apply le_antisymm _ (class_floor_le L t i ht)
  let S := (range L).filter (fun j => j ≡ i [MOD t])
  have hsub : S.image (· / t) ⊆ range (L / t) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul ht, Nat.div_mul_cancel hdiv]
    exact mem_range.mp (mem_filter.mp hj).1
  have hinj : Set.InjOn (· / t) (S : Set ℕ) := by
    intro a ha b hb hab
    have hrem := (mem_filter.mp (Finset.mem_coe.mp ha)).2.trans
      ((mem_filter.mp (Finset.mem_coe.mp hb)).2.symm)
    change a % t = b % t at hrem
    change a / t = b / t at hab
    calc a = t * (a / t) + a % t := (Nat.div_add_mod _ _).symm
      _ = t * (b / t) + b % t := by rw [hab, hrem]
      _ = b := Nat.div_add_mod _ _
  simpa only [card_image_of_injOn hinj, card_range] using card_le_card hsub

private lemma period_sum {d L : ℕ} (hd : Odd d) (hL : 0 < L) (hdiv : ordTwo d ∣ L) :
    (∑ i ∈ range L, ∑ j ∈ range L, if d ∣ gap i j then ww d else 0) / (L : ℝ)^2 =
      ww d / ordTwo d := by
  have hrow (i : ℕ) : (∑ j ∈ range L, if d ∣ gap i j then ww d else 0) =
      ((L / ordTwo d : ℕ) : ℝ) * ww d := by
    simp only [gap_modEq hd, ← sum_filter, sum_const, nsmul_eq_mul,
      class_card_period L (ordTwo d) i (ordTwo_pos hd) hdiv]
  simp only [hrow, sum_const, card_range, nsmul_eq_mul]
  have ht : (0 : ℝ) < ordTwo d := by exact_mod_cast ordTwo_pos hd
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  rw [Nat.cast_div hdiv (by exact_mod_cast ht.ne')]
  field_simp

private lemma finite_second_moment (Q : Finset ℕ) [hQ : Fact (∀ p ∈ Q, Nat.Prime p)]
    (hodd : ∀ q ∈ Q, q ≠ 2) :
    finiteTwin Q * (∑ d ∈ (PP Q).divisors, limitWeight d) =
      1 + ∑ d ∈ (PP Q).divisors.filter (1 < ·), deltaTerm 1 d := by
  let L := ordTwo (PP Q)
  have hL : 0 < L := ordTwo_pos (odd_PP Q hodd)
  have hp : (2 : ZMod (PP Q))^L = 1 := pow_orderOf_eq_one _
  have hvar := (thm_fixed_variance Q hodd 1 L hL hp).2
  rw [finite_variance_eq Q hodd] at hvar
  have hsum : (PP Q : ℝ)⁻¹ * ∑ r, Dens Q 1 L r ^ 2 =
      (∑ i ∈ range L, ∑ j ∈ range L, finiteTwin Q *
        ∑ d ∈ (PP Q).divisors, if d ∣ gap i j then ww d else 0) / (L : ℝ)^2 := by
    have hreal : ((PP Q : ℝ))⁻¹ * ∑ r, Dens Q 1 L r ^ 2 =
        (((L : ℝ) ^ 1)⁻¹) ^ 2 * ∑ a : Fin 1 → Fin L, ∑ a' : Fin 1 → Fin L,
          ((PP Q : ℝ))⁻¹ * ((VV Q)⁻¹) ^ 2 *
            ((univ.filter fun r : ZMod (PP Q) =>
              IsUnit r ∧ IsUnit (r + (shift (PP Q) a - shift (PP Q) a'))).card : ℝ) := by
      simp only [Dens, mul_pow, ← Finset.mul_sum, sum_sq_count]
      ring
    rw [hreal]
    let e : (Fin 1 → Fin L) ≃ Fin L := Equiv.funUnique (Fin 1) (Fin L)
    have hshift (a : Fin 1 → Fin L) : shift (PP Q) a = (2 : ZMod (PP Q))^(e a : ℕ) := by
      simp [shift, e, Equiv.funUnique]
    simp only [hshift, finite_corr Q hodd]
    have hreindex (F : ℕ → ℕ → ℝ) :
        (∑ a : Fin 1 → Fin L, ∑ a' : Fin 1 → Fin L, F (e a) (e a')) =
          ∑ i ∈ range L, ∑ j ∈ range L, F i j := by
      calc
        (∑ a : Fin 1 → Fin L, ∑ a' : Fin 1 → Fin L, F (e a) (e a')) =
            ∑ a : Fin 1 → Fin L, ∑ j : Fin L, F (e a) j :=
          sum_congr rfl (fun a _ => e.sum_comp (fun j => F (e a) j))
        _ = ∑ i : Fin L, ∑ j : Fin L, F i j := e.sum_comp (fun i => ∑ j : Fin L, F i j)
        _ = _ := by
          rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin L, F i j)]
          simp only [Fin.sum_univ_eq_sum_range]
    rw [hreindex (fun i j => finiteTwin Q * ∑ d ∈ (PP Q).divisors,
      if d ∣ gap i j then ww d else 0)]
    ring
  have hsum' : (PP Q : ℝ)⁻¹ * ∑ r, Dens Q 1 L r ^ 2 =
      finiteTwin Q * ∑ d ∈ (PP Q).divisors, limitWeight d := by
    rw [hsum]
    simp only [← mul_sum, mul_div_assoc]
    congr 1
    have hcomm (F : ℕ → ℕ → ℕ → ℝ) :
        (∑ i ∈ range L, ∑ j ∈ range L, ∑ d ∈ (PP Q).divisors, F i j d) =
        ∑ d ∈ (PP Q).divisors, ∑ i ∈ range L, ∑ j ∈ range L, F i j d := by
      simp_rw [Finset.sum_comm (s := range L) (t := (PP Q).divisors)]
    rw [hcomm, Finset.sum_div]
    refine sum_congr rfl (fun d hd => ?_)
    have hdd := Nat.dvd_of_mem_divisors hd
    have ho := (odd_PP Q hodd).of_dvd_nat hdd
    have hs := (squarefree_PP Q).squarefree_of_dvd hdd
    have hp' := two_pow_dvd Q hdd hp
    rw [period_sum ho hL (orderOf_dvd_of_pow_eq_one hp')]
    simp [limitWeight, ho, hs]
  linarith

private lemma finiteTwin_tendsto : Tendsto (fun y : ℕ => finiteTwin (Qy y)) atTop (𝓝 twinConstant) := by
  let f := fun p : ℕ => if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1)^2 else 0
  have hf (p : ℕ) : ‖f p‖ ≤ 4 * (1 / (p : ℝ)^2) := by
    unfold f
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from hp.2)
      have hp1 : 0 < (p : ℝ) - 1 := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsq : (p : ℝ)^2 ≤ 4 * ((p : ℝ) - 1)^2 := by nlinarith
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      simpa using hsq
    · simp
  have hsum := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left (4 : ℝ)
  have hmp := multipliable_one_sub_of_summable (Summable.of_nonneg_of_le (fun p => norm_nonneg (f p)) hf hsum)
  have hfg (p : ℕ) : 1 - f p = if p.Prime ∧ 2 < p then twinFactor p else 1 := by simp [f, twinFactor, sub_ite]
  have hprod (y : ℕ) : (∏ p ∈ range (y + 1), (1 - f p)) = finiteTwin (Qy y) := by
    simp only [hfg, ← prod_filter, Qy, finiteTwin]
    congr 1
    ext p
    simp only [mem_filter, mem_range]
    by_cases hp : Nat.Prime p
    · simp only [hp, true_and]
      have := hp.two_le
      omega
    · simp [hp]
  have hlim := hmp.hasProd.tendsto_prod_nat.comp (tendsto_atTop_mono (fun y : ℕ => Nat.le_succ y) tendsto_id)
  change Tendsto (fun y : ℕ => ∏ p ∈ range (y + 1), (1 - f p)) atTop
    (𝓝 (∏' p, (1 - f p))) at hlim
  rw [show (∏' p, (1 - f p)) = twinConstant by simp only [hfg, twinConstant, twinFactor]] at hlim
  simpa only [hprod] using hlim

private lemma finiteLimitWeight_tendsto :
    Tendsto (fun y : ℕ => ∑ d ∈ (PP (Qy y)).divisors, limitWeight d) atTop (𝓝 (∑' d, limitWeight d)) := by
  have hsum (y : ℕ) : (∑ d ∈ (PP (Qy y)).divisors, limitWeight d) =
      ∑' d, if d ∈ (PP (Qy y)).divisors then limitWeight d else 0 := by
    rw [tsum_eq_sum (s := (PP (Qy y)).divisors)]
    · exact sum_congr rfl (fun d hd => by rw [ite_eq_left hd])
    · intro d hd; rw [ite_eq_right hd]
  simp only [hsum]
  apply tendsto_tsum_of_dominated_convergence (bound := limitWeight) romanoff_summable
  · intro d
    by_cases hd : Odd d ∧ Squarefree d
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop d] with y hy
      have hd0 : 0 < d := by obtain ⟨k, hk⟩ := hd.1; omega
      have hdiv : d ∣ PP (Qy y) := by
        rw [← Nat.prod_primeFactors_of_squarefree hd.2]
        apply Finset.prod_dvd_prod_of_subset
        intro q hq
        have hqd := Nat.dvd_of_mem_primeFactors hq
        have hqle := Nat.le_of_dvd hd0 hqd
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hq, ?_⟩
        rintro rfl; exact (Nat.not_even_iff_odd.mpr hd.1) (even_iff_two_dvd.mpr hqd)
      rw [ite_eq_left (Nat.mem_divisors.mpr ⟨hdiv, PP_ne_zero _⟩)]
    · simp [limitWeight, hd]
  · apply Eventually.of_forall
    intro y d
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (limitWeight_nonneg d)]
    · rw [norm_zero]
      exact limitWeight_nonneg d

/-- The Romanoff constant equals twice the full one-power second moment. -/
theorem singularAverageConstant_eq_deltaOne : singularAverageConstant = 2 * (1 + DeltaK 1) := by
  have hl := finiteTwin_tendsto.mul finiteLimitWeight_tendsto
  have hr := (tendsto_const_nhds (x := (1 : ℝ))).add (finite_DeltaK_tendsto 1 (by decide))
  have heq : twinConstant * (∑' d, limitWeight d) = (1 : ℝ) + DeltaK 1 :=
    tendsto_nhds_unique hl (hr.congr fun y => (finite_second_moment (Qy y) (Qy_odd y)).symm)
  unfold singularAverageConstant
  rw [mul_assoc]
  exact congrArg (2 * ·) heq

/-- The exact limit on the signed-count scale, expressed as a variance. -/
theorem tendsto_singularAverage_bitLength_deltaOne :
    Tendsto (fun X : ℝ => singularAverage (bitLength X)) atTop (𝓝 (2 * (1 + DeltaK 1))) :=
  singularAverageConstant_eq_deltaOne ▸ tendsto_singularAverage_bitLength

/-- Discharges the named singular-average input in terms of the variance series. -/
theorem singularAverageInput_deltaOne : SingularAverageInput (2 * (1 + DeltaK 1)) :=
  singularAverageConstant_eq_deltaOne ▸ singularAverageInput_exact

end
end Erdos10.Explicit.Signed

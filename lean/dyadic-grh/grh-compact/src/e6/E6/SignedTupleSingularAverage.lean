import E6.SignedSingularAverage

/-! # Exact arithmetic singular-series averages at any fixed positive power -/

namespace Erdos10.Explicit.Signed

open Finset Filter Erdos10.Variance Erdos10.Actual
open scoped Topology Classical

noncomputable section

private lemma boxM2_lower (K : ℕ) (X : ℝ) (hH : 0 < HX K X) :
    (∑' e, gX K X e) ≤ boxM2 K X - 1 := by
  let S := (PP (QX X)).divisors.filter (1 < ·)
  have hs : ∀ e, e ∈ S ↔ e ∣ PP (QX X) ∧ 1 < e := by
    intro e
    simp [S, Nat.mem_divisors, PP_ne_zero]
  rw [tsum_eq_sum (s := S) (fun e he => by simp [gX, ← hs e, he])]
  rw [boxM2, (box_variance (QX X) (Qy_odd _) K (HX K X) hH).2]
  refine sum_le_sum (fun e he => ?_)
  rw [gX, ite_eq_left ((hs e).mp he)]
  exact min_le_left _ _

/-- Exact convergence of the box second moment; no sieve input. -/
theorem tendsto_boxM2_exact (K : ℕ) (hK : 1 ≤ K) :
    Tendsto (boxM2 K) atTop (𝓝 (1 + DeltaK K)) := by
  have hg : Tendsto (fun X => ∑' e, gX K X e) atTop (𝓝 (DeltaK K)) :=
    tendsto_tsum_of_dominated_convergence romanoff_summable (tendsto_gX K hK)
      (Eventually.of_forall (fun X e => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gX_nonneg K X e)]
        exact gX_le K X e))
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [(tendsto_order.mp hg).1 (a - 1) (by linarith),
      (tendsto_HX K hK).eventually_ge_atTop 1] with X hX hH
    linarith [boxM2_lower K X hH]
  · intro b hb
    filter_upwards [boxVar_le K hK ((b - (1 + DeltaK K)) / 2) (by linarith)] with X hX
    linarith

/-- Positive shifted powers, using the original `sa`; absolute difference in `ℕ`. -/
def tupleGap {K L : ℕ} (a b : Fin K → Fin L) : ℕ :=
  (Erdos10.Uncond.sa a - Erdos10.Uncond.sa b) + (Erdos10.Uncond.sa b - Erdos10.Uncond.sa a)

theorem tupleGap_eq_natAbs {K L : ℕ} (a b : Fin K → Fin L) :
    tupleGap a b = Int.natAbs ((Erdos10.Uncond.sa a : ℤ) - Erdos10.Uncond.sa b) := by
  rcases le_total (Erdos10.Uncond.sa a) (Erdos10.Uncond.sa b) with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h]
    simp [tupleGap, Nat.sub_eq_zero_of_le h]
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h]
    simp [tupleGap, Nat.sub_eq_zero_of_le h]

private lemma tupleGap_pos {K L : ℕ} (a b : Fin K → Fin L)
    (hne : Erdos10.Uncond.sa a ≠ Erdos10.Uncond.sa b) : 0 < tupleGap a b := by
  unfold tupleGap
  omega

private lemma tupleGap_le {K L : ℕ} (a b : Fin K → Fin L) : tupleGap a b ≤ 2^(K + L) := by
  have hsa (u : Fin K → Fin L) : Erdos10.Uncond.sa u ≤ 2^(K + L) := by
    unfold Erdos10.Uncond.sa
    calc
      (∑ i, 2 ^ ((u i : ℕ) + 1)) ≤ ∑ _i : Fin K, 2^L :=
        sum_le_sum fun i _ => Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (u i).isLt)
      _ = K * 2^L := by simp
      _ ≤ 2^(K + L) := by
        rw [pow_add]
        exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := K)).le
  have ha := hsa a
  have hb := hsa b
  unfold tupleGap
  omega

/-- The normalized off-diagonal sum over ordered exponent tuples. The diagonal is the set of
all equal *integer shifts*, not just identical tuples. -/
def tupleSingularAverage (K L : ℕ) : ℝ :=
  (∑ a : Fin K → Fin L, ∑ b : Fin K → Fin L,
    if Erdos10.Uncond.sa a = Erdos10.Uncond.sa b then 0 else singularSeries (tupleGap a b)) /
      (L : ℝ)^(2*K)

private def tf (q : ℕ) : ℝ := 1 - 1 / ((q : ℝ) - 1)^2
private def tfProd (Q : Finset ℕ) : ℝ := ∏ q ∈ Q, tf q

private def localInv (p : ℕ) : ℝ := ((p : ℝ) - 2)⁻¹

private def truncated (Q : Finset ℕ) (h : ℕ) : ℝ :=
  tfProd Q * ∏ q ∈ Q with q ∣ h, (1 + localInv q)

private lemma tf_nonneg {q : ℕ} (hq : 3 ≤ q) : 0 ≤ tf q := by
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
  unfold tf
  apply sub_nonneg.mpr
  apply (div_le_one (sq_pos_of_pos (show 0 < (q : ℝ) - 1 by linarith))).mpr
  nlinarith

private lemma tfProd_nonneg (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 3 ≤ q) : 0 ≤ tfProd Q :=
  prod_nonneg fun q hq => tf_nonneg (hQ q hq)

private lemma tfProd_le_one (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 3 ≤ q) : tfProd Q ≤ 1 := by
  unfold tfProd
  exact prod_le_one₀ (fun q hq => tf_nonneg (hQ q hq)) (fun q _ => sub_le_self _ (by positivity))

private lemma qy_three {z q : ℕ} (hq : q ∈ Qy z) : 3 ≤ q := by
  have := (fact_Qy z).out q hq |>.two_le
  have := Qy_odd z q hq
  omega

private lemma truncated_nonneg (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 3 ≤ q) (n : ℕ) : 0 ≤ truncated Q n := by
  apply mul_nonneg (tfProd_nonneg Q hQ)
  apply prod_nonneg
  intro q hq
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hQ q (mem_filter.mp hq).1
  unfold localInv
  exact add_nonneg zero_le_one (inv_nonneg.mpr (by linarith))

private lemma tupleGap_cast_zero {K L q : ℕ} (hq : Odd q) (a b : Fin K → Fin L) :
    ((tupleGap a b : ℕ) : ZMod q) = 0 ↔ shift q a = shift q b := by
  have hcast (v : Fin K → Fin L) : (Erdos10.Uncond.sa v : ZMod q) = shift q v * 2 := by
    unfold Erdos10.Uncond.sa shift
    simp only [Nat.cast_sum, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sum_mul]
  rcases le_total (Erdos10.Uncond.sa a) (Erdos10.Uncond.sa b) with h | h
  · rw [tupleGap, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, sub_eq_zero,
      hcast, hcast, (isUnit_two hq).mul_left_inj, eq_comm]
  · rw [tupleGap, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, sub_eq_zero,
      hcast, hcast, (isUnit_two hq).mul_left_inj]

private lemma truncated_corr {K L : ℕ} (Q : Finset ℕ) [hQ : Fact (∀ p ∈ Q, Nat.Prime p)]
    (hodd : ∀ q ∈ Q, q ≠ 2) (a b : Fin K → Fin L) :
    ((PP Q : ℝ))⁻¹ * ((VV Q)⁻¹)^2 *
        ((univ.filter fun r : ZMod (PP Q) => IsUnit r ∧
          IsUnit (r + (shift (PP Q) a - shift (PP Q) b))).card : ℝ) =
      truncated Q (tupleGap a b) := by
  rw [count_pair, VV, truncated, tfProd, prod_filter]
  simp only [PP]
  rw [Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine prod_congr rfl (fun q hq => ?_)
  have hp3 : 3 ≤ q := by have := (hQ.out q hq).two_le; have := hodd q hq; omega
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hp3
  have ho : Odd q := (hQ.out q hq).odd_of_ne_two (hodd q hq)
  have hmod : (((shift (∏ p ∈ Q, p) a - shift (∏ p ∈ Q, p) b).cast : ZMod q) = 0) ↔
      q ∣ tupleGap a b := by
    have hd : q ∣ ∏ p ∈ Q, p := Finset.dvd_prod_of_mem id hq
    change (((shift (PP Q) a - shift (PP Q) b).cast : ZMod q) = 0) ↔ _
    rw [ZMod.cast_sub hd, shift_cast hd, shift_cast hd, sub_eq_zero,
      ← ZMod.natCast_eq_zero_iff, tupleGap_cast_zero ho]
  rw [if_congr hmod rfl rfl]
  unfold tf localInv
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have hq2 : (q : ℝ) - 2 ≠ 0 := by linarith
  have hf : 1 - (q : ℝ)⁻¹ = ((q : ℝ) - 1) / q := by field_simp
  rw [hf]
  split_ifs <;> field_simp [hq0, hq1, hq2] <;> ring

private lemma boxM2_eq (K : ℕ) (X : ℝ) :
    boxM2 K X =
      (∑ a : Fin K → Fin (HX K X), ∑ b : Fin K → Fin (HX K X),
        truncated (QX X) (tupleGap a b)) / (HX K X : ℝ)^(2*K) := by
  unfold boxM2
  have hreal : ((PP (QX X) : ℝ))⁻¹ * ∑ r, Dens (QX X) K (HX K X) r ^ 2 =
      ((((HX K X : ℝ)) ^ K)⁻¹) ^ 2 * ∑ a : Fin K → Fin (HX K X), ∑ b : Fin K → Fin (HX K X),
        ((PP (QX X) : ℝ))⁻¹ * ((VV (QX X))⁻¹) ^ 2 *
          ((univ.filter fun r : ZMod (PP (QX X)) =>
            IsUnit r ∧ IsUnit (r + (shift (PP (QX X)) a - shift (PP (QX X)) b))).card : ℝ) := by
    simp only [Dens, mul_pow, ← Finset.mul_sum, sum_sq_count]
    ring
  rw [hreal]
  simp only [truncated_corr (QX X) (Qy_odd _), div_eq_mul_inv, ← inv_pow, pow_mul, mul_comm 2 K]
  ring

private lemma equalShift_card_le (K L : ℕ) (n : ℕ) :
    ((univ : Finset (Fin (K+1) → Fin L)).filter (fun a => Erdos10.Uncond.sa a = n)).card ≤ L^K := by
  let S := (univ : Finset (Fin (K+1) → Fin L)).filter (fun a => Erdos10.Uncond.sa a = n)
  let f : (Fin (K+1) → Fin L) → (Fin K → Fin L) := fun a i => a i.succ
  have hf : Set.InjOn f (S : Set (Fin (K+1) → Fin L)) := by
    intro a ha b hb h
    have ha' := (mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := (mem_filter.mp (Finset.mem_coe.mp hb)).2
    have he (i : Fin K) : a i.succ = b i.succ := congrFun h i
    have hs := ha'.trans hb'.symm
    simp only [Erdos10.Uncond.sa, Fin.sum_univ_succ, he] at hs
    have h0 : a 0 = b 0 := by
      apply Fin.ext
      have hp := Nat.add_right_cancel hs
      have hv := (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) hp
      omega
    funext i
    exact Fin.cases h0 he i
  calc
    S.card = (S.image f).card := (card_image_of_injOn hf).symm
    _ ≤ (univ : Finset (Fin K → Fin L)).card := card_le_card (subset_univ _)
    _ = L^K := by simp

private lemma truncated_zero_le (z : ℕ) :
    truncated (Qy z) 0 ≤ ∑ d ∈ (PP (Qy z)).divisors, ww d := by
  rw [truncated]
  simp only [dvd_zero, filter_true]
  have he : (∏ q ∈ Qy z, (1 + localInv q)) = ∑ d ∈ (PP (Qy z)).divisors, ww d := by
    simp_rw [add_comm (1 : ℝ)]
    rw [Finset.prod_add, divisors_eq (Qy z), Finset.sum_image (prod_injOn (Qy z))]
    simp only [prod_const_one, mul_one]
    refine sum_congr rfl (fun S hS => ?_)
    rw [ww, Nat.primeFactors_prod (fun p hp => (fact_Qy z).out p (mem_powerset.mp hS hp))]
    rfl
  rw [he]
  exact mul_le_of_le_one_left (sum_nonneg fun d hd => ww_nonneg
    ((odd_PP (Qy z) (Qy_odd z)).of_dvd_nat (Nat.dvd_of_mem_divisors hd)))
    (tfProd_le_one (Qy z) (fun _ => qy_three))

private def offTrunc (K L z : ℕ) : ℝ :=
  (∑ a : Fin K → Fin L, ∑ b : Fin K → Fin L,
    if Erdos10.Uncond.sa a = Erdos10.Uncond.sa b then 0 else truncated (Qy z) (tupleGap a b)) /
      (L : ℝ)^(2*K)

private def diagTrunc (K L z : ℕ) : ℝ :=
  (∑ a : Fin K → Fin L, ∑ b : Fin K → Fin L,
    if Erdos10.Uncond.sa a = Erdos10.Uncond.sa b then truncated (Qy z) 0 else 0) /
      (L : ℝ)^(2*K)

private lemma diagTrunc_nonneg (K L z : ℕ) : 0 ≤ diagTrunc K L z := by
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun a _ => sum_nonneg fun b _ => by
    split_ifs
    · exact truncated_nonneg (Qy z) (fun _ => qy_three) 0
    · exact le_rfl

private lemma diagTrunc_le (K L z : ℕ) (hK : 1 ≤ K) (hL : 0 < L) :
    diagTrunc K L z ≤ (∑ d ∈ (PP (Qy z)).divisors, ww d) / (L : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K-1, by omega⟩
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hrow (a : Fin (k+1) → Fin L) :
      (∑ b : Fin (k+1) → Fin L, if Erdos10.Uncond.sa a = Erdos10.Uncond.sa b then
        truncated (Qy z) 0 else 0) ≤ (L : ℝ)^k * truncated (Qy z) 0 := by
    simp only [eq_comm (a := Erdos10.Uncond.sa a), ← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (truncated_nonneg (Qy z) (fun _ => qy_three) 0)
    exact_mod_cast equalShift_card_le k L (Erdos10.Uncond.sa a)
  have hall := sum_le_sum (s := univ) (fun a _ => hrow a)
  simp only [sum_const, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow] at hall
  calc
    diagTrunc (k+1) L z ≤ ((L : ℝ)^(k+1) * ((L : ℝ)^k * truncated (Qy z) 0)) / (L : ℝ)^(2*(k+1)) :=
      div_le_div_of_nonneg_right hall (by positivity)
    _ = truncated (Qy z) 0 / (L : ℝ) := by
      rw [show 2*(k+1) = (k+1)+k+1 by omega, pow_add, pow_add, pow_one]
      simp only [pow_add, pow_one]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (truncated_zero_le z) hLr.le

private lemma offTrunc_eq (K : ℕ) (X : ℝ) :
    offTrunc K (HX K X) (zX X) = boxM2 K X - diagTrunc K (HX K X) (zX X) := by
  rw [eq_sub_iff_add_eq, boxM2_eq]
  unfold offTrunc diagTrunc
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl (fun a _ => ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun b _ => ?_)
  split_ifs with h
  · simp [tupleGap, h]
  · simp

private lemma diagTrunc_tendsto (K : ℕ) (hK : 1 ≤ K) :
    Tendsto (fun X => diagTrunc K (HX K X) (zX X)) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro m hm
    exact Eventually.of_forall (fun X => hm.trans_le (diagTrunc_nonneg K _ _))
  · intro m hm
    filter_upwards [(tendsto_HX K hK).eventually_ge_atTop 1,
      sum_ww_div_HX_tendsto K hK (m/2) (by positivity)] with X hH hsum
    exact ((diagTrunc_le K _ _ hK hH).trans hsum).trans_lt (by linarith)

private lemma offTrunc_tendsto (K : ℕ) (hK : 1 ≤ K) :
    Tendsto (fun X => offTrunc K (HX K X) (zX X)) atTop (𝓝 (1 + DeltaK K)) := by
  simpa only [offTrunc_eq, sub_zero] using (tendsto_boxM2_exact K hK).sub (diagTrunc_tendsto K hK)

private lemma tf_pos {q : ℕ} (hq : 3 ≤ q) : 0 < tf q := by
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
  unfold tf
  apply sub_pos.mpr
  apply (div_lt_one (sq_pos_of_pos (show 0 < (q : ℝ) - 1 by linarith))).mpr
  nlinarith

private lemma tfProd_tendsto : Tendsto (fun y : ℕ => tfProd (Qy y)) atTop (𝓝 twinConstant) := by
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
  have hfg (p : ℕ) : 1 - f p = if p.Prime ∧ 2 < p then tf p else 1 := by simp [f, tf, sub_ite]
  have hprod (y : ℕ) : (∏ p ∈ range (y + 1), (1 - f p)) = tfProd (Qy y) := by
    simp only [hfg, ← prod_filter, Qy, tfProd]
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
  rw [show (∏' p, (1 - f p)) = twinConstant by simp only [hfg, twinConstant, tf]] at hlim
  simpa only [hprod] using hlim

private lemma twinConstant_pos : 0 < twinConstant := by
  have hd : 0 ≤ DeltaK 1 := tsum_nonneg (deltaTerm_nonneg 1)
  have he := singularAverageConstant_eq_deltaOne
  unfold singularAverageConstant at he
  have hsum : 0 ≤ ∑' d : ℕ, if Odd d ∧ Squarefree d then ww d / (ordTwo d : ℝ) else 0 := by
    apply tsum_nonneg
    intro d
    split_ifs with h
    · exact div_nonneg (ww_nonneg h.1) (Nat.cast_nonneg _)
    · exact le_rfl
  by_contra! hn
  have hm := mul_nonpos_of_nonpos_of_nonneg (show 2 * twinConstant ≤ 0 by linarith) hsum
  linarith

private def scale (K L : ℕ) : ℝ := (4 * (K : ℝ)) * 2^L

private lemma scale_tendsto (K : ℕ) (hK : 1 ≤ K) : Tendsto (scale K) atTop atTop := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hp : (0 : ℝ) < 4 * K := by linarith
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hp

private lemma HX_scale (K L : ℕ) (hK : 1 ≤ K) : HX K (scale K L) = L := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hp : (4 : ℝ) * K ≠ 0 := by linarith
  unfold HX scale
  rw [mul_div_cancel_left₀ _ hp, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  exact Nat.floor_natCast _

private lemma zX_scale_ge (K : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ L : ℕ in atTop, L^2 ≤ zX (scale K L) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hp : (0 : ℝ) < 4 * K := by linarith
  have hlogK : 0 ≤ Real.log (4 * K) := Real.log_nonneg (by linarith)
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  filter_upwards [eventually_ge_atTop 8] with L hL
  have hLr : (8 : ℝ) ≤ L := by exact_mod_cast hL
  unfold zX scale
  apply Nat.le_floor
  push_cast
  rw [Real.log_mul hp.ne' (by positivity : (2 : ℝ)^L ≠ 0), Real.log_pow]
  have hlog : (L : ℝ)/2 ≤ Real.log (4 * (K : ℝ)) + L * Real.log 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (L : ℝ) by positivity) (sub_nonneg.mpr hlog2)]
  calc (L : ℝ)^2 ≤ ((L : ℝ)/2)^3 := by
        nlinarith [mul_nonneg (sq_nonneg (L : ℝ)) (sub_nonneg.mpr hLr)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hlog _

private lemma primeFactors_card_le {h n : ℕ} (hh : 0 < h) (hb : h ≤ 2^n) :
    h.primeFactors.card ≤ n := by
  have h₂ : (2 : ℕ)^h.primeFactors.card ≤ ∏ p ∈ h.primeFactors, p := by
    rw [← prod_const]
    exact Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (h₂.trans ((Nat.le_of_dvd hh (Nat.prod_primeFactors_dvd h)).trans hb))

private lemma loc_nonneg {p : ℕ} (hp : 3 ≤ p) : 0 ≤ localInv p := by
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp
  exact inv_nonneg.mpr (by linarith)

private lemma tailFactor_bounds (h z L n : ℕ) (hh : 0 < h) (hb : h ≤ 2^n)
    (hL : 0 < L) (hz : L^2 ≤ z) :
    let S := (h.primeFactors.filter (2 < ·)).filter (fun p => p ∉ Qy z)
    1 ≤ (∏ p ∈ S, (1 + localInv p)) ∧
      (∏ p ∈ S, (1 + localInv p)) ≤ Real.exp (3 * (n : ℝ) / (L : ℝ)^2) := by
  dsimp only
  let S := (h.primeFactors.filter (2 < ·)).filter (fun p => p ∉ Qy z)
  have hS (p : ℕ) (hp : p ∈ S) : 3 ≤ p ∧ z < p := by
    simp only [S, mem_filter] at hp
    have hprime := Nat.prime_of_mem_primeFactors hp.1.1
    refine ⟨hp.1.2, ?_⟩
    by_contra! hle
    apply hp.2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hprime, by omega⟩
  constructor
  · exact one_le_prod₀ fun p hp => le_add_of_nonneg_right (loc_nonneg (hS p hp).1)
  have hc : (S.card : ℝ) ≤ n := by
    exact_mod_cast (card_le_card ((filter_subset _ _).trans (filter_subset _ _)) : S.card ≤ h.primeFactors.card).trans
      (primeFactors_card_le hh hb)
  have hr : (0 : ℝ) < L := by exact_mod_cast hL
  have hloc (p : ℕ) (hp : p ∈ S) : localInv p ≤ 3 / (L : ℝ)^2 := by
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1
    have hpz : (L : ℝ)^2 ≤ p := by exact_mod_cast hz.trans (hS p hp).2.le
    unfold localInv
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (sq_pos_of_pos hr), one_mul]
    linarith
  calc
    _ ≤ ∏ p ∈ S, Real.exp (localInv p) :=
      prod_le_prod₀ (fun p hp => add_nonneg zero_le_one (loc_nonneg (hS p hp).1))
        (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (localInv p))
    _ = Real.exp (∑ p ∈ S, localInv p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((S.card : ℝ) * (3 / (L : ℝ)^2)) := by
      apply Real.exp_le_exp.mpr
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := S) hloc
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [show 3 * (n : ℝ) / (L : ℝ)^2 = (n : ℝ) * (3 / (L : ℝ)^2) by ring]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

private lemma compare_series (h z L n : ℕ) (hh : 0 < h) (hb : h ≤ 2^n)
    (hL : 0 < L) (hz : L^2 ≤ z) :
    let A := 2 * twinConstant / tfProd (Qy z) * truncated (Qy z) h
    A ≤ singularSeries h ∧ singularSeries h ≤ A * Real.exp (3 * (n : ℝ) / (L : ℝ)^2) := by
  let pf := h.primeFactors.filter (2 < ·)
  have hp3 (p : ℕ) (hp : p ∈ pf) : (3 : ℝ) ≤ p := by
    exact_mod_cast (show 3 ≤ p from (mem_filter.mp hp).2)
  have hpf : pf.filter (· ∈ Qy z) = (Qy z).filter (· ∣ h) := by
    ext p
    simp only [pf, mem_filter]
    constructor
    · exact fun x => ⟨x.2, Nat.dvd_of_mem_primeFactors x.1.1⟩
    · intro x
      exact ⟨⟨Nat.mem_primeFactors.mpr ⟨(fact_Qy z).out p x.1, x.2, hh.ne'⟩, qy_three x.1⟩, x.1⟩
  have hloc (p : ℕ) (hp : p ∈ pf) : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + localInv p := by
    have := hp3 p hp
    have hp₂ : (p : ℝ) - 2 ≠ 0 := by linarith
    unfold localInv
    field_simp [hp₂]
    ring
  have hprod : 0 < tfProd (Qy z) := prod_pos fun q hq => tf_pos (qy_three hq)
  have hscalar : 2 * twinConstant / tfProd (Qy z) * truncated (Qy z) h =
      2 * twinConstant * ∏ p ∈ (Qy z).filter (· ∣ h), (1 + localInv p) := by
    unfold truncated
    field_simp
  have hbase : 0 ≤ 2 * twinConstant * ∏ p ∈ (Qy z).filter (· ∣ h), (1 + localInv p) := by
    apply mul_nonneg (by linarith [twinConstant_pos])
    exact prod_nonneg fun q hq => add_nonneg zero_le_one (loc_nonneg (qy_three (mem_filter.mp hq).1))
  have key := tailFactor_bounds h z L n hh hb hL hz
  dsimp only at key ⊢
  rw [hscalar, singularSeries]
  change _ ≤ (2 * twinConstant) * (∏ p ∈ pf, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ∧ _
  rw [prod_congr rfl hloc, ← prod_filter_mul_prod_filter_not pf (· ∈ Qy z), hpf, ← mul_assoc]
  exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonneg_left key.1 hbase,
    mul_le_mul_of_nonneg_left key.2 hbase⟩

private def lowerAverage (K L : ℕ) : ℝ :=
  2 * twinConstant / tfProd (Qy (zX (scale K L))) * offTrunc K L (zX (scale K L))

private def tailExp (K L : ℕ) : ℝ := Real.exp (3 * ((K + L : ℕ) : ℝ) / (L : ℝ)^2)

private lemma compare_averages (K L : ℕ) (hL : 0 < L) (hz : L^2 ≤ zX (scale K L)) :
    lowerAverage K L ≤ tupleSingularAverage K L ∧
      tupleSingularAverage K L ≤ lowerAverage K L * tailExp K L := by
  unfold lowerAverage offTrunc tupleSingularAverage
  simp only [← mul_div_assoc, div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul]
  have hcomp (a b : Fin K → Fin L) := fun (hne : Erdos10.Uncond.sa a ≠ Erdos10.Uncond.sa b) =>
    compare_series (tupleGap a b) (zX (scale K L)) L (K + L) (tupleGap_pos a b hne) (tupleGap_le a b) hL hz
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    split_ifs with h
    · simp
    · simpa only [div_mul_eq_mul_div] using (hcomp a b h).1
  · apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    split_ifs with h
    · simp
    · simpa only [div_mul_eq_mul_div, tailExp] using (hcomp a b h).2

private lemma lowerAverage_tendsto (K : ℕ) (hK : 1 ≤ K) :
    Tendsto (lowerAverage K) atTop (𝓝 (2 * (1 + DeltaK K))) := by
  have hz := tendsto_zX.comp (scale_tendsto K hK)
  have hf := tfProd_tendsto.comp hz
  have ho := (offTrunc_tendsto K hK).comp (scale_tendsto K hK)
  have hc := (tendsto_const_nhds (x := 2 * twinConstant)).div hf twinConstant_pos.ne'
  rw [mul_div_cancel_right₀ _ twinConstant_pos.ne'] at hc
  change Tendsto (fun L : ℕ => lowerAverage K L) atTop (𝓝 (2 * (1 + DeltaK K)))
  simpa [lowerAverage, Function.comp_def, HX_scale K _ hK] using hc.mul ho

private lemma tailExp_tendsto (K : ℕ) : Tendsto (tailExp K) atTop (𝓝 1) := by
  have hL : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun L : ℕ => (K : ℝ) / (L : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
  have h3 := ((h0.add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (3 : ℝ)).div_atTop hL
  have ha : Tendsto (fun L : ℕ => 3 * ((K + L : ℕ) : ℝ) / (L : ℝ)^2) atTop (𝓝 0) := by
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    push_cast
    field_simp
  change Tendsto (fun L : ℕ => tailExp K L) atTop (𝓝 1)
  simpa [tailExp, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp ha

/-- Exact off-diagonal singular-series average for every fixed `K ≥ 1`, using the original
shifted exponent sum `Erdos10.Uncond.sa`. -/
theorem tendsto_tupleSingularAverage (K : ℕ) (hK : 1 ≤ K) :
    Tendsto (tupleSingularAverage K) atTop (𝓝 (2 * (1 + DeltaK K))) := by
  have hl := lowerAverage_tendsto K hK
  have hu := hl.mul (tailExp_tendsto K)
  rw [mul_one] at hu
  have h : ∀ᶠ L : ℕ in atTop, lowerAverage K L ≤ tupleSingularAverage K L ∧
      tupleSingularAverage K L ≤ lowerAverage K L * tailExp K L := by
    filter_upwards [eventually_ge_atTop 1, zX_scale_ge K hK] with L hL hz
    exact compare_averages K L hL hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (h.mono fun _ hL => hL.1) (h.mono fun _ hL => hL.2)

/-- The same limit on the signed-density endpoint scale. -/
theorem tendsto_tupleSingularAverage_bitLength (K : ℕ) (hK : 1 ≤ K) :
    Tendsto (fun X : ℝ => tupleSingularAverage K (bitLength X)) atTop (𝓝 (2 * (1 + DeltaK K))) :=
  (tendsto_tupleSingularAverage K hK).comp tendsto_bitLength_atTop

/-- Eventual upper bound in the form needed by a signed-density input. -/
theorem tupleSingularAverage_bitLength_le (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, tupleSingularAverage K (bitLength X) ≤ 2 * (1 + DeltaK K) + ε :=
  ((tendsto_order.mp (tendsto_tupleSingularAverage_bitLength K hK)).2 _ (by linarith)).mono
    (fun _ h => h.le)

end
end Erdos10.Explicit.Signed

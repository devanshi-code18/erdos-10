import E6.FixedRQInterface
import E6.SignedTailAdapter
import E6.SignedRamanujanTail

/-!
# The odd-denominator arithmetic moment at `Q = X^{1/4−δ}` and `L = Lx k X`

`tendsto_fixedRQArithmetic`: for `k ≥ 2` and `0 < δ ≤ 1/5000`,
`Σ_{q ≤ X^{1/4−δ} odd} Σ_{(b,q)=1} c_q² |z_L(b/q)|^{2k} → 1 + Δ_k`.

* Rankin tail at cutoffs `Y ≥ X^{1/5}` (`singularSeries_partial_fifth`, rate `X^{-3/80}`).
* The frozen discrete limit for all moduli, `discreteMoment ⌊Y⌋ (Lx k X) k → 2(1+Δ_k)`,
  for general lengths (`tendsto_discreteMoment_gen`).
* Parity: for odd `q`, `c_{2q}(h) = c_q(h)` at even `h`, so the moduli `2q` repeat the moduli `q`
  and multiples of `4` vanish: `full(N) = odd(N) + odd(⌊N/2⌋)`. Hence
  `full(N)/2 ≤ odd(N) ≤ full(2N)/2`.
-/

namespace Erdos10.Explicit.Signed

open Filter Finset Erdos10.Variance Erdos10.Uncond
open scoped Topology Classical

noncomputable section

namespace FixedRQ

open RamTail

/-! ### Rankin tail at `Y ≥ X^{1/5}` -/

theorem singularSeries_partial_fifth (Y : ℝ → ℝ) (hY : ∀ᶠ X : ℝ in atTop, X ^ (1 / 5 : ℝ) ≤ Y X) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 0 < h → (h : ℝ) ≤ X → Even h →
      |∑ q ∈ Icc 1 ⌊Y X⌋₊, (ArithmeticFunction.moebius q : ℝ) ^ 2 * ramanujanSum q h /
          (Nat.totient q : ℝ) ^ 2 - singularSeries h| ≤ ε := by
  intro ε hε
  obtain ⟨c, hc, hφ⟩ := totient_78
  obtain ⟨Cτ, hCτ, hτ⟩ := card_divisors_le (1 / 16) (by norm_num)
  set K := ∑' m, kk m with hKdef
  have hK0 : 0 ≤ K := tsum_nonneg kk_nonneg
  set A := Cτ * (c⁻¹ ^ 2 * K) with hAdef
  have hA0 : 0 ≤ A := by positivity
  have ht : Tendsto (fun X : ℝ => A * X ^ (-(3 / 80 : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 80)).const_mul A
  filter_upwards [hY, ht.eventually (Iic_mem_nhds hε), eventually_ge_atTop (1 : ℝ)] with
    X hYX hA hX1 h hh0 hhX heven
  have hh : 1 ≤ h := hh0
  have hX0 : 0 < X := by linarith
  set N := ⌊Y X⌋₊ with hN
  have hdef : ∑ q ∈ Icc 1 N, (ArithmeticFunction.moebius q : ℝ) ^ 2 * ramanujanSum q h /
      (Nat.totient q : ℝ) ^ 2 = ∑ q ∈ Icc 1 N, gg h q := rfl
  rw [hdef, ← tsum_gg_eq h hh heven, abs_sub_comm]
  refine (tail_le h hh hc hφ N).trans ?_
  have hX5 : 0 < X ^ (1 / 5 : ℝ) := by positivity
  have hNY : X ^ (1 / 5 : ℝ) ≤ (N : ℝ) + 1 := by
    have hYpos : 0 < Y X := hX5.trans_le hYX
    exact hYX.trans (Nat.lt_floor_add_one (Y X)).le
  have h1 : ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ X ^ (-(1 / 10 : ℝ)) := by
    calc ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ (X ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hX5 hNY (by norm_num)
      _ = X ^ (-(1 / 10 : ℝ)) := by rw [← Real.rpow_mul hX0.le]; norm_num
  have h2 : ((h.divisors.card : ℕ) : ℝ) ≤ Cτ * X ^ (1 / 16 : ℝ) :=
    (hτ h hh).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hhX (by norm_num)) hCτ.le)
  have hB0 : 0 ≤ c⁻¹ ^ 2 * K := by positivity
  calc ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((h.divisors.card : ℝ) * (c⁻¹ ^ 2 * K))
      ≤ X ^ (-(1 / 10 : ℝ)) * ((Cτ * X ^ (1 / 16 : ℝ)) * (c⁻¹ ^ 2 * K)) := by
        gcongr
    _ = A * (X ^ (-(1 / 10 : ℝ)) * X ^ (1 / 16 : ℝ)) := by rw [hAdef]; ring
    _ = A * X ^ (-(3 / 80 : ℝ)) := by rw [← Real.rpow_add hX0]; norm_num
    _ ≤ ε := hA

theorem uniformTail_fifth (Y : ℝ → ℝ) (hY : ∀ᶠ X : ℝ in atTop, X ^ (1 / 5 : ℝ) ≤ Y X) :
    UniformRamanujanTail Y := by
  intro ε he
  filter_upwards [singularSeries_partial_fifth Y hY ε he] with X hX
  intro h hpos hle hev
  rw [modelRamanujanKernel_nat]
  exact hX h hpos hle hev

/-! ### The frozen discrete limit at a general length -/

lemma diag_gen (Y : ℝ → ℝ) (Lf : ℝ → ℕ) (j : ℕ) (hj : 2 ≤ j) (hL : Tendsto Lf atTop atTop)
    (hY : ∀ᶠ X : ℝ in atTop, diagonalWeight (Y X) ≤ (Lf X : ℝ)) :
    Tendsto (fun X : ℝ => ((shiftCollisionCount (Lf X) j : ℕ) : ℝ) * diagonalWeight (Y X) /
      (Lf X : ℝ) ^ (2 * j)) atTop (nhds 0) := by
  let C : ℝ := Erdos10.Delta10.cmax j
  have hc : 0 ≤ C := Nat.cast_nonneg _
  have hl : ∀ᶠ X : ℝ in atTop, 0 < Lf X := hL.eventually_gt_atTop 0
  have hv : Tendsto (fun X : ℝ => C / (Lf X : ℝ)) atTop (nhds 0) := by
    have hl' : Tendsto (fun X : ℝ => (Lf X : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hL
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp hl')
  refine squeeze_zero' (Eventually.of_forall (fun _ => by unfold diagonalWeight; positivity)) ?_ hv
  filter_upwards [hY, hl] with X hY' hL
  set L := Lf X
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hD : (shiftCollisionCount L j : ℝ) ≤ C * (L : ℝ) ^ j := by
    rw [shiftCollision_DK]
    dsimp only [C]
    exact_mod_cast Erdos10.Delta10.DK_le j L
  have hY0 : 0 ≤ diagonalWeight (Y X) := by unfold diagonalWeight; positivity
  have hp : (L : ℝ) ^ (j + 2) ≤ (L : ℝ) ^ (2 * j) := pow_le_pow_right₀ hr (by omega)
  apply (div_le_iff₀ (pow_pos hLr _)).2
  calc
    _ ≤ C * (L : ℝ) ^ j * (L : ℝ) := mul_le_mul hD hY' hY0 (by positivity)
    _ = (C / (L : ℝ)) * (L : ℝ) ^ (j + 2) := by rw [pow_add]; field_simp [hLr.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

lemma offdiag_gen (Y : ℝ → ℝ) (Lf : ℝ → ℕ) (hY : UniformRamanujanTail Y) (K : ℕ)
    (hpos : ∀ᶠ X : ℝ in atTop, 0 < Lf X)
    (hbound : ∀ᶠ X : ℝ in atTop, ∀ a b : Fin K → Fin (Lf X), (tupleGap a b : ℝ) ≤ X) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      |discreteOffdiag ⌊Y X⌋₊ (Lf X) K / (Lf X : ℝ) ^ (2 * K) -
        tupleSingularAverage K (Lf X)| ≤ ε := by
  intro ε hε
  filter_upwards [hY ε hε, hpos, hbound] with X hY hL hbound
  set L := Lf X
  set Q := ⌊Y X⌋₊
  have hℓ : (0 : ℝ) < L := by exact_mod_cast hL
  let f (a b : Fin K → Fin L) : ℝ := if sa a = sa b then 0 else modelRamanujanKernel Q ((sa a : ℤ) - sa b)
  let g (a b : Fin K → Fin L) : ℝ := if sa a = sa b then 0 else singularSeries (tupleGap a b)
  have hc (a b) : |f a b - g a b| ≤ ε := by
    by_cases he : sa a = sa b
    · simp [f, g, he, hε.le]
    · simp only [f, g, if_neg he]
      rw [modelRamanujanKernel_natAbs, ← tupleGap_eq_natAbs]
      exact hY _ (by unfold tupleGap; omega) (hbound a b) (tupleGap_even a b)
  change |(∑ a, ∑ b, f a b) / (L : ℝ) ^ (2 * K) - (∑ a, ∑ b, g a b) / (L : ℝ) ^ (2 * K)| ≤ ε
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos (pow_pos hℓ _)]
  apply (div_le_iff₀ (pow_pos hℓ _)).2
  calc
    _ ≤ ∑ a : Fin K → Fin L, |∑ b, (f a b - g a b)| := by
      simp_rw [← sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, |f a b - g a b| := sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _ : Fin K → Fin L, ∑ _ : Fin K → Fin L, ε :=
        sum_le_sum (fun a _ => sum_le_sum fun b _ => hc a b)
    _ = _ := by simp [Fintype.card_fun, nsmul_eq_mul, Finset.card_univ, ← pow_add]; ring

theorem tendsto_discreteMoment_gen (Y : ℝ → ℝ) (Lf : ℝ → ℕ) (K : ℕ) (hK : 2 ≤ K)
    (hT : UniformRamanujanTail Y) (hL : Tendsto Lf atTop atTop)
    (hgap : ∀ᶠ X : ℝ in atTop, ∀ a b : Fin K → Fin (Lf X), (tupleGap a b : ℝ) ≤ X)
    (hdiag : ∀ᶠ X : ℝ in atTop, diagonalWeight (Y X) ≤ (Lf X : ℝ)) :
    Tendsto (fun X : ℝ => discreteMoment ⌊Y X⌋₊ (Lf X) K) atTop (nhds (2 * (1 + DeltaK K))) := by
  have hsmall : Tendsto (fun X : ℝ => discreteOffdiag ⌊Y X⌋₊ (Lf X) K / (Lf X : ℝ) ^ (2 * K) -
        tupleSingularAverage K (Lf X)) atTop (nhds 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [offdiag_gen Y Lf hT K (hL.eventually_gt_atTop 0) hgap (ε / 2) (by positivity)]
      with X h
    rw [Real.dist_eq, sub_zero]
    linarith only [h, hε]
  have hoff := hsmall.add ((tendsto_tupleSingularAverage K (by omega)).comp hL)
  simp only [Function.comp_def, sub_add_cancel, zero_add] at hoff
  have hd := diag_gen Y Lf K hK hL hdiag
  have h' := hd.add hoff
  simp only [zero_add] at h'
  apply h'.congr
  intro X
  rw [discreteMoment_eq_diag_add_offdiag, add_div]
  rfl

/-! ### The length `Lx k X` -/

lemma two_pow_floor_logb_le {y : ℝ} (hy : 1 ≤ y) : (2 : ℝ) ^ ⌊Real.logb 2 y⌋₊ ≤ y := by
  have h0 : 0 ≤ Real.logb 2 y := Real.logb_nonneg (by norm_num) hy
  calc (2 : ℝ) ^ ⌊Real.logb 2 y⌋₊ = (2 : ℝ) ^ (⌊Real.logb 2 y⌋₊ : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ Real.logb 2 y := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le h0)
    _ = y := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)

lemma Lx_tendsto (k : ℕ) (hk : 1 ≤ k) : Tendsto (Lx k) atTop atTop := by
  have hk0 : (0 : ℝ) < 4 * k := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                                   linarith
  unfold Lx
  apply tendsto_nat_floor_atTop.comp
  apply (Real.tendsto_logb_atTop (by norm_num)).comp
  exact tendsto_id.atTop_div_const hk0

lemma Lx_gap (k : ℕ) (hk : 1 ≤ k) : ∀ᶠ X : ℝ in atTop, ∀ a b : Fin k → Fin (Lx k X),
    (tupleGap a b : ℝ) ≤ X := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < 4 * k := by linarith
  filter_upwards [eventually_ge_atTop (4 * (k : ℝ))] with X hX a b
  have hy : 1 ≤ X / (4 * k) := by rw [le_div_iff₀ hk0]; linarith
  have h2 : (2 : ℝ) ^ Lx k X ≤ X / (4 * k) := two_pow_floor_logb_le hy
  have ha := sa_le a
  have hb := sa_le b
  have hh : tupleGap a b ≤ k * 2 ^ Lx k X := by unfold tupleGap; omega
  have hh' : (tupleGap a b : ℝ) ≤ k * (2 : ℝ) ^ Lx k X := by exact_mod_cast hh
  calc (tupleGap a b : ℝ) ≤ k * (2 : ℝ) ^ Lx k X := hh'
    _ ≤ k * (X / (4 * k)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = X / 4 := by field_simp
    _ ≤ X := by linarith

lemma diagonalWeight_mono {Y Z : ℝ} (h : Y ≤ Z) : diagonalWeight Y ≤ diagonalWeight Z := by
  unfold diagonalWeight
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    rw [mem_Icc] at hq ⊢
    exact ⟨hq.1, hq.2.trans (Nat.floor_le_floor h)⟩
  · intro q _ _; positivity

lemma diag_le_Lx (k : ℕ) (hk : 1 ≤ k) (Y : ℝ → ℝ)
    (hY : ∀ᶠ X : ℝ in atTop, Y X ≤ 2 * X ^ (1 / 4 : ℝ)) :
    ∀ᶠ X : ℝ in atTop, diagonalWeight (Y X) ≤ (Lx k X : ℝ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < 4 * k := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set Z : ℝ → ℝ := fun X => 2 * X ^ (1 / 4 : ℝ)
  have hZ : Tendsto Z atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul_atTop (by norm_num)
  have hr := (tendsto_order.1 (diagonalWeight_ratio.comp hZ)).2 2 (by norm_num)
  set c₀ := Real.log (4 * k) / Real.log 2 + 1 with hc₀
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (4 * Real.log 2 + 2 * c₀ + 2)
  filter_upwards [hY, hr, hlog, hZ.eventually_ge_atTop 2, eventually_ge_atTop (4 * (k : ℝ))] with
    X hYX hrX hlX hZX hX4
  have hX0 : 0 < X := by linarith
  simp only [Function.comp] at hrX
  have hlZ : 0 < Real.log (Z X) := Real.log_pos (by linarith)
  have h1 : diagonalWeight (Z X) ≤ 2 * Real.log (Z X) := by
    have := (div_lt_iff₀ hlZ).1 hrX; linarith
  have h2 : Real.log (Z X) = Real.log 2 + Real.log X / 4 := by
    simp only [Z]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hX0]; ring
  -- lower bound for `Lx`
  have hy : 1 ≤ X / (4 * k) := by rw [le_div_iff₀ hk0]; linarith
  have h3 : Real.logb 2 (X / (4 * k)) - 1 ≤ (Lx k X : ℝ) := by
    have := Nat.lt_floor_add_one (Real.logb 2 (X / (4 * k)))
    unfold Lx; linarith
  have h4 : Real.logb 2 (X / (4 * k)) = (Real.log X - Real.log (4 * k)) / Real.log 2 := by
    rw [Real.logb, Real.log_div hX0.ne' hk0.ne']
  have hlX0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have h5 : Real.log X - Real.log (4 * k) ≤ (Real.log X - Real.log (4 * k)) / Real.log 2 + 0 := by
    have hnum : 0 ≤ Real.log X - Real.log (4 * k) := by
      have := Real.log_le_log (by positivity) hX4; linarith
    rw [add_zero, le_div_iff₀ hl2]
    nlinarith
  have h6 : Real.log (4 * k) ≤ Real.log (4 * k) / Real.log 2 := by
    rw [le_div_iff₀ hl2]
    have : 0 ≤ Real.log (4 * k) := Real.log_nonneg (by linarith)
    nlinarith
  calc diagonalWeight (Y X) ≤ diagonalWeight (Z X) := diagonalWeight_mono hYX
    _ ≤ 2 * Real.log (Z X) := h1
    _ = 2 * Real.log 2 + Real.log X / 2 := by rw [h2]; ring
    _ ≤ Real.log X - c₀ - 1 := by linarith
    _ ≤ (Lx k X : ℝ) := by rw [hc₀]; linarith

/-! ### Parity of the denominators -/

/-- the reduced-residue moment at one denominator -/
def Mq (L k q : ℕ) : ℝ := ∑ b ∈ Erdos10.GRH.cop q, ‖dyadic L ((b : ℝ) / q)‖ ^ (2 * k)

lemma dyadic_pow_norm_eq' (L j : ℕ) (θ : ℝ) :
    ‖dyadic L θ‖ ^ (2 * j) =
      (∑ u : Fin j → Fin L, ∑ v : Fin j → Fin L,
        (phase ((((sa u : ℤ) - sa v : ℤ) : ℝ) * θ)).re) / (L : ℝ) ^ (2 * j) := by
  calc
    _ = ‖dyadic L θ ^ j‖ ^ 2 := by rw [norm_pow, ← pow_mul, mul_comm j 2]
    _ = _ := by
      rw [dyadic_pow, norm_div, div_pow, norm_pow, Complex.norm_natCast, ← pow_mul, mul_comm j 2]
      congr 1
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
        ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
      simp only [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      rw [phase_eq_ex, phase_eq_ex, conj_ex, ← ex_add, phase_eq_ex, Int.cast_sub]
      push_cast
      congr 2
      ring

lemma sum_cop_phase_re' (q : ℕ) (h : ℤ) :
    (∑ b ∈ Erdos10.GRH.cop q, (phase ((h : ℝ) * ((b : ℝ) / q))).re) =
      Erdos10.Explicit.ramanujanSum q h.natAbs := by
  simpa only [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re (sum_cop_phase_int q h)

lemma Mq_eq (L k q : ℕ) : Mq L k q =
    (∑ u : Fin k → Fin L, ∑ v : Fin k → Fin L,
      Erdos10.Explicit.ramanujanSum q ((sa u : ℤ) - sa v).natAbs) / (L : ℝ) ^ (2 * k) := by
  unfold Mq
  simp_rw [dyadic_pow_norm_eq', ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun v _ => sum_cop_phase_re' _ _)

lemma isMult_Fh' (h : ℕ) : (Fh h).IsMultiplicative := by
  refine ⟨by simp [Fh_apply], fun {m n} hmn => ?_⟩
  simp only [Fh_apply]
  by_cases hm : m ∣ h ∧ m ≠ 0
  · by_cases hn : n ∣ h ∧ n ≠ 0
    · rw [if_pos hm, if_pos hn, if_pos ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd hmn hm.1 hn.1,
        mul_ne_zero hm.2 hn.2⟩]; push_cast; ring
    · rw [if_neg hn, mul_zero, if_neg]
      rintro ⟨h1, h2⟩
      exact hn ⟨(Dvd.intro_left m rfl).trans h1, right_ne_zero_of_mul h2⟩
  · rw [if_neg hm, zero_mul, if_neg]
    rintro ⟨h1, h2⟩
    exact hm ⟨(Dvd.intro n rfl).trans h1, left_ne_zero_of_mul h2⟩

lemma ramanujanSum_two {h : ℕ} (hh : Even h) : Erdos10.Explicit.ramanujanSum 2 h = 1 := by
  unfold Erdos10.Explicit.ramanujanSum
  have hf : (range 2).filter (fun b => Nat.Coprime b 2) = {1} := by decide
  rw [hf, sum_singleton]
  obtain ⟨m, rfl⟩ := hh
  have e : 2 * Real.pi * ((1 : ℕ) : ℝ) * ((m + m : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = (m : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [e, Real.cos_nat_mul_two_pi]

lemma ramanujanSum_two_mul {q h : ℕ} (hq : Odd q) (hh : Even h) :
    Erdos10.Explicit.ramanujanSum (2 * q) h = Erdos10.Explicit.ramanujanSum q h := by
  have hF := (isMult_Fh' h).mul (ArithmeticFunction.isMultiplicative_moebius.intCast (R := ℝ))
  have hcop : Nat.Coprime 2 q := (Nat.coprime_two_left).2 hq
  rw [ramanujanSum_eq_conv, ramanujanSum_eq_conv, hF.map_mul_of_coprime hcop,
    ← ramanujanSum_eq_conv, ramanujanSum_two hh, one_mul]

lemma Mq_two_mul (L k : ℕ) {q : ℕ} (hq : Odd q) : Mq L k (2 * q) = Mq L k q := by
  rw [Mq_eq, Mq_eq]
  congr 1
  apply sum_congr rfl; intro u _
  apply sum_congr rfl; intro v _
  apply ramanujanSum_two_mul hq
  rw [Int.natAbs_even]
  exact ((Int.even_coe_nat _).2 (sa_even u)).sub ((Int.even_coe_nat _).2 (sa_even v))

lemma Mq_nonneg (L k q : ℕ) : 0 ≤ Mq L k q := sum_nonneg fun _ _ => by positivity

/-- the weight `‖μ(q)/φ(q)‖²` -/
def wq (q : ℕ) : ℝ := ‖arcCoeff q‖ ^ 2

lemma wq_eq (q : ℕ) : wq q = (Erdos10.GRH.cq q) ^ 2 := by
  unfold wq arcCoeff Erdos10.GRH.cq
  rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma wq_two_mul {q : ℕ} (hq : Odd q) : wq (2 * q) = wq q := by
  have hcop : Nat.Coprime 2 q := (Nat.coprime_two_left).2 hq
  rw [wq_eq, wq_eq]
  unfold Erdos10.GRH.cq
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    Nat.totient_mul hcop, Nat.totient_two, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  push_cast
  ring

lemma wq_four_mul (m : ℕ) : wq (2 * (2 * m)) = 0 := by
  rw [wq_eq]
  unfold Erdos10.GRH.cq
  have hns : ¬ Squarefree (2 * (2 * m)) := by
    intro hs
    have := hs 2 ⟨m, by ring⟩
    exact absurd (Nat.isUnit_iff.1 this) (by norm_num)
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
  simp

/-- the odd-denominator moment -/
def oddSum (L k N : ℕ) : ℝ := ∑ q ∈ (Icc 1 N).filter Odd, wq q * Mq L k q

lemma oddSum_mono (L k : ℕ) {N N' : ℕ} (h : N ≤ N') : oddSum L k N ≤ oddSum L k N' := by
  unfold oddSum
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    simp only [mem_filter, mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, hq.1.2.trans h⟩, hq.2⟩
  · intro q _ _
    exact mul_nonneg (by unfold wq; positivity) (Mq_nonneg L k q)

lemma discreteMoment_eq (N L k : ℕ) : discreteMoment N L k = ∑ q ∈ Icc 1 N, wq q * Mq L k q := rfl

lemma discreteMoment_mono (L k : ℕ) {N N' : ℕ} (h : N ≤ N') :
    discreteMoment N L k ≤ discreteMoment N' L k := by
  rw [discreteMoment_eq, discreteMoment_eq]
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    rw [mem_Icc] at hq ⊢
    exact ⟨hq.1, hq.2.trans h⟩
  · intro q _ _
    exact mul_nonneg (by unfold wq; positivity) (Mq_nonneg L k q)

/-- **Parity split**: `full(N) = odd(N) + odd(⌊N/2⌋)`. -/
theorem discreteMoment_parity (N L k : ℕ) :
    discreteMoment N L k = oddSum L k N + oddSum L k (N / 2) := by
  set w : ℕ → ℝ := fun q => wq q * Mq L k q with hw
  rw [discreteMoment_eq, ← sum_filter_add_sum_filter_not (Icc 1 N) Odd]
  congr 1
  -- the even moduli
  have h1 : ∑ q ∈ (Icc 1 N).filter (fun q => ¬ Odd q), w q = ∑ m ∈ Icc 1 (N / 2), w (2 * m) := by
    symm
    refine Finset.sum_nbij' (fun m => 2 * m) (fun q => q / 2) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      rw [mem_Icc] at hm
      rw [mem_filter, mem_Icc, Nat.not_odd_iff_even]
      refine ⟨⟨by omega, ?_⟩, even_two_mul m⟩
      have := Nat.mul_div_le N 2
      omega
    · intro q hq
      rw [mem_filter, mem_Icc, Nat.not_odd_iff_even] at hq
      rw [mem_Icc]
      obtain ⟨⟨h1, h2⟩, ⟨r, hr⟩⟩ := hq
      omega
    · intro m _; simp
    · intro q hq
      rw [mem_filter, Nat.not_odd_iff_even] at hq
      exact Nat.two_mul_div_two_of_even hq.2
    · intro m _; rfl
  rw [h1, ← sum_filter_add_sum_filter_not (Icc 1 (N / 2)) Odd]
  have h2 : ∑ m ∈ (Icc 1 (N / 2)).filter (fun m => ¬ Odd m), w (2 * m) = 0 := by
    apply sum_eq_zero
    intro m hm
    rw [mem_filter, Nat.not_odd_iff_even] at hm
    obtain ⟨r, hr⟩ := hm.2
    simp only [w]
    rw [show m = 2 * r by omega, wq_four_mul, zero_mul]
  rw [h2, add_zero]
  unfold oddSum
  apply sum_congr rfl
  intro m hm
  rw [mem_filter] at hm
  simp only [w]
  rw [wq_two_mul hm.2, Mq_two_mul L k hm.2]

lemma fixedRQArithmetic_eq (k : ℕ) (δ X : ℝ) :
    fixedRQArithmetic k δ X = oddSum (Lx k X) k ⌊X ^ ((1 : ℝ) / 4 - δ)⌋₊ := by
  unfold fixedRQArithmetic oddSum Erdos10.GRH.Qset
  apply sum_congr rfl
  intro q _
  rw [wq_eq, Mq, mul_sum]

end FixedRQ

open FixedRQ in
/-- **The odd-denominator arithmetic moment.** -/
theorem tendsto_fixedRQArithmetic {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5000) :
    Tendsto (fixedRQArithmetic k δ) atTop (𝓝 (1 + DeltaK k)) := by
  set Y₁ : ℝ → ℝ := fun X => X ^ ((1 : ℝ) / 4 - δ) with hY₁
  set Y₂ : ℝ → ℝ := fun X => 2 * X ^ ((1 : ℝ) / 4 - δ) with hY₂
  have hk1 : 1 ≤ k := by omega
  have hlow₁ : ∀ᶠ X : ℝ in atTop, X ^ (1 / 5 : ℝ) ≤ Y₁ X := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hlow₂ : ∀ᶠ X : ℝ in atTop, X ^ (1 / 5 : ℝ) ≤ Y₂ X := by
    filter_upwards [hlow₁, eventually_ge_atTop (1 : ℝ)] with X h hX
    have : 0 ≤ Y₁ X := by simp only [hY₁]; positivity
    simp only [hY₂]; simp only [hY₁] at h this; linarith
  have hup₂ : ∀ᶠ X : ℝ in atTop, Y₂ X ≤ 2 * X ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    simp only [hY₂]
    have := Real.rpow_le_rpow_of_exponent_le hX (show (1 : ℝ) / 4 - δ ≤ 1 / 4 by linarith)
    linarith
  have hup₁ : ∀ᶠ X : ℝ in atTop, Y₁ X ≤ 2 * X ^ (1 / 4 : ℝ) := by
    filter_upwards [hup₂, eventually_ge_atTop (1 : ℝ)] with X h hX
    have : 0 ≤ Y₁ X := by simp only [hY₁]; positivity
    simp only [hY₂] at h; simp only [hY₁] at this ⊢; linarith
  have hD₁ := tendsto_discreteMoment_gen Y₁ (Lx k) k hk (uniformTail_fifth Y₁ hlow₁)
    (Lx_tendsto k hk1) (Lx_gap k hk1) (diag_le_Lx k hk1 Y₁ hup₁)
  have hD₂ := tendsto_discreteMoment_gen Y₂ (Lx k) k hk (uniformTail_fifth Y₂ hlow₂)
    (Lx_tendsto k hk1) (Lx_gap k hk1) (diag_le_Lx k hk1 Y₂ hup₂)
  have e : (2 * (1 + DeltaK k)) / 2 = 1 + DeltaK k := by ring
  have hL := hD₁.div_const 2
  have hU := hD₂.div_const 2
  rw [e] at hL hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards with X
    rw [fixedRQArithmetic_eq]
    set N := ⌊Y₁ X⌋₊
    have hp := discreteMoment_parity N (Lx k X) k
    have hm := oddSum_mono (Lx k X) k (Nat.div_le_self N 2)
    show discreteMoment ⌊Y₁ X⌋₊ (Lx k X) k / 2 ≤ _
    linarith
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    rw [fixedRQArithmetic_eq]
    set N := ⌊Y₁ X⌋₊ with hN
    have hp := discreteMoment_parity (2 * N) (Lx k X) k
    rw [Nat.mul_div_cancel_left N (by norm_num)] at hp
    have hm := oddSum_mono (Lx k X) k (show N ≤ 2 * N by omega)
    have h2N : 2 * N ≤ ⌊Y₂ X⌋₊ := by
      apply Nat.le_floor
      have hY0 : 0 ≤ Y₁ X := by simp only [hY₁]; positivity
      have := Nat.floor_le hY0
      push_cast
      simp only [hY₂]; simp only [hY₁] at this ⊢
      linarith
    have hmono := discreteMoment_mono (Lx k X) k h2N
    show _ ≤ discreteMoment ⌊Y₂ X⌋₊ (Lx k X) k / 2
    linarith

end

end Erdos10.Explicit.Signed

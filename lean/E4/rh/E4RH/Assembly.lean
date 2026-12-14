import E4RH.Kernel
import E4RH.ZeroSums

/-!
# Selberg's mean value from RH, the local zero count and the truncated explicit formula

`selberg_of_RH : RiemannHypothesis → LocalZeroCount → TruncatedExplicitFormula →
  SelbergMeanValueK 4`, i.e. `∫_X^{2X} (ψ(x+h) - ψ(x) - h)² dx ≪ h X (log X)^4` for `1 ≤ h ≤ X`.
(Selberg's exponent is `2`; `4` is what this direct double-sum argument gives, and any fixed
exponent suffices for Theorem 6.6, see `E4.growing_rhK`.)
-/

namespace E4RH

open Real Complex Finset MeasureTheory intervalIntegral

noncomputable section

lemma conj_ofReal_cpow (y : ℝ) (hy : 0 < y) (s : ℂ) :
    (starRingEnd ℂ) ((y : ℂ) ^ s) = (y : ℂ) ^ ((starRingEnd ℂ) s) := by
  have harg : (y : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_pos.ne
  rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal]

lemma conj_cc (h x : ℝ) (hx : 0 < x) (hh : 0 ≤ h) (ρ : ℂ) :
    (starRingEnd ℂ) (cc h ρ x) = cc h ((starRingEnd ℂ) ρ) x := by
  unfold cc
  rw [map_div₀, map_sub, conj_ofReal_cpow _ (by linarith), conj_ofReal_cpow _ hx]

lemma WW_le (h X : ℝ) (ρ : ℂ) (hρ : ρ.re = 1 / 2) : WW h X ρ ≤ 12 / (1 + |ρ.im|) := by
  have hn : 0 < ‖ρ‖ := norm_pos_iff.2 (ne_zero_of_re ρ hρ)
  have h1 : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
  have h2 : |ρ.re| ≤ ‖ρ‖ := Complex.abs_re_le_norm ρ
  rw [hρ, abs_of_pos (by norm_num)] at h2
  refine (min_le_right _ _).trans ?_
  rw [div_le_div_iff₀ hn (by positivity)]
  linarith

lemma WW_conj (h X : ℝ) (ρ : ℂ) : WW h X ((starRingEnd ℂ) ρ) = WW h X ρ := by
  unfold WW; rw [Complex.norm_conj]

/-- the zero sums, uniformly: `Σ_{ρ'} m_{ρ'}/(1+|γ - γ'|) ≤ B` for `|γ| ≤ T` -/
lemma inner_bound {A : ℝ} (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (T c : ℝ) (hT : 1 ≤ T) (hc : |c| ≤ T) :
    ∑ ρ ∈ Z (-T) T, mult ρ * (1 / (1 + |ρ.im - c|)) ≤
      2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1)) := by
  have hA0 : 0 ≤ A := by
    have h1 := hA 0
    have h2 : 0 ≤ riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc (0 : ℝ) (0 + 1)) (fun _ => (1 : ℝ)) := by
      rw [zeroes_sum_eq]; apply Finset.sum_nonneg; intro ρ hρ
      simp only [one_mul]; exact_mod_cast order_nonneg ρ (ne_one_of_mem_Z hρ)
    have h3 : 0 < Real.log (|(0 : ℝ)| + 2) := Real.log_pos (by norm_num)
    by_contra hneg; push_neg at hneg
    nlinarith
  have hb := zero_sum_bound hA T c (by linarith) (fun ρ => 1 / (1 + |ρ.im - c|))
    (fun ρ => by positivity) (fun ρ k hk _ => by
      apply one_div_le_one_div_of_le (by positivity); linarith)
  refine hb.trans ?_
  have hN : ((⌊|c| + T⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * T + 1 := by
    push_cast; have := Nat.floor_le (show 0 ≤ |c| + T by positivity); linarith
  have hH := sum_inv_le_log (⌊|c| + T⌋₊ + 1)
  have hH2 : 1 + Real.log ((⌊|c| + T⌋₊ + 1 : ℕ) : ℝ) ≤ 1 + Real.log (2 * T + 1) := by
    gcongr
  have hL : Real.log (2 * |c| + T + 4) ≤ Real.log (3 * T + 4) := by
    apply Real.log_le_log (by positivity); linarith
  have hL0 : 0 ≤ Real.log (2 * |c| + T + 4) := Real.log_nonneg (by linarith [abs_nonneg c])
  have hS0 : 0 ≤ ∑ k ∈ range (⌊|c| + T⌋₊ + 1), 1 / (1 + (k : ℝ)) :=
    Finset.sum_nonneg (fun k _ => by positivity)
  calc 2 * A * Real.log (2 * |c| + T + 4) * ∑ k ∈ range (⌊|c| + T⌋₊ + 1), 1 / (1 + (k : ℝ))
      ≤ 2 * A * Real.log (3 * T + 4) * ∑ k ∈ range (⌊|c| + T⌋₊ + 1), 1 / (1 + (k : ℝ)) := by
        gcongr
    _ ≤ 2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1)) := by
        apply mul_le_mul_of_nonneg_left (hH.trans hH2)
        have : 0 ≤ Real.log (3 * T + 4) := Real.log_nonneg (by linarith)
        positivity

/-- the double sum over pairs of zeros -/
lemma double_sum_bound {A : ℝ} (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (T : ℝ) (hT : 1 ≤ T) :
    ∑ ρ ∈ Z (-T) T, ∑ ρ' ∈ Z (-T) T, mult ρ * mult ρ' *
        ((12 / (1 + |ρ.im|) + 12 / (1 + |ρ'.im|)) / (1 + |ρ.im - ρ'.im|)) ≤
      24 * (2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1))) ^ 2 := by
  set F := Z (-T) T
  set B := 2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1))
  have him : ∀ ρ ∈ F, |ρ.im| ≤ T := fun ρ hρ => by
    have hz := (mem_Z _ _ _).1 hρ; exact abs_le.2 ⟨hz.2.2.1, hz.2.2.2.1⟩
  have hK : ∀ ρ ∈ F, ∑ ρ' ∈ F, mult ρ' * (1 / (1 + |ρ.im - ρ'.im|)) ≤ B := by
    intro ρ hρ
    have := inner_bound hA T ρ.im hT (him ρ hρ)
    calc _ = ∑ ρ' ∈ F, mult ρ' * (1 / (1 + |ρ'.im - ρ.im|)) := by
          apply Finset.sum_congr rfl; intro ρ' _; rw [abs_sub_comm]
      _ ≤ B := this
  have hout : ∑ ρ ∈ F, mult ρ * (12 / (1 + |ρ.im|)) ≤ 12 * B := by
    have := inner_bound hA T 0 hT (by rw [abs_zero]; linarith)
    simp only [sub_zero] at this
    calc _ = 12 * ∑ ρ ∈ F, mult ρ * (1 / (1 + |ρ.im|)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ρ _; ring
      _ ≤ 12 * B := by linarith
  -- split `(a ρ + a ρ') K` into two halves, swap the second
  have e : ∑ ρ ∈ F, ∑ ρ' ∈ F, mult ρ * mult ρ' *
        ((12 / (1 + |ρ.im|) + 12 / (1 + |ρ'.im|)) / (1 + |ρ.im - ρ'.im|)) =
      2 * ∑ ρ ∈ F, mult ρ * (12 / (1 + |ρ.im|)) *
        ∑ ρ' ∈ F, mult ρ' * (1 / (1 + |ρ.im - ρ'.im|)) := by
    have e1 : ∀ ρ ρ' : ℂ, mult ρ * mult ρ' *
        ((12 / (1 + |ρ.im|) + 12 / (1 + |ρ'.im|)) / (1 + |ρ.im - ρ'.im|)) =
        mult ρ * (12 / (1 + |ρ.im|)) * (mult ρ' * (1 / (1 + |ρ.im - ρ'.im|))) +
        mult ρ' * (12 / (1 + |ρ'.im|)) * (mult ρ * (1 / (1 + |ρ'.im - ρ.im|))) := by
      intro ρ ρ'; rw [abs_sub_comm ρ'.im]; field_simp
    simp_rw [e1, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun ρ ρ' => mult ρ' * (12 / (1 + |ρ'.im|)) *
      (mult ρ * (1 / (1 + |ρ'.im - ρ.im|))))]
    simp_rw [← Finset.mul_sum]
    ring
  rw [e]
  have hnn : ∀ ρ ∈ F, 0 ≤ mult ρ * (12 / (1 + |ρ.im|)) := fun ρ hρ =>
    mul_nonneg (mult_nonneg_of_mem hρ) (by positivity)
  calc 2 * ∑ ρ ∈ F, mult ρ * (12 / (1 + |ρ.im|)) * ∑ ρ' ∈ F, mult ρ' * (1 / (1 + |ρ.im - ρ'.im|))
      ≤ 2 * ∑ ρ ∈ F, mult ρ * (12 / (1 + |ρ.im|)) * B := by
        gcongr with ρ hρ
        · exact hnn ρ hρ
        · exact hK ρ hρ
    _ = 2 * (∑ ρ ∈ F, mult ρ * (12 / (1 + |ρ.im|))) * B := by rw [mul_assoc, Finset.sum_mul]
    _ ≤ 2 * (12 * B) * B := by
        have hB0 : 0 ≤ B := by
          have := A_nonneg hA
          have : 0 ≤ Real.log (3 * T + 4) := Real.log_nonneg (by linarith)
          have : 0 ≤ Real.log (2 * T + 1) := Real.log_nonneg (by linarith)
          positivity
        gcongr
    _ = 24 * B ^ 2 := by ring

/-- the zero sum in the explicit formula, differenced: `S(x) = Σ_ρ m_ρ ((x+h)^ρ - x^ρ)/ρ` -/
def SS (h T x : ℝ) : ℂ := ∑ ρ ∈ Z (-T) T, cc h ρ x * (riemannZeta.order ρ : ℂ)

lemma contAt_cc (h x : ℝ) (hh : 0 ≤ h) (hx : 0 < x) (ρ : ℂ) : ContinuousAt (cc h ρ) x := by
  unfold cc
  exact ((contAt_cpow_add ρ h x (by linarith)).sub (contAt_cpow ρ x hx)).div_const ρ

lemma contOn_cc (h X : ℝ) (hh : 0 ≤ h) (hX : 0 < X) (ρ : ℂ) :
    ContinuousOn (cc h ρ) (Set.uIcc X (2 * X)) := by
  intro x hx
  rw [Set.uIcc_of_le (by linarith)] at hx
  exact (contAt_cc h x hh (by linarith [hx.1]) ρ).continuousWithinAt

lemma norm_order (ρ : ℂ) (hρ : ρ ≠ 1) : ‖(riemannZeta.order ρ : ℂ)‖ = mult ρ := by
  rw [Complex.norm_intCast]; unfold mult
  rw [abs_of_nonneg (by exact_mod_cast order_nonneg ρ hρ)]

/-- **the mean square of the zero sum** -/
theorem mean_square_SS (hRH : RiemannHypothesis) {A : ℝ} (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (X h T : ℝ) (hX : 1 ≤ X) (hh : 0 < h) (hhX : h ≤ X) (hT : 1 ≤ T) :
    ∫ x in X..2 * X, ‖SS h T x‖ ^ 2 ≤
      14 * h * X * (24 * (2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1))) ^ 2) := by
  have hX0 : 0 < X := by linarith
  set F := Z (-T) T
  set m : ℂ → ℂ := fun ρ => (riemannZeta.order ρ : ℂ)
  have hre : ∀ ρ ∈ F, ρ.re = 1 / 2 := fun ρ hρ => re_of_RH hRH hρ
  -- pointwise expansion of `‖S‖²`
  have hpt : ∀ x ∈ Set.uIcc X (2 * X), ((‖SS h T x‖ ^ 2 : ℝ) : ℂ) =
      ∑ ρ ∈ F, ∑ ρ' ∈ F, (m ρ * m ρ') * (cc h ρ x * cc h ((starRingEnd ℂ) ρ') x) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold SS
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro ρ _
    apply Finset.sum_congr rfl; intro ρ' _
    rw [map_mul, conj_cc h x hx0 hh.le, map_intCast]
    ring
  have hint : (((∫ x in X..2 * X, ‖SS h T x‖ ^ 2) : ℝ) : ℂ) =
      ∑ ρ ∈ F, ∑ ρ' ∈ F, (m ρ * m ρ') * ∫ x in X..2 * X, cc h ρ x * cc h ((starRingEnd ℂ) ρ') x := by
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_congr hpt]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl; intro ρ _
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl; intro ρ' _
        rw [intervalIntegral.integral_const_mul]
      · intro ρ' _
        apply ContinuousOn.intervalIntegrable
        exact continuousOn_const.mul ((contOn_cc h X hh.le hX0 ρ).mul (contOn_cc h X hh.le hX0 _))
    · intro ρ _
      apply ContinuousOn.intervalIntegrable
      apply continuousOn_finsetSum; intro ρ' _
      exact continuousOn_const.mul ((contOn_cc h X hh.le hX0 ρ).mul (contOn_cc h X hh.le hX0 _))
  have hnn : 0 ≤ ∫ x in X..2 * X, ‖SS h T x‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => by positivity)
  have hle : ∫ x in X..2 * X, ‖SS h T x‖ ^ 2 ≤
      ‖∑ ρ ∈ F, ∑ ρ' ∈ F, (m ρ * m ρ') * ∫ x in X..2 * X, cc h ρ x * cc h ((starRingEnd ℂ) ρ') x‖ := by
    rw [← hint, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  refine hle.trans ?_
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ ρ ∈ F, ∀ ρ' ∈ F,
      ‖(m ρ * m ρ') * ∫ x in X..2 * X, cc h ρ x * cc h ((starRingEnd ℂ) ρ') x‖ ≤
        14 * h * X * (mult ρ * mult ρ' *
          ((12 / (1 + |ρ.im|) + 12 / (1 + |ρ'.im|)) / (1 + |ρ.im - ρ'.im|))) := by
    intro ρ hρ ρ' hρ'
    have hρc : ((starRingEnd ℂ) ρ').re = 1 / 2 := by rw [Complex.conj_re]; exact hre ρ' hρ'
    have hk := kernel_bound ρ ((starRingEnd ℂ) ρ') (hre ρ hρ) hρc X h hX hh hhX
    rw [WW_conj] at hk
    have him : (ρ + (starRingEnd ℂ) ρ').im = ρ.im - ρ'.im := by simp [sub_eq_add_neg]
    rw [him] at hk
    rw [norm_mul, norm_mul, norm_order ρ (ne_one_of_mem_Z hρ), norm_order ρ' (ne_one_of_mem_Z hρ')]
    have hm0 := mult_nonneg_of_mem hρ
    have hm0' := mult_nonneg_of_mem hρ'
    have hW : WW h X ρ + WW h X ρ' ≤ 12 / (1 + |ρ.im|) + 12 / (1 + |ρ'.im|) :=
      add_le_add (WW_le h X ρ (hre ρ hρ)) (WW_le h X ρ' (hre ρ' hρ'))
    have hd : 0 < 1 + |ρ.im - ρ'.im| := by positivity
    calc mult ρ * mult ρ' * ‖∫ x in X..2 * X, cc h ρ x * cc h ((starRingEnd ℂ) ρ') x‖
        ≤ mult ρ * mult ρ' * (14 * h * X * (WW h X ρ + WW h X ρ') / (1 + |ρ.im - ρ'.im|)) :=
          mul_le_mul_of_nonneg_left hk (mul_nonneg hm0 hm0')
      _ ≤ mult ρ * mult ρ' * (14 * h * X * (12 / (1 + |ρ.im|) + 12 / (1 + |ρ'.im|)) /
            (1 + |ρ.im - ρ'.im|)) := by gcongr
      _ = _ := by ring
  calc ∑ ρ ∈ F, ‖∑ ρ' ∈ F, (m ρ * m ρ') * ∫ x in X..2 * X, cc h ρ x * cc h ((starRingEnd ℂ) ρ') x‖
      ≤ ∑ ρ ∈ F, ∑ ρ' ∈ F, 14 * h * X * (mult ρ * mult ρ' *
          ((12 / (1 + |ρ.im|) + 12 / (1 + |ρ'.im|)) / (1 + |ρ.im - ρ'.im|))) := by
        apply Finset.sum_le_sum; intro ρ hρ
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ρ' hρ' => hterm ρ hρ ρ' hρ'))
    _ = 14 * h * X * ∑ ρ ∈ F, ∑ ρ' ∈ F, mult ρ * mult ρ' *
          ((12 / (1 + |ρ.im|) + 12 / (1 + |ρ'.im|)) / (1 + |ρ.im - ρ'.im|)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ρ _; rw [Finset.mul_sum]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (double_sum_bound hA T hT) (by positivity)

/-- elementary logarithm bounds for `X ≥ 4`, `T = X³` -/
lemma log_bounds (X : ℝ) (hX : 4 ≤ X) :
    1 ≤ Real.log X ∧ Real.log (3 * X ^ 3 + 4) ≤ 4 * Real.log X ∧
    1 + Real.log (2 * X ^ 3 + 1) ≤ 5 * Real.log X ∧ Real.log (3 * X ^ 4) ≤ 5 * Real.log X ∧
    Real.log (3 * X) ≤ 2 * Real.log X ∧ Real.log X ≤ X := by
  have hX0 : 0 < X := by linarith
  have hlog4 : 1 ≤ Real.log X := by
    have : Real.exp 1 ≤ X := by
      have := Real.exp_one_lt_d9; linarith
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  have hpow : ∀ (a : ℝ) (k : ℕ), 0 < a → a ≤ X ^ k → Real.log a ≤ k * Real.log X := by
    intro a k ha hak
    rw [← Real.log_pow]; exact Real.log_le_log ha hak
  have hx3 : (64 : ℝ) ≤ X ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hX 3; norm_num at this; linarith
  have h4 : 4 * X ^ 3 ≤ X ^ 4 := by
    have e : X ^ 4 = X * X ^ 3 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hX (by positivity)
  refine ⟨hlog4, ?_, ?_, ?_, ?_, ?_⟩
  · have := hpow (3 * X ^ 3 + 4) 4 (by positivity) (by linarith)
    push_cast at this; linarith
  · have := hpow (2 * X ^ 3 + 1) 4 (by positivity) (by linarith)
    push_cast at this; linarith
  · have := hpow (3 * X ^ 4) 5 (by positivity) (by nlinarith [pow_pos hX0 4])
    push_cast at this; linarith
  · have := hpow (3 * X) 2 (by positivity) (by nlinarith)
    push_cast at this; linarith
  · have := Real.log_le_sub_one_of_pos hX0; linarith

/-- **Selberg's mean value (with `(log X)^4`) from RH, the local zero count and the truncated
explicit formula.** -/
theorem selberg_of_RH (hRH : RiemannHypothesis) (hZ : LocalZeroCount)
    (hE : TruncatedExplicitFormula) : E4.SelbergMeanValueK 4 := by
  obtain ⟨A, hA⟩ := hZ
  obtain ⟨C, hC⟩ := hE
  have hA0 := A_nonneg hA
  refine ⟨2 * (14 * 24 * (40 * A) ^ 2) + 8 * (77 * |C|) ^ 2, 4, fun X h hX hh hhX => ?_⟩
  have hX0 : 0 < X := by linarith
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6⟩ := log_bounds X hX
  set T := X ^ 3 with hTdef
  have hT1 : 1 ≤ T := by rw [hTdef]; nlinarith [pow_pos hX0 2]
  have hT2 : 2 ≤ T := by rw [hTdef]; nlinarith [pow_pos hX0 2]
  set L := Real.log X
  -- zero-sum part
  have hS := mean_square_SS hRH hA X h T (by linarith) (by linarith) hhX hT1
  have hB : 2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1)) ≤ 40 * A * L ^ 2 := by
    have h1 : 0 ≤ Real.log (3 * T + 4) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ 1 + Real.log (2 * T + 1) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * T + 1 by linarith); linarith
    calc 2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1))
        ≤ 2 * A * (4 * L) * (5 * L) := by
          gcongr <;> assumption
      _ = 40 * A * L ^ 2 := by ring
  have hB0 : 0 ≤ 2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1)) := by
    have h1 : 0 ≤ Real.log (3 * T + 4) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ 1 + Real.log (2 * T + 1) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * T + 1 by linarith); linarith
    positivity
  have hS' : ∫ x in X..2 * X, ‖SS h T x‖ ^ 2 ≤ 14 * 24 * (40 * A) ^ 2 * h * X * L ^ 4 := by
    refine hS.trans ?_
    have := pow_le_pow_left₀ hB0 hB 2
    calc 14 * h * X * (24 * (2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1))) ^ 2)
        ≤ 14 * h * X * (24 * (40 * A * L ^ 2) ^ 2) := by gcongr
      _ = 14 * 24 * (40 * A) ^ 2 * h * X * L ^ 4 := by ring
  -- explicit-formula part
  set D : ℝ → ℂ := fun y => ((Chebyshev.psi y : ℝ) : ℂ) - y +
    ∑ ρ ∈ Z (-T) T, (y : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ) with hD
  set E := 77 * |C| * L with hEdef
  have hDb : ∀ y ∈ Set.Icc X (3 * X), ‖D y‖ ≤ E := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have h := hC y T (by linarith [hy.1]) hT2
    rw [zeroes_sum_eq] at h
    have hu0 : 0 ≤ y * Real.log (y * T) ^ 2 / T + Real.log y := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ y by linarith [hy.1]); positivity
    have h1 : y * Real.log (y * T) ^ 2 / T ≤ 75 := by
      have hlogyT0 : 0 ≤ Real.log (y * T) := Real.log_nonneg (by nlinarith [hy.1])
      have hlogyT : Real.log (y * T) ≤ 5 * L := by
        refine le_trans ?_ hl4
        apply Real.log_le_log (by positivity)
        rw [hTdef]; nlinarith [hy.2, pow_pos hX0 3]
      rw [div_le_iff₀ (by positivity)]
      have hL0 : 0 ≤ L := by linarith
      have hsq : Real.log (y * T) ^ 2 ≤ 25 * L ^ 2 := by nlinarith
      have hLX : L ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hL0 hl6 2
      calc y * Real.log (y * T) ^ 2 ≤ 3 * X * (25 * L ^ 2) := by
            apply mul_le_mul hy.2 hsq (by positivity) (by positivity)
        _ ≤ 3 * X * (25 * X ^ 2) := by gcongr
        _ = 75 * T := by rw [hTdef]; ring
    have h2 : Real.log y ≤ 2 * L := le_trans (Real.log_le_log hy0 hy.2) hl5
    calc ‖D y‖ ≤ C * (y * Real.log (y * T) ^ 2 / T + Real.log y) := h
      _ ≤ |C| * (y * Real.log (y * T) ^ 2 / T + Real.log y) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hu0
      _ ≤ |C| * (75 + 2 * L) := by gcongr <;> linarith
      _ ≤ |C| * (77 * L) := by gcongr <;> linarith
      _ = E := by rw [hEdef]; ring
  -- the decomposition `ψ(x+h) - ψ(x) - h = D(x+h) - D(x) - S(x)`
  have hdec : ∀ x : ℝ, (((Chebyshev.psi (x + h) - Chebyshev.psi x - h : ℝ)) : ℂ) =
      D (x + h) - D x - SS h T x := by
    intro x
    simp only [hD, SS, cc]
    have key : ∑ ρ ∈ Z (-T) T, ((x + h : ℝ) : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ) -
        ∑ ρ ∈ Z (-T) T, (x : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ) =
        ∑ ρ ∈ Z (-T) T, (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ * (riemannZeta.order ρ : ℂ) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ρ _; ring
    have e := Complex.ofReal_add x h
    rw [Complex.ofReal_sub, Complex.ofReal_sub]
    linear_combination e - key
  -- pointwise bound
  have hE0 : 0 ≤ E := by
    have : 0 ≤ L := by linarith
    rw [hEdef]; positivity
  have hpt : ∀ x ∈ Set.Icc X (2 * X), (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2 ≤
      2 * ‖SS h T x‖ ^ 2 + 8 * E ^ 2 := by
    intro x hx
    have h1 : |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ ‖SS h T x‖ + 2 * E := by
      have hn : |Chebyshev.psi (x + h) - Chebyshev.psi x - h| =
          ‖(((Chebyshev.psi (x + h) - Chebyshev.psi x - h : ℝ)) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hn, hdec x]
      have hDa := hDb (x + h) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hDb' := hDb x ⟨hx.1, by linarith [hx.2]⟩
      calc ‖D (x + h) - D x - SS h T x‖ ≤ ‖D (x + h)‖ + ‖D x‖ + ‖SS h T x‖ := by
            refine (norm_sub_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
        _ ≤ E + E + ‖SS h T x‖ := by gcongr
        _ = ‖SS h T x‖ + 2 * E := by ring
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    nlinarith [sq_nonneg (‖SS h T x‖ - 2 * E)]
  have hXX : X ≤ 2 * X := by linarith
  have hcont : ContinuousOn (fun x => 2 * ‖SS h T x‖ ^ 2 + 8 * E ^ 2) (Set.uIcc X (2 * X)) := by
    have : ContinuousOn (SS h T) (Set.uIcc X (2 * X)) := by
      unfold SS
      apply continuousOn_finsetSum; intro ρ _
      exact (contOn_cc h X (by linarith) hX0 ρ).mul continuousOn_const
    exact (continuousOn_const.mul (this.norm.pow 2)).add continuousOn_const
  have hf : IntervalIntegrable (fun x => (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2)
      volume X (2 * X) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hXX]
    exact E4.integrableOn_sq_psi h (by linarith) X (2 * X) hX0.le
  have hg := hcont.intervalIntegrable (μ := volume)
  have hmono := intervalIntegral.integral_mono_on hXX hf hg hpt
  have hSint : IntervalIntegrable (fun x => ‖SS h T x‖ ^ 2) volume X (2 * X) := by
    apply ContinuousOn.intervalIntegrable
    have : ContinuousOn (SS h T) (Set.uIcc X (2 * X)) := by
      unfold SS
      apply continuousOn_finsetSum; intro ρ _
      exact (contOn_cc h X (by linarith) hX0 ρ).mul continuousOn_const
    exact this.norm.pow 2
  have hgint : ∫ x in X..2 * X, (2 * ‖SS h T x‖ ^ 2 + 8 * E ^ 2) =
      2 * (∫ x in X..2 * X, ‖SS h T x‖ ^ 2) + 8 * E ^ 2 * X := by
    rw [intervalIntegral.integral_add (hSint.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  rw [hgint] at hmono
  refine hmono.trans ?_
  have hL0 : 0 ≤ L := by linarith
  have hL24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hl1 (by norm_num)
  have hE2 : E ^ 2 = (77 * |C|) ^ 2 * L ^ 2 := by rw [hEdef]; ring
  rw [hE2]
  have hK0 : 0 ≤ 14 * 24 * (40 * A) ^ 2 := by positivity
  calc 2 * (∫ x in X..2 * X, ‖SS h T x‖ ^ 2) + 8 * ((77 * |C|) ^ 2 * L ^ 2) * X
      ≤ 2 * (14 * 24 * (40 * A) ^ 2 * h * X * L ^ 4) + 8 * ((77 * |C|) ^ 2 * L ^ 4) * (h * X) := by
        have t1 : 2 * (∫ x in X..2 * X, ‖SS h T x‖ ^ 2) ≤
            2 * (14 * 24 * (40 * A) ^ 2 * h * X * L ^ 4) := by linarith [hS']
        have hXh : X ≤ h * X := by nlinarith
        have t3 : L ^ 2 * X ≤ L ^ 4 * (h * X) :=
          mul_le_mul hL24 hXh hX0.le (by positivity)
        have t2 : 8 * ((77 * |C|) ^ 2 * L ^ 2) * X ≤ 8 * ((77 * |C|) ^ 2 * L ^ 4) * (h * X) := by
          have hc : 0 ≤ 8 * (77 * |C|) ^ 2 := by positivity
          have := mul_le_mul_of_nonneg_left t3 hc
          linarith
        linarith
    _ = (2 * (14 * 24 * (40 * A) ^ 2) + 8 * (77 * |C|) ^ 2) * h * X * L ^ 4 := by ring

end

end E4RH

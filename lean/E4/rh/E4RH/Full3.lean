import E4RH.Full
import E4.GapsMV3
import E4.FewZeros
import E4.NumericsBase

/-!
# Selberg's mean value with `(log X)^3` under RH

Split the zero sum at `|γ| = X/h`. Low zeros: the kernel bound with `W ≤ h/X` gives
`h²/(1+|γ-γ'|)`, against `Σ_{|γ|≤X/h} m_ρ ≪ (X/h) log T`. High zeros: `S_hi(x) = F(x+h) - F(x)` with
`F(y) = Σ m_ρ y^ρ/ρ`, and `∫_X^{3X} |F|² ≪ X² Σ m m'/(|ρ||ρ'|(1+|γ-γ'|))`, against
`Σ_{|γ|>X/h} m_ρ/|ρ|² ≪ (h/X) log T`. Both use the row sum `Σ_{ρ'} m'/(1+|γ-γ'|) ≪ log² T`.
-/

namespace E4RH

open Complex Real Finset

noncomputable section

theorem zero_sum_bound_gen {A : ℝ} (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (T c : ℝ) (hT : 0 ≤ T) (g : ℂ → ℝ) (G : ℕ → ℝ) (hG0 : ∀ k, 0 ≤ G k)
    (hg0 : ∀ ρ, 0 ≤ g ρ) (hg : ∀ ρ (k : ℕ), (k : ℝ) ≤ |ρ.im - c| → |ρ.im - c| < k + 1 →
      g ρ ≤ G k) :
    ∑ ρ ∈ Z (-T) T, mult ρ * g ρ ≤
      2 * A * Real.log (2 * |c| + T + 4) * ∑ k ∈ range (⌊|c| + T⌋₊ + 1), G k := by
  set N := ⌊|c| + T⌋₊ + 1 with hN
  set F := Z (-T) T
  have hlog0 : 0 ≤ Real.log (2 * |c| + T + 4) := Real.log_nonneg (by linarith [abs_nonneg c])
  -- fibers by `k = ⌊|Im ρ - c|⌋₊`
  let φ : ℂ → ℕ := fun ρ => ⌊|ρ.im - c|⌋₊
  have hmaps : ∀ ρ ∈ F, φ ρ ∈ range N := by
    intro ρ hρ
    rw [mem_range, hN, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    have hz := (mem_Z _ _ _).1 hρ
    have him : |ρ.im| ≤ T := abs_le.2 ⟨hz.2.2.1, hz.2.2.2.1⟩
    have h1 : |ρ.im - c| ≤ |ρ.im| + |c| := by
      have := abs_add_le ρ.im (-c); rwa [abs_neg, ← sub_eq_add_neg] at this
    linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  -- one fiber
  set Fk := F.filter (fun ρ => φ ρ = k)
  have hA0 : 0 ≤ A := by
    have h1 := hA 0
    have h2 : 0 ≤ riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc (0 : ℝ) (0 + 1)) (fun _ => (1 : ℝ)) := by
      rw [zeroes_sum_eq]; apply Finset.sum_nonneg; intro ρ hρ
      simp only [one_mul]; exact_mod_cast order_nonneg ρ (ne_one_of_mem_Z hρ)
    have h3 : 0 < Real.log (|(0 : ℝ)| + 2) := Real.log_pos (by norm_num)
    by_contra hneg; push_neg at hneg
    nlinarith
  have hbound : ∀ ρ ∈ Fk, mult ρ * g ρ ≤ mult ρ * G k := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    apply mul_le_mul_of_nonneg_left _ (mult_nonneg_of_mem hρ.1)
    have hk := hρ.2
    have h0 : 0 ≤ |ρ.im - c| := abs_nonneg _
    apply hg ρ k
    · rw [← hk]; exact Nat.floor_le h0
    · rw [← hk]; exact Nat.lt_floor_add_one _
  calc ∑ ρ ∈ Fk, mult ρ * g ρ ≤ ∑ ρ ∈ Fk, mult ρ * G k := Finset.sum_le_sum hbound
    _ = (∑ ρ ∈ Fk, mult ρ) * G k := by rw [Finset.sum_mul]
    _ ≤ (2 * A * Real.log (2 * |c| + T + 4)) * G k := by
        apply mul_le_mul_of_nonneg_right _ (hG0 k)
        -- split by the sign of `Im ρ - c`
        rw [← Finset.sum_filter_add_sum_filter_not Fk (fun ρ => c ≤ ρ.im)]
        have hup : ∑ ρ ∈ Fk.filter (fun ρ => c ≤ ρ.im), mult ρ ≤ A * Real.log (2 * |c| + T + 4) := by
          by_cases hkT : (k : ℝ) ≤ |c| + T
          · refine (sum_mult_le_log hA (c + k) _ ?_).trans ?_
            · intro ρ hρ
              simp only [Fk, Finset.mem_filter] at hρ
              obtain ⟨⟨hρF, hk⟩, hc⟩ := hρ
              have hz := (mem_Z _ _ _).1 hρF
              have h0 : 0 ≤ ρ.im - c := by linarith
              have e1 : (k : ℝ) ≤ ρ.im - c := by
                rw [← hk, ← abs_of_nonneg h0]; exact Nat.floor_le (abs_nonneg _)
              have e2 : ρ.im - c < k + 1 := by
                rw [← hk, ← abs_of_nonneg h0]; exact Nat.lt_floor_add_one _
              rw [mem_Z]; refine ⟨hz.1, hz.2.1, by linarith, by linarith, hz.2.2.2.2⟩
            · apply mul_le_mul_of_nonneg_left _ hA0
              apply Real.log_le_log (by positivity)
              have : |c + k| ≤ |c| + k := by
                refine (abs_add_le _ _).trans ?_; rw [Nat.abs_cast]
              linarith
          · -- empty fiber
            have : Fk.filter (fun ρ => c ≤ ρ.im) = ∅ := by
              apply Finset.filter_false_of_mem
              intro ρ hρ hc
              simp only [Fk, Finset.mem_filter] at hρ
              obtain ⟨hρF, hk⟩ := hρ
              have hz := (mem_Z _ _ _).1 hρF
              have e1 : (k : ℝ) ≤ |ρ.im - c| := by rw [← hk]; exact Nat.floor_le (abs_nonneg _)
              have : |ρ.im - c| ≤ |c| + T := by
                rw [abs_le]; constructor <;> linarith [abs_nonneg c, le_abs_self c, neg_abs_le c]
              linarith
            rw [this, Finset.sum_empty]; positivity
        have hdown : ∑ ρ ∈ Fk.filter (fun ρ => ¬ c ≤ ρ.im), mult ρ ≤ A * Real.log (2 * |c| + T + 4) := by
          by_cases hkT : (k : ℝ) ≤ |c| + T
          · refine (sum_mult_le_log hA (c - k - 1) _ ?_).trans ?_
            · intro ρ hρ
              simp only [Fk, Finset.mem_filter] at hρ
              obtain ⟨⟨hρF, hk⟩, hc⟩ := hρ
              push_neg at hc
              have hz := (mem_Z _ _ _).1 hρF
              have h0 : ρ.im - c < 0 := by linarith
              have hk' : ⌊|ρ.im - c|⌋₊ = k := hk
              have e1 : (k : ℝ) ≤ c - ρ.im := by
                have := Nat.floor_le (abs_nonneg (ρ.im - c))
                rw [hk', abs_of_neg h0] at this; linarith
              have e2 : c - ρ.im < k + 1 := by
                have := Nat.lt_floor_add_one |ρ.im - c|
                rw [hk', abs_of_neg h0] at this; linarith
              rw [mem_Z]; refine ⟨hz.1, hz.2.1, by linarith, by linarith, hz.2.2.2.2⟩
            · apply mul_le_mul_of_nonneg_left _ hA0
              apply Real.log_le_log (by positivity)
              have : |c - k - 1| ≤ |c| + k + 1 := by
                rw [show c - k - 1 = c + (-(k + 1 : ℝ)) by ring]
                refine (abs_add_le _ _).trans ?_
                rw [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)]; linarith
              linarith
          · have : Fk.filter (fun ρ => ¬ c ≤ ρ.im) = ∅ := by
              apply Finset.filter_false_of_mem
              intro ρ hρ _
              simp only [Fk, Finset.mem_filter] at hρ
              obtain ⟨hρF, hk⟩ := hρ
              have hz := (mem_Z _ _ _).1 hρF
              have e1 : (k : ℝ) ≤ |ρ.im - c| := by rw [← hk]; exact Nat.floor_le (abs_nonneg _)
              have : |ρ.im - c| ≤ |c| + T := by
                rw [abs_le]; constructor <;> linarith [abs_nonneg c, le_abs_self c, neg_abs_le c]
              linarith
            rw [this, Finset.sum_empty]; positivity
        linarith


/-- low zeros: `Σ_{|γ| ≤ U} m_ρ ≤ 2A log(T+4) (U+1)` -/
lemma low_count {A : ℝ} (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (T U : ℝ) (hT : 0 ≤ T) (hU : 0 ≤ U) :
    ∑ ρ ∈ Z (-T) T, mult ρ * (if |ρ.im| ≤ U then (1 : ℝ) else 0) ≤
      2 * A * Real.log (T + 4) * (U + 1) := by
  have hA0 := A_nonneg hA
  have hb := zero_sum_bound_gen hA T 0 hT (fun ρ => if |ρ.im| ≤ U then (1 : ℝ) else 0)
    (fun k => if (k : ℝ) ≤ U then (1 : ℝ) else 0) (fun k => by split_ifs <;> norm_num)
    (fun ρ => by split_ifs <;> norm_num) (fun ρ k hk _ => by
      simp only [sub_zero] at hk
      split_ifs with h1 h2
      · norm_num
      · exact absurd (hk.trans h1) h2
      · norm_num
      · norm_num)
  simp only [abs_zero, mul_zero, zero_add] at hb
  refine hb.trans ?_
  have hlog : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub : (range (⌊T⌋₊ + 1)).filter (fun k : ℕ => (k : ℝ) ≤ U) ⊆ range (⌊U⌋₊ + 1) := by
    intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    have := Nat.le_floor hk.2; omega
  have := card_le_card hsub
  rw [card_range] at this
  have h2 : ((((range (⌊T⌋₊ + 1)).filter (fun k : ℕ => (k : ℝ) ≤ U)).card : ℕ) : ℝ) ≤
      ((⌊U⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at h2
  have := Nat.floor_le hU
  linarith

/-- high zeros: `Σ_{|γ| > U} m_ρ/|ρ|² ≤ 2A log(T+4) · 4/U` (`U ≥ 2`) -/
lemma hi_count {A : ℝ} (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (T U : ℝ) (hT : 0 ≤ T) (hU : 2 ≤ U) :
    ∑ ρ ∈ Z (-T) T, mult ρ * (if U < |ρ.im| then 1 / ‖ρ‖ ^ 2 else 0) ≤
      2 * A * Real.log (T + 4) * (4 / U) := by
  have hA0 := A_nonneg hA
  set m := ⌊U⌋₊ - 1 with hm
  have hU1 : (1 : ℕ) ≤ ⌊U⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hb := zero_sum_bound_gen hA T 0 hT (fun ρ => if U < |ρ.im| then 1 / ‖ρ‖ ^ 2 else 0)
    (fun k => if m < k then 1 / (k : ℝ) ^ 2 else 0) (fun k => by split_ifs <;> positivity)
    (fun ρ => by split_ifs <;> positivity) (fun ρ k hk1 hk2 => by
      simp only [sub_zero] at hk1 hk2
      split_ifs with h1 h2
      · have hk0 : (0 : ℝ) < k := by
          have : (m : ℝ) < k := by exact_mod_cast h2
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
          linarith
        have hn : (k : ℝ) ≤ ‖ρ‖ := hk1.trans (Complex.abs_im_le_norm ρ)
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_left₀ hk0.le hn 2
      · exfalso
        push Not at h2
        have : ⌊U⌋₊ ≤ k := by
          have : U < k + 1 := by linarith
          have := Nat.floor_lt' (show k + 1 ≠ 0 by omega) |>.2 (by push_cast; exact this)
          omega
        omega
      · positivity
      · norm_num)
  simp only [abs_zero, mul_zero, zero_add] at hb
  refine hb.trans ?_
  have hlog : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.sum_filter]
  have hsub : (range (⌊T⌋₊ + 1)).filter (fun k : ℕ => m < k) ⊆ Ioo m (⌊T⌋₊ + 1) := by
    intro k hk; simp only [mem_filter, mem_range] at hk; simp only [mem_Ioo]; omega
  calc ∑ k ∈ (range (⌊T⌋₊ + 1)).filter (fun k : ℕ => m < k), 1 / (k : ℝ) ^ 2
      ≤ ∑ k ∈ Ioo m (⌊T⌋₊ + 1), 1 / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
    _ = ∑ k ∈ Ioo m (⌊T⌋₊ + 1), ((k : ℝ) ^ 2)⁻¹ := by simp only [one_div]
    _ ≤ 2 / (m + 1) := sum_Ioo_inv_sq_le m (⌊T⌋₊ + 1)
    _ ≤ 4 / U := by
        have hm1 : ((m : ℕ) : ℝ) + 1 = (⌊U⌋₊ : ℝ) := by rw [hm]; push_cast [Nat.cast_sub hU1]; ring
        rw [hm1, div_le_div_iff₀ (by exact_mod_cast hU1) (by linarith)]
        have := Nat.lt_floor_add_one U
        linarith

open MeasureTheory intervalIntegral in
/-- `∫ ‖Σ_ρ u_ρ c_ρ‖² ≤ Σ_{ρ,ρ'} ‖c_ρ‖ ‖c_ρ'‖ ‖∫ u_ρ conj(u_ρ')‖` -/
lemma int_norm_sq_le (F' : Finset ℂ) (c : ℂ → ℂ) (u : ℂ → ℝ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hu : ∀ ρ ∈ F', ContinuousOn (u ρ) (Set.uIcc a b)) :
    ∫ x in a..b, ‖∑ ρ ∈ F', u ρ x * c ρ‖ ^ 2 ≤
      ∑ ρ ∈ F', ∑ ρ' ∈ F', ‖c ρ‖ * ‖c ρ'‖ * ‖∫ x in a..b, u ρ x * (starRingEnd ℂ) (u ρ' x)‖ := by
  have hpt : ∀ x, ((‖∑ ρ ∈ F', u ρ x * c ρ‖ ^ 2 : ℝ) : ℂ) =
      ∑ ρ ∈ F', ∑ ρ' ∈ F', (c ρ * (starRingEnd ℂ) (c ρ')) * (u ρ x * (starRingEnd ℂ) (u ρ' x)) := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro ρ _
    apply Finset.sum_congr rfl; intro ρ' _
    rw [map_mul]; ring
  have hcj : ∀ ρ' ∈ F', ContinuousOn (fun x => (starRingEnd ℂ) (u ρ' x)) (Set.uIcc a b) :=
    fun ρ' hρ' => Complex.continuous_conj.comp_continuousOn (hu ρ' hρ')
  have hint : (((∫ x in a..b, ‖∑ ρ ∈ F', u ρ x * c ρ‖ ^ 2) : ℝ) : ℂ) =
      ∑ ρ ∈ F', ∑ ρ' ∈ F', (c ρ * (starRingEnd ℂ) (c ρ')) *
        ∫ x in a..b, u ρ x * (starRingEnd ℂ) (u ρ' x) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl; intro ρ hρ
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl; intro ρ' _
        rw [intervalIntegral.integral_const_mul]
      · intro ρ' hρ'
        exact (continuousOn_const.mul ((hu ρ hρ).mul (hcj ρ' hρ'))).intervalIntegrable
    · intro ρ hρ
      apply ContinuousOn.intervalIntegrable
      apply continuousOn_finsetSum; intro ρ' hρ'
      exact continuousOn_const.mul ((hu ρ hρ).mul (hcj ρ' hρ'))
  have hnn : 0 ≤ ∫ x in a..b, ‖∑ ρ ∈ F', u ρ x * c ρ‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun x _ => by positivity)
  have hle : ∫ x in a..b, ‖∑ ρ ∈ F', u ρ x * c ρ‖ ^ 2 ≤
      ‖∑ ρ ∈ F', ∑ ρ' ∈ F', (c ρ * (starRingEnd ℂ) (c ρ')) *
        ∫ x in a..b, u ρ x * (starRingEnd ℂ) (u ρ' x)‖ := by
    rw [← hint, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  refine hle.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun ρ _ => ?_)))
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun ρ' _ => ?_)))
  rw [norm_mul, norm_mul, Complex.norm_conj]

/-- the symmetric double sum with a product weight: `Σ_{ρ,ρ'} m m' a_ρ' K ≤ Σ_ρ m a_ρ (row sum)` -/
lemma double_sum_sym (F' : Finset ℂ) (m a : ℂ → ℝ) (K : ℂ → ℂ → ℝ) (hm : ∀ ρ ∈ F', 0 ≤ m ρ)
    (ha : ∀ ρ ∈ F', 0 ≤ a ρ) (hK : ∀ ρ ρ', K ρ ρ' = K ρ' ρ) (hK0 : ∀ ρ ρ', 0 ≤ K ρ ρ')
    (B : ℝ) (hB : ∀ ρ ∈ F', ∑ ρ' ∈ F', m ρ' * K ρ ρ' ≤ B) :
    ∑ ρ ∈ F', ∑ ρ' ∈ F', m ρ * m ρ' * ((a ρ + a ρ') / 2 * K ρ ρ') ≤ ∑ ρ ∈ F', m ρ * a ρ * B := by
  have e : ∑ ρ ∈ F', ∑ ρ' ∈ F', m ρ * m ρ' * ((a ρ + a ρ') / 2 * K ρ ρ') =
      ∑ ρ ∈ F', m ρ * a ρ * ∑ ρ' ∈ F', m ρ' * K ρ ρ' := by
    have e1 : ∀ ρ ρ', m ρ * m ρ' * ((a ρ + a ρ') / 2 * K ρ ρ') =
        (m ρ * a ρ * (m ρ' * K ρ ρ')) / 2 + (m ρ' * a ρ' * (m ρ * K ρ' ρ)) / 2 := by
      intro ρ ρ'; rw [hK ρ' ρ]; ring
    simp_rw [e1, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun ρ ρ' => m ρ' * a ρ' * (m ρ * K ρ' ρ) / 2)]
    simp_rw [← Finset.sum_div, ← Finset.mul_sum]
    ring
  rw [e]
  apply Finset.sum_le_sum; intro ρ hρ
  exact mul_le_mul_of_nonneg_left (hB ρ hρ) (mul_nonneg (hm ρ hρ) (ha ρ hρ))

/-- row sums over a subset of `Z(-T,T)` -/
lemma row_sub {A : ℝ} (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (T : ℝ) (hT : 1 ≤ T) (F' : Finset ℂ) (hF : F' ⊆ Z (-T) T) :
    ∀ ρ ∈ F', ∑ ρ' ∈ F', mult ρ' * (1 / (1 + |ρ.im - ρ'.im|)) ≤
      2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1)) := by
  intro ρ hρ
  have hz := (mem_Z _ _ _).1 (hF hρ)
  have him : |ρ.im| ≤ T := abs_le.2 ⟨hz.2.2.1, hz.2.2.2.1⟩
  have := inner_bound hA T ρ.im hT him
  refine le_trans ?_ this
  calc ∑ ρ' ∈ F', mult ρ' * (1 / (1 + |ρ.im - ρ'.im|))
      = ∑ ρ' ∈ F', mult ρ' * (1 / (1 + |ρ'.im - ρ.im|)) := by
        apply Finset.sum_congr rfl; intro ρ' _; rw [abs_sub_comm]
    _ ≤ ∑ ρ' ∈ Z (-T) T, mult ρ' * (1 / (1 + |ρ'.im - ρ.im|)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hF (fun ρ' hρ' _ =>
          mul_nonneg (mult_nonneg_of_mem hρ') (by positivity))

open MeasureTheory intervalIntegral in
/-- **low zeros**: `∫_X^{2X} |Σ_{|γ|≤U} m_ρ cc_ρ|² ≤ 28 h² (Σ_{|γ|≤U} m) B` -/
theorem ms_low (hRH : RiemannHypothesis) {A : ℝ} (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (X h T U : ℝ) (hX : 1 ≤ X) (hh : 0 < h) (hhX : h ≤ X)
    (hT : 1 ≤ T) (hU : 0 ≤ U) :
    ∫ x in X..2 * X, ‖∑ ρ ∈ (Z (-T) T).filter (fun ρ => |ρ.im| ≤ U),
        cc h ρ x * (riemannZeta.order ρ : ℂ)‖ ^ 2 ≤
      28 * h ^ 2 * (2 * A * Real.log (T + 4) * (U + 1)) *
        (2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1))) := by
  have hX0 : 0 < X := by linarith
  set F := Z (-T) T
  set Flo := F.filter (fun ρ => |ρ.im| ≤ U)
  set B := 2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1))
  have hFlo : Flo ⊆ F := Finset.filter_subset _ _
  have hre : ∀ ρ ∈ Flo, ρ.re = 1 / 2 := fun ρ hρ => re_of_RH hRH (hFlo hρ)
  have h1 := int_norm_sq_le Flo (fun ρ => (riemannZeta.order ρ : ℂ)) (fun ρ x => cc h ρ x) X (2 * X)
    (by linarith) (fun ρ _ => contOn_cc h X hh.le hX0 ρ)
  refine h1.trans ?_
  have hterm : ∀ ρ ∈ Flo, ∀ ρ' ∈ Flo,
      ‖(riemannZeta.order ρ : ℂ)‖ * ‖(riemannZeta.order ρ' : ℂ)‖ *
        ‖∫ x in X..2 * X, cc h ρ x * (starRingEnd ℂ) (cc h ρ' x)‖ ≤
        28 * h ^ 2 * (mult ρ * (mult ρ' * (1 / (1 + |ρ.im - ρ'.im|)))) := by
    intro ρ hρ ρ' hρ'
    have hc : ∫ x in X..2 * X, cc h ρ x * (starRingEnd ℂ) (cc h ρ' x) =
        ∫ x in X..2 * X, cc h ρ x * cc h ((starRingEnd ℂ) ρ') x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp only
      rw [conj_cc h x (by linarith [hx.1]) hh.le]
    rw [hc]
    have hρc : ((starRingEnd ℂ) ρ').re = 1 / 2 := by rw [Complex.conj_re]; exact hre ρ' hρ'
    have hk := kernel_bound ρ ((starRingEnd ℂ) ρ') (hre ρ hρ) hρc X h hX hh hhX
    have him : (ρ + (starRingEnd ℂ) ρ').im = ρ.im - ρ'.im := by simp [sub_eq_add_neg]
    rw [him] at hk
    have hW1 : WW h X ρ ≤ h / X := min_le_left _ _
    have hW2 : WW h X ((starRingEnd ℂ) ρ') ≤ h / X := min_le_left _ _
    have hd : 0 < 1 + |ρ.im - ρ'.im| := by positivity
    have hk2 : ‖∫ x in X..2 * X, cc h ρ x * cc h ((starRingEnd ℂ) ρ') x‖ ≤
        28 * h ^ 2 / (1 + |ρ.im - ρ'.im|) := by
      refine hk.trans ?_
      apply div_le_div_of_nonneg_right _ hd.le
      calc 14 * h * X * (WW h X ρ + WW h X ((starRingEnd ℂ) ρ'))
          ≤ 14 * h * X * (h / X + h / X) := by gcongr
        _ = 28 * h ^ 2 := by field_simp; ring
    rw [norm_order ρ (ne_one_of_mem_Z (hFlo hρ)), norm_order ρ' (ne_one_of_mem_Z (hFlo hρ'))]
    have hm0 := mult_nonneg_of_mem (hFlo hρ)
    have hm0' := mult_nonneg_of_mem (hFlo hρ')
    calc mult ρ * mult ρ' * ‖∫ x in X..2 * X, cc h ρ x * cc h ((starRingEnd ℂ) ρ') x‖
        ≤ mult ρ * mult ρ' * (28 * h ^ 2 / (1 + |ρ.im - ρ'.im|)) :=
          mul_le_mul_of_nonneg_left hk2 (mul_nonneg hm0 hm0')
      _ = _ := by ring
  have hrow := row_sub hA T hT Flo hFlo
  calc ∑ ρ ∈ Flo, ∑ ρ' ∈ Flo, ‖(riemannZeta.order ρ : ℂ)‖ * ‖(riemannZeta.order ρ' : ℂ)‖ *
        ‖∫ x in X..2 * X, cc h ρ x * (starRingEnd ℂ) (cc h ρ' x)‖
      ≤ ∑ ρ ∈ Flo, ∑ ρ' ∈ Flo, 28 * h ^ 2 * (mult ρ * (mult ρ' * (1 / (1 + |ρ.im - ρ'.im|)))) :=
        Finset.sum_le_sum (fun ρ hρ => Finset.sum_le_sum (fun ρ' hρ' => hterm ρ hρ ρ' hρ'))
    _ = 28 * h ^ 2 * ∑ ρ ∈ Flo, mult ρ * ∑ ρ' ∈ Flo, mult ρ' * (1 / (1 + |ρ.im - ρ'.im|)) := by
        simp only [Finset.mul_sum]
    _ ≤ 28 * h ^ 2 * ∑ ρ ∈ Flo, mult ρ * B := by
        gcongr with ρ hρ
        · exact mult_nonneg_of_mem (hFlo hρ)
        · exact hrow ρ hρ
    _ = 28 * h ^ 2 * (∑ ρ ∈ F, mult ρ * (if |ρ.im| ≤ U then (1 : ℝ) else 0)) * B := by
        have hs : ∑ ρ ∈ Flo, mult ρ = ∑ ρ ∈ F, mult ρ * (if |ρ.im| ≤ U then (1 : ℝ) else 0) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro ρ _; split_ifs <;> simp
        rw [← Finset.sum_mul, hs]; ring
    _ ≤ 28 * h ^ 2 * (2 * A * Real.log (T + 4) * (U + 1)) * B := by
        have hB0 : 0 ≤ B := by
          have := A_nonneg hA
          have : 0 ≤ Real.log (3 * T + 4) := Real.log_nonneg (by linarith)
          have : 0 ≤ Real.log (2 * T + 1) := Real.log_nonneg (by linarith)
          positivity
        gcongr
        exact low_count hA T U (by linarith) hU

open MeasureTheory intervalIntegral in
/-- the product kernel: `‖∫_X^{3X} y^ρ conj(y^ρ')/(ρ conj ρ')‖ ≤ 20 X² /(‖ρ‖‖ρ'‖(1+|γ-γ'|))` -/
lemma hi_kernel (ρ ρ' : ℂ) (hρ : ρ.re = 1 / 2) (hρ' : ρ'.re = 1 / 2) (X : ℝ) (hX : 0 < X) :
    ‖∫ y in X..3 * X, (y : ℂ) ^ ρ / ρ * (starRingEnd ℂ) ((y : ℂ) ^ ρ' / ρ')‖ ≤
      20 * X ^ 2 / (1 + |ρ.im - ρ'.im|) * (1 / (‖ρ‖ * ‖ρ'‖)) := by
  have hρ0 : ρ ≠ 0 := ne_zero_of_re ρ hρ
  have hρ0' : ρ' ≠ 0 := ne_zero_of_re ρ' hρ'
  set s := ρ + (starRingEnd ℂ) ρ' with hs
  have hsre : s.re = 1 := by rw [hs, Complex.add_re, Complex.conj_re]; linarith
  have hsim : s.im = ρ.im - ρ'.im := by rw [hs]; simp [sub_eq_add_neg]
  have hc : ∫ y in X..3 * X, (y : ℂ) ^ ρ / ρ * (starRingEnd ℂ) ((y : ℂ) ^ ρ' / ρ') =
      (1 / (ρ * (starRingEnd ℂ) ρ')) * ∫ y in X..3 * X, (y : ℂ) ^ s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    simp only
    rw [map_div₀, conj_ofReal_cpow y hy0, hs, Complex.cpow_add _ _ (by exact_mod_cast hy0.ne')]
    field_simp
  rw [hc, integral_cpow (Or.inl (by rw [hsre]; norm_num))]
  have hn1 : ‖((3 * X : ℝ) : ℂ) ^ (s + 1)‖ = 9 * X ^ 2 := by
    rw [norm_cpow_re _ (by linarith), Complex.add_re, hsre, Complex.one_re]
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
  have hn2 : ‖((X : ℝ) : ℂ) ^ (s + 1)‖ = X ^ 2 := by
    rw [norm_cpow_re _ hX, Complex.add_re, hsre, Complex.one_re]
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hden : (1 + |ρ.im - ρ'.im|) / 2 ≤ ‖s + 1‖ := by
    have h1 : |(s + 1).re| ≤ ‖s + 1‖ := Complex.abs_re_le_norm _
    have h2 : |(s + 1).im| ≤ ‖s + 1‖ := Complex.abs_im_le_norm _
    rw [Complex.add_re, hsre, Complex.one_re] at h1
    rw [Complex.add_im, hsim, Complex.one_im, add_zero] at h2
    norm_num at h1
    linarith
  have hd0 : 0 < 1 + |ρ.im - ρ'.im| := by positivity
  have hpos : 0 < ‖s + 1‖ := lt_of_lt_of_le (by positivity) hden
  rw [norm_mul, norm_div, norm_div, norm_one, norm_mul, Complex.norm_conj]
  have hnum : ‖((3 * X : ℝ) : ℂ) ^ (s + 1) - ((X : ℝ) : ℂ) ^ (s + 1)‖ ≤ 10 * X ^ 2 := by
    refine (norm_sub_le _ _).trans ?_; rw [hn1, hn2]; linarith
  have : ‖((3 * X : ℝ) : ℂ) ^ (s + 1) - ((X : ℝ) : ℂ) ^ (s + 1)‖ / ‖s + 1‖ ≤
      20 * X ^ 2 / (1 + |ρ.im - ρ'.im|) := by
    rw [div_le_div_iff₀ hpos hd0]
    nlinarith [norm_nonneg (((3 * X : ℝ) : ℂ) ^ (s + 1) - ((X : ℝ) : ℂ) ^ (s + 1))]
  have hρn : 0 < ‖ρ‖ * ‖ρ'‖ := by positivity
  push_cast at this ⊢
  calc 1 / (‖ρ‖ * ‖ρ'‖) * (‖(3 * (X : ℂ)) ^ (s + 1) - (X : ℂ) ^ (s + 1)‖ / ‖s + 1‖)
      ≤ 1 / (‖ρ‖ * ‖ρ'‖) * (20 * X ^ 2 / (1 + |ρ.im - ρ'.im|)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

open MeasureTheory intervalIntegral in
/-- **high zeros**: `∫_X^{3X} |Σ_{|γ|>U} m_ρ y^ρ/ρ|² ≤ 20 X² (Σ_{|γ|>U} m/|ρ|²) B` -/
theorem ms_high (hRH : RiemannHypothesis) {A : ℝ} (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (X T U : ℝ) (hX : 1 ≤ X) (hT : 1 ≤ T) (hU : 2 ≤ U) :
    ∫ y in X..3 * X, ‖∑ ρ ∈ (Z (-T) T).filter (fun ρ => U < |ρ.im|),
        (y : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ)‖ ^ 2 ≤
      20 * X ^ 2 * (2 * A * Real.log (T + 4) * (4 / U)) *
        (2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1))) := by
  have hX0 : 0 < X := by linarith
  set F := Z (-T) T
  set Fhi := F.filter (fun ρ => U < |ρ.im|)
  set B := 2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1))
  have hFhi : Fhi ⊆ F := Finset.filter_subset _ _
  have hre : ∀ ρ ∈ Fhi, ρ.re = 1 / 2 := fun ρ hρ => re_of_RH hRH (hFhi hρ)
  have hcont : ∀ ρ ∈ Fhi, ContinuousOn (fun y : ℝ => (y : ℂ) ^ ρ / ρ) (Set.uIcc X (3 * X)) := by
    intro ρ _ y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    exact ((contAt_cpow ρ y (by linarith [hy.1])).div_const ρ).continuousWithinAt
  have h1 := int_norm_sq_le Fhi (fun ρ => (riemannZeta.order ρ : ℂ))
    (fun ρ y => (y : ℂ) ^ ρ / ρ) X (3 * X) (by linarith) hcont
  refine h1.trans ?_
  have hterm : ∀ ρ ∈ Fhi, ∀ ρ' ∈ Fhi,
      ‖(riemannZeta.order ρ : ℂ)‖ * ‖(riemannZeta.order ρ' : ℂ)‖ *
        ‖∫ y in X..3 * X, (y : ℂ) ^ ρ / ρ * (starRingEnd ℂ) ((y : ℂ) ^ ρ' / ρ')‖ ≤
        20 * X ^ 2 * (mult ρ * mult ρ' *
          ((1 / ‖ρ‖ ^ 2 + 1 / ‖ρ'‖ ^ 2) / 2 * (1 / (1 + |ρ.im - ρ'.im|)))) := by
    intro ρ hρ ρ' hρ'
    have hk := hi_kernel ρ ρ' (hre ρ hρ) (hre ρ' hρ') X hX0
    rw [norm_order ρ (ne_one_of_mem_Z (hFhi hρ)), norm_order ρ' (ne_one_of_mem_Z (hFhi hρ'))]
    have hm0 := mult_nonneg_of_mem (hFhi hρ)
    have hm0' := mult_nonneg_of_mem (hFhi hρ')
    have hn : 0 < ‖ρ‖ := norm_pos_iff.2 (ne_zero_of_re ρ (hre ρ hρ))
    have hn' : 0 < ‖ρ'‖ := norm_pos_iff.2 (ne_zero_of_re ρ' (hre ρ' hρ'))
    have hamgm : 1 / (‖ρ‖ * ‖ρ'‖) ≤ (1 / ‖ρ‖ ^ 2 + 1 / ‖ρ'‖ ^ 2) / 2 := by
      have := sq_nonneg (1 / ‖ρ‖ - 1 / ‖ρ'‖)
      have e : 1 / (‖ρ‖ * ‖ρ'‖) = (1 / ‖ρ‖) * (1 / ‖ρ'‖) := by rw [one_div_mul_one_div]
      rw [e, show 1 / ‖ρ‖ ^ 2 = (1 / ‖ρ‖) ^ 2 by rw [one_div_pow],
        show 1 / ‖ρ'‖ ^ 2 = (1 / ‖ρ'‖) ^ 2 by rw [one_div_pow]]
      nlinarith
    have hd : 0 < 1 + |ρ.im - ρ'.im| := by positivity
    calc mult ρ * mult ρ' *
          ‖∫ y in X..3 * X, (y : ℂ) ^ ρ / ρ * (starRingEnd ℂ) ((y : ℂ) ^ ρ' / ρ')‖
        ≤ mult ρ * mult ρ' * (20 * X ^ 2 / (1 + |ρ.im - ρ'.im|) * (1 / (‖ρ‖ * ‖ρ'‖))) :=
          mul_le_mul_of_nonneg_left hk (mul_nonneg hm0 hm0')
      _ ≤ mult ρ * mult ρ' * (20 * X ^ 2 / (1 + |ρ.im - ρ'.im|) *
            ((1 / ‖ρ‖ ^ 2 + 1 / ‖ρ'‖ ^ 2) / 2)) := by gcongr
      _ = _ := by ring
  have hrow := row_sub hA T hT Fhi hFhi
  have hsym := double_sum_sym Fhi mult (fun ρ => 1 / ‖ρ‖ ^ 2) (fun ρ ρ' => 1 / (1 + |ρ.im - ρ'.im|))
    (fun ρ hρ => mult_nonneg_of_mem (hFhi hρ)) (fun ρ _ => by positivity)
    (fun ρ ρ' => by rw [abs_sub_comm]) (fun ρ ρ' => by positivity) B hrow
  have hB0 : 0 ≤ B := by
    have := A_nonneg hA
    have : 0 ≤ Real.log (3 * T + 4) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log (2 * T + 1) := Real.log_nonneg (by linarith)
    positivity
  calc ∑ ρ ∈ Fhi, ∑ ρ' ∈ Fhi, ‖(riemannZeta.order ρ : ℂ)‖ * ‖(riemannZeta.order ρ' : ℂ)‖ *
        ‖∫ y in X..3 * X, (y : ℂ) ^ ρ / ρ * (starRingEnd ℂ) ((y : ℂ) ^ ρ' / ρ')‖
      ≤ ∑ ρ ∈ Fhi, ∑ ρ' ∈ Fhi, 20 * X ^ 2 * (mult ρ * mult ρ' *
          ((1 / ‖ρ‖ ^ 2 + 1 / ‖ρ'‖ ^ 2) / 2 * (1 / (1 + |ρ.im - ρ'.im|)))) :=
        Finset.sum_le_sum (fun ρ hρ => Finset.sum_le_sum (fun ρ' hρ' => hterm ρ hρ ρ' hρ'))
    _ = 20 * X ^ 2 * ∑ ρ ∈ Fhi, ∑ ρ' ∈ Fhi, mult ρ * mult ρ' *
          ((1 / ‖ρ‖ ^ 2 + 1 / ‖ρ'‖ ^ 2) / 2 * (1 / (1 + |ρ.im - ρ'.im|))) := by
        simp only [Finset.mul_sum]
    _ ≤ 20 * X ^ 2 * ∑ ρ ∈ Fhi, mult ρ * (1 / ‖ρ‖ ^ 2) * B :=
        mul_le_mul_of_nonneg_left hsym (by positivity)
    _ = 20 * X ^ 2 * (∑ ρ ∈ F, mult ρ * (if U < |ρ.im| then 1 / ‖ρ‖ ^ 2 else 0)) * B := by
        have hs : ∑ ρ ∈ Fhi, mult ρ * (1 / ‖ρ‖ ^ 2) =
            ∑ ρ ∈ F, mult ρ * (if U < |ρ.im| then 1 / ‖ρ‖ ^ 2 else 0) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro ρ _; split_ifs <;> simp
        rw [← Finset.sum_mul, hs]; ring
    _ ≤ 20 * X ^ 2 * (2 * A * Real.log (T + 4) * (4 / U)) * B := by
        gcongr
        exact hi_count hA T U (by linarith) hU

lemma norm_add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_le a b
  have h2 : 0 ≤ ‖a + b‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

lemma norm_sub_sq_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := norm_add_sq_le a (-b); rwa [← sub_eq_add_neg, norm_neg] at this

set_option maxHeartbeats 1000000 in
open MeasureTheory intervalIntegral in
/-- **the mean square of the zero sum, with `log T · B ≈ (log X)³`** -/
theorem mean_square_SS3 (hRH : RiemannHypothesis) {A : ℝ} (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (X h T : ℝ) (hX : 1 ≤ X) (hh : 1 ≤ h) (hhX : h ≤ X) (hT : 1 ≤ T) :
    ∫ x in X..2 * X, ‖SS h T x‖ ^ 2 ≤
      1728 * A * h * X * Real.log (T + 4) *
        (2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1))) := by
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := by linarith
  have hA0 := A_nonneg hA
  set U := max (X / h) 2 with hUdef
  have hU2 : 2 ≤ U := le_max_right _ _
  have hUX : X / h ≤ U := le_max_left _ _
  set F := Z (-T) T
  set Flo := F.filter (fun ρ => |ρ.im| ≤ U)
  set Fhi := F.filter (fun ρ => U < |ρ.im|)
  set B := 2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1))
  set L4 := Real.log (T + 4)
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Real.log (3 * T + 4) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log (2 * T + 1) := Real.log_nonneg (by linarith)
    positivity
  have hL40 : 0 ≤ L4 := Real.log_nonneg (by linarith)
  set Slo : ℝ → ℂ := fun x => ∑ ρ ∈ Flo, cc h ρ x * (riemannZeta.order ρ : ℂ)
  set Fh : ℝ → ℂ := fun y => ∑ ρ ∈ Fhi, (y : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ)
  -- the split
  have hsplit : ∀ x, SS h T x = Slo x + (Fh (x + h) - Fh x) := by
    intro x
    unfold SS
    rw [← Finset.sum_filter_add_sum_filter_not F (fun ρ => |ρ.im| ≤ U)]
    have hf : F.filter (fun ρ => ¬ |ρ.im| ≤ U) = Fhi := by
      apply Finset.filter_congr; intro ρ _; exact not_le
    rw [hf]
    simp only [Slo, Fh, cc]
    congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ρ _
    push_cast; ring
  have hpt : ∀ x ∈ Set.uIcc X (2 * X), ‖SS h T x‖ ^ 2 ≤
      2 * ‖Slo x‖ ^ 2 + 4 * ‖Fh (x + h)‖ ^ 2 + 4 * ‖Fh x‖ ^ 2 := by
    intro x _
    rw [hsplit x]
    have h1 := norm_add_sq_le (Slo x) (Fh (x + h) - Fh x)
    have h2 := norm_sub_sq_le (Fh (x + h)) (Fh x)
    linarith
  -- continuity
  have hFh : ContinuousOn Fh (Set.Icc X (3 * X)) := by
    apply continuousOn_finsetSum; intro ρ _
    intro y hy
    exact (((contAt_cpow ρ y (by linarith [hy.1])).div_const ρ).mul
      continuousAt_const).continuousWithinAt
  have hSlo : ContinuousOn Slo (Set.uIcc X (2 * X)) := by
    apply continuousOn_finsetSum; intro ρ _
    exact (contOn_cc h X hh0.le hX0 ρ).mul continuousOn_const
  have hFh1 : ContinuousOn (fun x => Fh (x + h)) (Set.uIcc X (2 * X)) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact hFh.comp (continuousOn_id.add continuousOn_const) (fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hFh2 : ContinuousOn Fh (Set.uIcc X (2 * X)) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact hFh.mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
  have hSS : ContinuousOn (fun x => ‖SS h T x‖ ^ 2) (Set.uIcc X (2 * X)) := by
    have : ContinuousOn (SS h T) (Set.uIcc X (2 * X)) := by
      unfold SS
      apply continuousOn_finsetSum; intro ρ _
      exact (contOn_cc h X hh0.le hX0 ρ).mul continuousOn_const
    exact this.norm.pow 2
  have i1 : IntervalIntegrable (fun x => ‖Slo x‖ ^ 2) volume X (2 * X) :=
    (hSlo.norm.pow 2).intervalIntegrable
  have i2 : IntervalIntegrable (fun x => ‖Fh (x + h)‖ ^ 2) volume X (2 * X) :=
    (hFh1.norm.pow 2).intervalIntegrable
  have i3 : IntervalIntegrable (fun x => ‖Fh x‖ ^ 2) volume X (2 * X) :=
    (hFh2.norm.pow 2).intervalIntegrable
  have i4 : IntervalIntegrable (fun x => ‖Fh x‖ ^ 2) volume X (3 * X) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]; exact hFh.norm.pow 2
  have hmono := intervalIntegral.integral_mono_on (by linarith) hSS.intervalIntegrable
    (((i1.const_mul 2).add (i2.const_mul 4)).add (i3.const_mul 4)) (fun x hx => hpt x
      (by rw [Set.uIcc_of_le (by linarith)]; exact hx))
  rw [intervalIntegral.integral_add ((i1.const_mul 2).add (i2.const_mul 4)) (i3.const_mul 4),
    intervalIntegral.integral_add (i1.const_mul 2) (i2.const_mul 4),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  -- the shifted piece
  have hshift : ∫ x in X..2 * X, ‖Fh (x + h)‖ ^ 2 ≤ ∫ y in X..3 * X, ‖Fh y‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_add_right (fun y => ‖Fh y‖ ^ 2) h]
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    · exact Filter.Eventually.of_forall (fun y => by positivity)
    · exact i4
  have hplain : ∫ x in X..2 * X, ‖Fh x‖ ^ 2 ≤ ∫ y in X..3 * X, ‖Fh y‖ ^ 2 := by
    apply intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
    · exact Filter.Eventually.of_forall (fun y => by positivity)
    · exact i4
  have hlo := ms_low hRH hA X h T U hX hh0 hhX hT (by linarith)
  have hhi := ms_high hRH hA X T U hX hT hU2
  -- arithmetic
  have hlo' : 28 * h ^ 2 * (2 * A * L4 * (U + 1)) * B ≤ 224 * A * h * X * L4 * B := by
    have hU1 : h ^ 2 * (U + 1) ≤ 4 * h * X := by
      rcases le_total (X / h) 2 with hc | hc
      · have : U = 2 := by rw [hUdef]; exact max_eq_right hc
        rw [this]; nlinarith
      · have : U = X / h := by rw [hUdef]; exact max_eq_left hc
        rw [this]
        have e : h ^ 2 * (X / h + 1) = h * X + h ^ 2 := by field_simp
        rw [e]; nlinarith
    have : 0 ≤ 2 * A * L4 * B := by positivity
    calc 28 * h ^ 2 * (2 * A * L4 * (U + 1)) * B = 28 * (2 * A * L4 * B) * (h ^ 2 * (U + 1)) := by
          ring
      _ ≤ 28 * (2 * A * L4 * B) * (4 * h * X) := by gcongr
      _ = 224 * A * h * X * L4 * B := by ring
  have hhi' : 20 * X ^ 2 * (2 * A * L4 * (4 / U)) * B ≤ 160 * A * h * X * L4 * B := by
    have hXU : X ^ 2 / U ≤ h * X := by
      rw [div_le_iff₀ (by linarith)]
      have : X ≤ U * h := by rw [div_le_iff₀ hh0] at hUX; linarith
      nlinarith
    have : 0 ≤ 2 * A * L4 * B := by positivity
    calc 20 * X ^ 2 * (2 * A * L4 * (4 / U)) * B = 160 * (A * L4 * B) * (X ^ 2 / U) := by ring
      _ ≤ 160 * (A * L4 * B) * (h * X) := by gcongr
      _ = 160 * A * h * X * L4 * B := by ring
  have : ∫ x in X..2 * X, ‖SS h T x‖ ^ 2 ≤
      2 * (224 * A * h * X * L4 * B) + 8 * (160 * A * h * X * L4 * B) := by
    have hloS : ∫ x in X..2 * X, ‖Slo x‖ ^ 2 ≤ 224 * A * h * X * L4 * B := hlo.trans hlo'
    have hhiS : ∫ y in X..3 * X, ‖Fh y‖ ^ 2 ≤ 160 * A * h * X * L4 * B := hhi.trans hhi'
    linarith
  refine this.trans (le_of_eq ?_)
  ring

open MeasureTheory intervalIntegral ArithmeticFunction in
/-- for `1 ≤ h ≤ log X` the mean value is trivial: `≤ 36 h X (log X)³` -/
lemma small_h_bound (X h : ℝ) (hX : 5 ≤ X) (hh : 1 ≤ h) (hhL : h ≤ Real.log X) :
    ∫ x in X..2 * X, (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2 ≤
      36 * h * X * Real.log X ^ 3 := by
  have hX0 : 0 < X := by linarith
  set L := Real.log X with hL
  have hL1 : 1 ≤ L := le_trans hh hhL
  have hpt : ∀ x ∈ Set.Icc X (2 * X), (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2 ≤
      36 * h * L ^ 3 := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    set a := ⌊x⌋₊
    set y := ⌈h⌉₊ + 1
    have hax : (a : ℝ) ≤ x := Nat.floor_le hx0
    have hxa : x < a + 1 := Nat.lt_floor_add_one x
    have hch : h ≤ ⌈h⌉₊ := Nat.le_ceil h
    have hch2 : (⌈h⌉₊ : ℝ) < h + 1 := Nat.ceil_lt_add_one (by linarith)
    have hyR : (y : ℝ) = ⌈h⌉₊ + 1 := by push_cast [y]; ring
    have hxh : x + h ≤ (a : ℝ) + y := by rw [hyR]; linarith
    have h1 := E4.psi_sub_le_sum x h a y (by linarith) hax hxh
    have hay1 : (1 : ℝ) ≤ ((a + y : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ a + y := by omega
      exact_mod_cast this
    have h2 : ∑ m ∈ Finset.Ioc a (a + y), Λ m ≤ y * Real.log ((a + y : ℕ) : ℝ) := by
      calc ∑ m ∈ Finset.Ioc a (a + y), Λ m ≤ ∑ m ∈ Finset.Ioc a (a + y), Real.log ((a + y : ℕ) : ℝ) := by
            apply Finset.sum_le_sum; intro m hm
            simp only [Finset.mem_Ioc] at hm
            refine vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
            · exact_mod_cast (show 0 < m by omega)
            · exact_mod_cast hm.2
        _ = y * Real.log ((a + y : ℕ) : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
    have hy3 : (y : ℝ) ≤ 3 * h := by rw [hyR]; linarith
    have hlog : Real.log ((a + y : ℕ) : ℝ) ≤ 2 * L := by
      have hLX : L ≤ X - 1 := by rw [hL]; exact Real.log_le_sub_one_of_pos hX0
      have hb : ((a + y : ℕ) : ℝ) ≤ X ^ 2 := by
        push_cast; rw [hyR]; nlinarith [hx.2, hax, hch2, hhL, hLX]
      have := Real.log_le_log (by linarith) hb
      rw [Real.log_pow] at this; push_cast at this ⊢; linarith
    have hlog0 : 0 ≤ Real.log ((a + y : ℕ) : ℝ) := Real.log_nonneg hay1
    have hd : Chebyshev.psi (x + h) - Chebyshev.psi x ≤ 6 * h * L := by
      calc Chebyshev.psi (x + h) - Chebyshev.psi x ≤ y * Real.log ((a + y : ℕ) : ℝ) := h1.trans h2
        _ ≤ (3 * h) * (2 * L) := mul_le_mul hy3 hlog hlog0 (by linarith)
        _ = 6 * h * L := by ring
    have hd0 : 0 ≤ Chebyshev.psi (x + h) - Chebyshev.psi x :=
      sub_nonneg.2 (Chebyshev.psi_mono (by linarith))
    have habs : |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ 6 * h * L := by
      rw [abs_le]; constructor <;> nlinarith
    have := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at this
    calc _ ≤ (6 * h * L) ^ 2 := this
      _ = 36 * h * (h * L ^ 2) := by ring
      _ ≤ 36 * h * (L * L ^ 2) := by gcongr
      _ = 36 * h * L ^ 3 := by ring
  have hXX : X ≤ 2 * X := by linarith
  have hf : IntervalIntegrable (fun x => (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2)
      volume X (2 * X) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hXX]
    exact E4.integrableOn_sq_psi h (by linarith) X (2 * X) hX0.le
  have := intervalIntegral.integral_mono_on hXX hf intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  calc _ ≤ (2 * X - X) * (36 * h * L ^ 3) := this
    _ = 36 * h * X * L ^ 3 := by ring

open MeasureTheory in
/-- **Selberg's mean value under RH with `(log X)^3`, every `1 ≤ h ≤ X`** -/
theorem selbergK3_of_RH (hRH : RiemannHypothesis) : E4.SelbergMeanValueK 3 := by
  obtain ⟨A, hA⟩ := localZeroCount_of_RH hRH
  obtain ⟨C, X₁, hC⟩ := explicit_window_full hRH
  have hA0 := A_nonneg hA
  refine ⟨2 * (276480 * A ^ 2) + 8 * |C| ^ 2 + 36, max X₁ 5, fun X h hX hh hhX => ?_⟩
  have hX5 : 5 ≤ X := le_trans (le_max_right _ _) hX
  have hKbig : 36 ≤ 2 * (276480 * A ^ 2) + 8 * |C| ^ 2 + 36 := by
    have : 0 ≤ 2 * (276480 * A ^ 2) + 8 * |C| ^ 2 := by positivity
    linarith
  by_cases hhL : h < Real.log X
  · refine (small_h_bound X h hX5 hh hhL.le).trans ?_
    have hL0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hh0 : (0 : ℝ) ≤ h := by linarith
    have : 0 ≤ h * X * Real.log X ^ 3 := by positivity
    calc 36 * h * X * Real.log X ^ 3 = 36 * (h * X * Real.log X ^ 3) := by ring
      _ ≤ (2 * (276480 * A ^ 2) + 8 * |C| ^ 2 + 36) * (h * X * Real.log X ^ 3) :=
          mul_le_mul_of_nonneg_right hKbig this
      _ = _ := by ring
  push Not at hhL
  have hX0 : 0 < X := by linarith
  obtain ⟨hl1, -, -, -, -, -⟩ := log_bounds X (by linarith)
  obtain ⟨T, hT1', hT2', hwin⟩ := hC X (le_trans (le_max_left _ _) hX)
  have hx3 : (125 : ℝ) ≤ X ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hX5 3; norm_num at this; linarith
  have hT1 : 1 ≤ T := by linarith
  set L := Real.log X with hLdef
  have h4 : 5 * X ^ 3 ≤ X ^ 4 := by
    have e : X ^ 4 = X * X ^ 3 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hX5 (by positivity)
  have hl2 : Real.log (3 * T + 4) ≤ 4 * L := by
    have := Real.log_le_log (show (0 : ℝ) < 3 * T + 4 by linarith) (show 3 * T + 4 ≤ X ^ 4 by linarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hl3 : 1 + Real.log (2 * T + 1) ≤ 5 * L := by
    have := Real.log_le_log (show (0 : ℝ) < 2 * T + 1 by linarith) (show 2 * T + 1 ≤ X ^ 4 by linarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  -- zero-sum part
  have hS := mean_square_SS3 hRH hA X h T (by linarith) hh hhX hT1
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
  have hl4 : Real.log (T + 4) ≤ 4 * L := by
    have := Real.log_le_log (show (0 : ℝ) < T + 4 by linarith) (show T + 4 ≤ X ^ 4 by linarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hl40 : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  have hS' : ∫ x in X..2 * X, ‖SS h T x‖ ^ 2 ≤ 276480 * A ^ 2 * h * X * L ^ 3 := by
    refine hS.trans ?_
    have hh0 : 0 ≤ h := by linarith
    calc 1728 * A * h * X * Real.log (T + 4) *
          (2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1)))
        ≤ 1728 * A * h * X * (4 * L) * (40 * A * L ^ 2) := by gcongr
      _ = 276480 * A ^ 2 * h * X * L ^ 3 := by ring
  -- explicit-formula part
  set D : ℝ → ℂ := fun y => ((Chebyshev.psi y : ℝ) : ℂ) - y +
    ∑ ρ ∈ Z (-T) T, (y : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ) with hD
  set E := |C| * L ^ 2 with hEdef
  have hDb : ∀ y ∈ Set.Icc X (3 * X), ‖D y‖ ≤ E := by
    intro y hy
    refine (hwin y hy).trans ?_
    rw [hEdef]
    have : 0 ≤ L ^ 2 := by positivity
    have := le_abs_self C
    nlinarith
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
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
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
  have hE2 : E ^ 2 = |C| ^ 2 * 1 * L ^ 4 := by
    rw [hEdef, mul_pow]; ring
  rw [hE2]
  have hK0 : 0 ≤ 276480 * A ^ 2 := by positivity
  have hLh : L ≤ h := hhL
  calc 2 * (∫ x in X..2 * X, ‖SS h T x‖ ^ 2) + 8 * (|C| ^ 2 * 1 * L ^ 4) * X
      ≤ 2 * (276480 * A ^ 2 * h * X * L ^ 3) + 8 * (|C| ^ 2 * h * L ^ 3) * X := by
        have t1 : 2 * (∫ x in X..2 * X, ‖SS h T x‖ ^ 2) ≤
            2 * (276480 * A ^ 2 * h * X * L ^ 3) := by linarith [hS']
        have t2 : 8 * (|C| ^ 2 * 1 * L ^ 4) * X ≤ 8 * (|C| ^ 2 * h * L ^ 3) * X := by
          have : L ^ 4 = L * L ^ 3 := by ring
          rw [this]
          have hL3 : 0 ≤ L ^ 3 := by positivity
          have h13 : 1 * (L * L ^ 3) ≤ h * L ^ 3 := by nlinarith
          calc 8 * (|C| ^ 2 * 1 * (L * L ^ 3)) * X = 8 * |C| ^ 2 * X * (1 * (L * L ^ 3)) := by ring
            _ ≤ 8 * |C| ^ 2 * X * (h * L ^ 3) := mul_le_mul_of_nonneg_left h13 (by positivity)
            _ = 8 * (|C| ^ 2 * h * L ^ 3) * X := by ring
        linarith
    _ ≤ (2 * (276480 * A ^ 2) + 8 * |C| ^ 2 + 36) * h * X * L ^ 3 := by
        have : 0 ≤ h * X * L ^ 3 := by
          have : (0 : ℝ) ≤ h := by linarith
          positivity
        nlinarith

/-- **Theorem 6.8 under RH, the paper's form**: uniformly in `k ≥ 0`,
`E_k(X) = #{2 ≤ n ≤ X : f(n) > k} ≤ C X (log X)^3 2^{-k}`. -/
theorem gaps3_of_RH (hRH : RiemannHypothesis) :
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ, (E4.Ek k X : ℝ) ≤ C * X * Real.log X ^ 3 / 2 ^ k := by
  apply E4.gaps_of_mv' 3 (by norm_num) (selbergK3_of_RH hRH)
  obtain ⟨n₀, h⟩ := growing_rh_of_RH_02369 hRH
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  obtain ⟨p, hp, -, hpn, hw⟩ := h n (le_trans (le_max_left _ _) hn)
  refine ⟨p, hp, hpn, hw.trans ?_⟩
  have : 0 ≤ logb 2 (n : ℝ) := Real.logb_nonneg one_lt_two (by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast this)
  nlinarith

/-- **Theorem 6.9, few zeros, under RH, every `ϑ ∈ (0, 1/2]`** -/
theorem many_primes_zeros_of_RH (hRH : RiemannHypothesis) (lam ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ2 : ϑ ≤ 1 / 2)
    (ha0 : 0 < (lam - ϑ / 2) / (1 - ϑ)) (ha1 : (lam - ϑ / 2) / (1 - ϑ) ≤ 1 / 2)
    (hcon : 1 - 2 * ϑ < (1 - ϑ) * E4.H2 ((lam - ϑ / 2) / (1 - ϑ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      X ^ (ϑ + (1 - ϑ) * E4.H2 ((lam - ϑ / 2) / (1 - ϑ)) - ε) ≤
        ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧ (E4.nzeros p : ℝ) ≤ lam * logb 2 X)).card
          : ℕ) : ℝ) :=
  E4.many_primes_few_zeros 4 0 le_rfl ((selbergK_of_RH hRH).toR 0) lam ϑ hϑ hϑ2 ha0 ha1 hcon ε hε

/-- **Theorem 6.9 at a certified exponent, under RH**: if some admissible `ϑ` has `e(ϑ) ≥ w`, then
`#{p < X : wt p ≤ λ log₂ X} ≥ X^{w - ε}` for large `X`. -/
theorem count_of_feasible (hRH : RiemannHypothesis) (lam w : ℝ)
    (hw : ∃ ϑ, E4.feasible lam ϑ ∧ w ≤ E4.eF lam ϑ) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → X ^ (w - ε) ≤
      ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧ (E4.wt p : ℝ) ≤ lam * logb 2 X)).card
        : ℕ) : ℝ) := by
  obtain ⟨ϑ, ⟨h0, h1, ha0, ha1, hcon⟩, hwe⟩ := hw
  obtain ⟨X₀, hX⟩ := many_primes_full_of_RH hRH lam ϑ h0 h1 ha0 ha1 hcon ε hε
  refine ⟨max X₀ 1, fun X hX1 => ?_⟩
  refine le_trans ?_ (hX X (le_trans (le_max_left _ _) hX1))
  exact Real.rpow_le_rpow_of_exponent_le (le_trans (le_max_right _ _) hX1) (by
    unfold E4.eF E4.aF at hwe; linarith)

/-- the few-zeros form of `count_of_feasible` -/
theorem count_zeros_of_feasible (hRH : RiemannHypothesis) (lam w : ℝ)
    (hw : ∃ ϑ, E4.feasible lam ϑ ∧ w ≤ E4.eF lam ϑ) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → X ^ (w - ε) ≤
      ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧ (E4.nzeros p : ℝ) ≤ lam * logb 2 X)).card
        : ℕ) : ℝ) := by
  obtain ⟨ϑ, ⟨h0, h1, ha0, ha1, hcon⟩, hwe⟩ := hw
  obtain ⟨X₀, hX⟩ := many_primes_zeros_of_RH hRH lam ϑ h0 h1 ha0 ha1 hcon ε hε
  refine ⟨max X₀ 1, fun X hX1 => ?_⟩
  refine le_trans ?_ (hX X (le_trans (le_max_left _ _) hX1))
  exact Real.rpow_le_rpow_of_exponent_le (le_trans (le_max_right _ _) hX1) (by
    unfold E4.eF E4.aF at hwe; linarith)

end

end E4RH

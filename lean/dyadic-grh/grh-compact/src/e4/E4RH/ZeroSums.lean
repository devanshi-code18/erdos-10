import E4RH.Inputs

/-!
# Sums over zeros, from the local zero count
-/

namespace E4RH

open Real Complex Finset

noncomputable section

/-- zeros with `0 < Re < 1`, `Im ∈ [a, b]` form a finite set -/
lemma zeroes_rect_finite (a b : ℝ) :
    (riemannZeta.zeroes_rect (Set.Ioo 0 1) (Set.Icc a b)).Finite := by
  have hc : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc a b) := isCompact_Icc.reProdIm isCompact_Icc
  refine (riemannZeta.zeroes_on_Compact_finite' hc).subset ?_
  intro s hs
  simp only [riemannZeta.zeroes_rect, Set.mem_setOf_eq] at hs
  exact ⟨⟨⟨hs.1.1.le, hs.1.2.le⟩, hs.2.1⟩, hs.2.2⟩

/-- the finite set of zeros as a `Finset` -/
def Z (a b : ℝ) : Finset ℂ := (zeroes_rect_finite a b).toFinset

lemma mem_Z (a b : ℝ) (ρ : ℂ) :
    ρ ∈ Z a b ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ a ≤ ρ.im ∧ ρ.im ≤ b ∧ riemannZeta ρ = 0 := by
  simp only [Z, Set.Finite.mem_toFinset, riemannZeta.zeroes_rect, riemannZeta.zeroes,
    Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_Icc]
  tauto

lemma order_nonneg (ρ : ℂ) (h : ρ ≠ 1) : 0 ≤ riemannZeta.order ρ := by
  unfold riemannZeta.order
  have := (riemannZeta_analyticOn_compl_one ρ h).meromorphicOrderAt_nonneg
  cases hm : meromorphicOrderAt riemannZeta ρ with
  | top => simp
  | coe n => rw [hm] at this; simp only [WithTop.untopD_coe]; exact_mod_cast this

lemma ne_one_of_mem_Z {a b : ℝ} {ρ : ℂ} (h : ρ ∈ Z a b) : ρ ≠ 1 := by
  intro h1; rw [mem_Z] at h; rw [h1] at h; simp at h

/-- the multiplicity as a real number -/
def mult (ρ : ℂ) : ℝ := (riemannZeta.order ρ : ℝ)

lemma mult_nonneg_of_mem {a b : ℝ} {ρ : ℂ} (h : ρ ∈ Z a b) : 0 ≤ mult ρ := by
  unfold mult; exact_mod_cast order_nonneg ρ (ne_one_of_mem_Z h)

/-- `zeroes_sum` over a compact strip is the finite sum over `Z a b` -/
lemma zeroes_sum_eq {α : Type*} [RCLike α] (a b : ℝ) (f : ℂ → α) :
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc a b) f =
      ∑ ρ ∈ Z a b, f ρ * (riemannZeta.order ρ : α) := by
  have e : riemannZeta.zeroes_rect (Set.Ioo 0 1) (Set.Icc a b) = ((Z a b : Finset ℂ) : Set ℂ) := by
    simp [Z]
  unfold riemannZeta.zeroes_sum
  rw [e, Finset.tsum_subtype' (Z a b) (fun ρ => f ρ * (riemannZeta.order ρ : α))]

/-- a sub-`Finset` of `Z a b` has multiplicity sum at most `zeroes_sum … 1` -/
lemma sum_mult_le (a b : ℝ) (s : Finset ℂ) (hs : s ⊆ Z a b) :
    ∑ ρ ∈ s, mult ρ ≤ riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc a b) (fun _ => (1 : ℝ)) := by
  rw [zeroes_sum_eq]
  simp only [one_mul]
  apply Finset.sum_le_sum_of_subset_of_nonneg hs
  intro ρ hρ _
  exact mult_nonneg_of_mem hρ

/-- the local count applied to a sub-`Finset` -/
lemma sum_mult_le_log {A : ℝ} (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (t : ℝ) (s : Finset ℂ) (hs : s ⊆ Z t (t + 1)) :
    ∑ ρ ∈ s, mult ρ ≤ A * Real.log (|t| + 2) :=
  (sum_mult_le t (t + 1) s hs).trans (hA t)

/-- **the basic zero-sum bound**: if `0 ≤ g ρ ≤ 1/(1+k)` whenever `k ≤ |Im ρ - c| < k+1`, then
`Σ_{ρ ∈ Z (-T) T} m_ρ g ρ ≤ 2 A log(|c| + T + 3) · harmonic N`, `N = ⌊|c| + T⌋₊ + 1`. -/
theorem zero_sum_bound {A : ℝ} (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (T c : ℝ) (hT : 0 ≤ T) (g : ℂ → ℝ)
    (hg0 : ∀ ρ, 0 ≤ g ρ) (hg : ∀ ρ (k : ℕ), (k : ℝ) ≤ |ρ.im - c| → |ρ.im - c| < k + 1 →
      g ρ ≤ 1 / (1 + k)) :
    ∑ ρ ∈ Z (-T) T, mult ρ * g ρ ≤
      2 * A * Real.log (2 * |c| + T + 4) * ∑ k ∈ range (⌊|c| + T⌋₊ + 1), 1 / (1 + (k : ℝ)) := by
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
  have hbound : ∀ ρ ∈ Fk, mult ρ * g ρ ≤ mult ρ * (1 / (1 + k)) := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    apply mul_le_mul_of_nonneg_left _ (mult_nonneg_of_mem hρ.1)
    have hk := hρ.2
    have h0 : 0 ≤ |ρ.im - c| := abs_nonneg _
    apply hg ρ k
    · rw [← hk]; exact Nat.floor_le h0
    · rw [← hk]; exact Nat.lt_floor_add_one _
  calc ∑ ρ ∈ Fk, mult ρ * g ρ ≤ ∑ ρ ∈ Fk, mult ρ * (1 / (1 + k)) := Finset.sum_le_sum hbound
    _ = (∑ ρ ∈ Fk, mult ρ) * (1 / (1 + k)) := by rw [Finset.sum_mul]
    _ ≤ (2 * A * Real.log (2 * |c| + T + 4)) * (1 / (1 + k)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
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

/-- harmonic sums: `Σ_{k<N} 1/(1+k) ≤ 1 + log N` -/
lemma sum_inv_le_log (N : ℕ) : ∑ k ∈ range N, 1 / (1 + (k : ℝ)) ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  have e : (harmonic N : ℝ) = ∑ k ∈ range N, 1 / (1 + (k : ℝ)) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply Finset.sum_congr rfl; intro k _; push_cast; rw [one_div, add_comm]
  rw [← e]; exact h

lemma re_of_RH (hRH : RiemannHypothesis) {a b : ℝ} {ρ : ℂ} (h : ρ ∈ Z a b) : ρ.re = 1 / 2 := by
  rw [mem_Z] at h
  obtain ⟨h0, h1, -, -, hz⟩ := h
  apply hRH ρ hz
  · rintro ⟨n, hn⟩
    have : ρ.re = -2 * (n + 1) := by rw [hn]; simp
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  · intro h1'; rw [h1'] at h1; simp at h1

lemma A_nonneg {A : ℝ} (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) : 0 ≤ A := by
  have h1 := hA 0
  have h2 : 0 ≤ riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc (0 : ℝ) (0 + 1)) (fun _ => (1 : ℝ)) := by
    rw [zeroes_sum_eq]; apply Finset.sum_nonneg; intro ρ hρ
    simp only [one_mul]; exact_mod_cast order_nonneg ρ (ne_one_of_mem_Z hρ)
  have h3 : 0 < Real.log (|(0 : ℝ)| + 2) := Real.log_pos (by norm_num)
  by_contra hneg; push_neg at hneg
  nlinarith

end

end E4RH

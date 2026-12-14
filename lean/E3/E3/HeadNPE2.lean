import E3.HeadRankin
import E3.HeadBlocks
import E3.HeadLowerBounds

/-!
# `NewPrimeExclusion`: the analytic pieces
-/

namespace E3

open Finset Real

lemma primeFactors_coblock_subset (M : ℕ) (I : Finset ℕ) (ℓ : ℕ) (hℓ : ℓ ∈ (coblockOf M I).primeFactors) :
    ℓ ∈ M.primeFactors ∧ ℓ ∉ I := by
  have hℓp := Nat.prime_of_mem_primeFactors hℓ
  have hdvd := Nat.dvd_of_mem_primeFactors hℓ
  unfold coblockOf at hdvd
  obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff hℓp.prime _).1 hdvd
  have hpp := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
  have := (Nat.prime_dvd_prime_iff_eq hℓp hpp).1 (hℓp.dvd_of_dvd_pow hdp)
  subst this
  exact ⟨(mem_filter.1 hp).1, (mem_filter.1 hp).2⟩

/-- The `Y`-smooth part of `d`. -/
noncomputable def smoothPart (Y : ℝ) (d : ℕ) : ℕ :=
  coblockOf d (d.primeFactors.filter (fun ℓ : ℕ => Y < (ℓ : ℝ)))

lemma smooth_mul_rough (Y : ℝ) (d : ℕ) (hd : d ≠ 0) : smoothPart Y d * roughPart Y d = d := by
  unfold smoothPart; rw [roughPart_eq_blockOf]; exact coblock_mul_block d hd _

lemma smoothPart_smooth (Y : ℝ) (hY : 0 ≤ Y) (d : ℕ) :
    ∀ ℓ ∈ (smoothPart Y d).primeFactors, ℓ ≤ ⌊Y⌋₊ := by
  intro ℓ hℓ
  obtain ⟨h1, h2⟩ := primeFactors_coblock_subset _ _ ℓ hℓ
  have : ¬ Y < (ℓ : ℝ) := fun h => h2 (mem_filter.2 ⟨h1, h⟩)
  exact Nat.le_floor (not_lt.1 this)

/-- Splitting `d = s r`: `∑_{d∈D} 1/d ≤ (∑_{s} 1/s)(1 + log z)` for `D ⊆ [1, z]`. -/
lemma sum_recip_split (Y z : ℝ) (D : Finset ℕ) (hD : ∀ d ∈ D, 1 ≤ d ∧ (d : ℝ) ≤ z) (hz : 1 ≤ z) :
    ∑ d ∈ D, (1 : ℝ) / d ≤ (∑ s ∈ D.image (smoothPart Y), (1 : ℝ) / s) * (1 + Real.log z) := by
  classical
  set φ : ℕ → ℕ × ℕ := fun d => (smoothPart Y d, roughPart Y d)
  have hφ : ∀ d ∈ D, (φ d).1 * (φ d).2 = d := fun d hd => smooth_mul_rough Y d (by have := (hD d hd).1; omega)
  have hinj : Set.InjOn φ D := by
    intro d hd d' hd' h
    rw [← hφ d hd, ← hφ d' hd', h]
  set R := D.image (roughPart Y)
  have hRpos : ∀ r ∈ R, 1 ≤ r := by
    intro r hr
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hr
    have h := hφ d hd
    have hd1 := (hD d hd).1
    by_contra h0; push_neg at h0
    have : roughPart Y d = 0 := by omega
    simp only [φ] at h; rw [this, mul_zero] at h; omega
  have hRcard : (R.card : ℝ) ≤ z := by
    have hsub : R ⊆ Finset.Icc 1 ⌊z⌋₊ := by
      intro r hr
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hr
      have h := hφ d hd
      have hd1 := (hD d hd).1
      have hs1 : 1 ≤ smoothPart Y d := by
        by_contra h0; push_neg at h0
        have : smoothPart Y d = 0 := by omega
        simp only [φ] at h; rw [this, zero_mul] at h; omega
      rw [mem_Icc]
      refine ⟨hRpos _ hr, Nat.le_floor ?_⟩
      have : roughPart Y d ≤ d := by
        calc roughPart Y d = 1 * roughPart Y d := (one_mul _).symm
          _ ≤ smoothPart Y d * roughPart Y d := Nat.mul_le_mul_right _ hs1
          _ = d := h
      exact le_trans (by exact_mod_cast this) (hD d hd).2
    have := card_le_card hsub
    rw [Nat.card_Icc] at this
    calc (R.card : ℝ) ≤ ((⌊z⌋₊ + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast this
      _ = (⌊z⌋₊ : ℝ) := by norm_num
      _ ≤ z := Nat.floor_le (by linarith)
  have hRsum : ∑ r ∈ R, (1 : ℝ) / r ≤ 1 + Real.log z := by
    have h1 := sum_inv_distinct_le R hRpos
    rcases Nat.eq_zero_or_pos R.card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero, add_zero] at h1; have := Real.log_nonneg hz; linarith
    · have := Real.log_le_log (by exact_mod_cast h0) hRcard; linarith
  have hS0 : ∀ s ∈ D.image (smoothPart Y), (0 : ℝ) ≤ 1 / s := fun _ _ => by positivity
  calc ∑ d ∈ D, (1 : ℝ) / d = ∑ d ∈ D, (1 : ℝ) / (((φ d).1 : ℝ) * (φ d).2) := by
        refine sum_congr rfl (fun d hd => ?_)
        rw [← Nat.cast_mul, hφ d hd]
    _ = ∑ x ∈ D.image φ, (1 : ℝ) / ((x.1 : ℝ) * x.2) :=
        (Finset.sum_image (f := fun x : ℕ × ℕ => (1 : ℝ) / ((x.1 : ℝ) * x.2)) hinj).symm
    _ ≤ ∑ x ∈ (D.image (smoothPart Y)) ×ˢ R, (1 : ℝ) / ((x.1 : ℝ) * x.2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          obtain ⟨d, hd, rfl⟩ := mem_image.1 hx
          exact mem_product.2 ⟨mem_image_of_mem _ hd, mem_image_of_mem _ hd⟩
        · intro _ _ _; positivity
    _ = (∑ s ∈ D.image (smoothPart Y), (1 : ℝ) / s) * ∑ r ∈ R, (1 : ℝ) / r := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
        refine sum_congr rfl (fun s _ => sum_congr rfl (fun r _ => ?_))
        rw [one_div_mul_one_div]
    _ ≤ (∑ s ∈ D.image (smoothPart Y), (1 : ℝ) / s) * (1 + Real.log z) :=
        mul_le_mul_of_nonneg_left hRsum (Finset.sum_nonneg hS0)

/-- Rankin: `∑_{s ∈ S, s > T} 1/s ≤ T^{-σ} ∏_{ℓ ≤ Y}(1 - ℓ^{σ-1})⁻¹`. -/
lemma rankin_tail (Yn : ℕ) (σ T : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hT : 1 ≤ T) (S : Finset ℕ)
    (hS : ∀ s ∈ S, 0 < s ∧ (∀ ℓ ∈ s.primeFactors, ℓ ≤ Yn) ∧ T < s) :
    ∑ s ∈ S, (1 : ℝ) / s ≤ T ^ (-σ) * ∏ ℓ ∈ (Finset.range (Yn + 1)).filter Nat.Prime, (1 - (ℓ : ℝ) ^ (σ - 1))⁻¹ := by
  have h1 : ∀ s ∈ S, (1 : ℝ) / s ≤ T ^ (-σ) * (s : ℝ) ^ (σ - 1) := by
    intro s hs
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (hS s hs).1
    have hTs : T ≤ s := (hS s hs).2.2.le
    have h2 : (s : ℝ) ^ (-σ) ≤ T ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by linarith) hTs (by linarith)
    have e : (1 : ℝ) / s = (s : ℝ) ^ (-σ) * (s : ℝ) ^ (σ - 1) := by
      rw [← Real.rpow_add hs0, show -σ + (σ - 1) = -1 by ring, Real.rpow_neg_one, one_div]
    rw [e]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  calc ∑ s ∈ S, (1 : ℝ) / s ≤ ∑ s ∈ S, T ^ (-σ) * (s : ℝ) ^ (σ - 1) := sum_le_sum h1
    _ = T ^ (-σ) * ∑ s ∈ S, (s : ℝ) ^ (σ - 1) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
          (smooth_sum_le Yn (σ - 1) (by linarith) S (fun s hs => ⟨(hS s hs).1, (hS s hs).2.1⟩))
          (by positivity)

/-- The Euler factor bound for `σ = 1/log Y`, `log Y ≥ 10`. -/
lemma euler_prod_le (Y σ : ℝ) (hY1 : 1 < Y) (hY : 10 ≤ Real.log Y) (hσ : σ = 1 / Real.log Y) (B' : ℝ)
    (hMU : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Y) → ∑ p ∈ S, (1 : ℝ) / p ≤ Real.log (Real.log Y) + B') :
    ∏ ℓ ∈ (Finset.range (⌊Y⌋₊ + 1)).filter Nat.Prime, (1 - (ℓ : ℝ) ^ (σ - 1))⁻¹
      ≤ Real.exp (5 / 2 * Real.exp 1 * (Real.log (Real.log Y) + B')) := by
  set Pr := (Finset.range (⌊Y⌋₊ + 1)).filter Nat.Prime with hPr
  have hY0 : 0 < Y := by linarith
  have hlogY0 : 0 < Real.log Y := by linarith
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ1 : σ ≤ 1 / 10 := by rw [hσ]; exact one_div_le_one_div_of_le (by norm_num) hY
  have hmem : ∀ ℓ ∈ Pr, ℓ.Prime ∧ (2 : ℝ) ≤ ℓ ∧ (ℓ : ℝ) ≤ Y := by
    intro ℓ hℓ
    rw [hPr, mem_filter, mem_range] at hℓ
    refine ⟨hℓ.2, by exact_mod_cast hℓ.2.two_le, ?_⟩
    exact le_trans (by exact_mod_cast Nat.lt_succ_iff.1 hℓ.1) (Nat.floor_le hY0.le)
  have hYσ : Y ^ σ = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hY0, hσ]; congr 1; field_simp
  have hx1 : ∀ ℓ ∈ Pr, (ℓ : ℝ) ^ (σ - 1) ≤ Real.exp 1 * (1 / (ℓ : ℝ)) := by
    intro ℓ hℓ
    obtain ⟨-, h2, hY'⟩ := hmem ℓ hℓ
    have hℓ0 : (0 : ℝ) < ℓ := by linarith
    rw [Real.rpow_sub hℓ0, Real.rpow_one, ← hYσ, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hℓ0.le hY' hσ0.le) (by positivity)
  have h2pow : (2 : ℝ) ^ (-(9 / 10 : ℝ)) ≤ 3 / 5 := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hl2 := Real.log_two_gt_d9
    have h1 : Real.log 2 * (-(9 / 10 : ℝ)) ≤ -(3 / 5) := by nlinarith
    have h2 : Real.exp (-(3 / 5 : ℝ)) ≤ 3 / 5 := by
      have h3 : (13 / 10 : ℝ) ≤ Real.exp (3 / 10) := by
        have := Real.add_one_le_exp (3 / 10 : ℝ); linarith
      have h4 : Real.exp (3 / 5 : ℝ) = Real.exp (3 / 10) * Real.exp (3 / 10) := by
        rw [← Real.exp_add]; norm_num
      have h5 : (5 / 3 : ℝ) ≤ Real.exp (3 / 5) := by rw [h4]; nlinarith
      rw [Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    exact le_trans (Real.exp_le_exp.2 h1) h2
  have hx2 : ∀ ℓ ∈ Pr, 0 ≤ (ℓ : ℝ) ^ (σ - 1) ∧ (ℓ : ℝ) ^ (σ - 1) ≤ 3 / 5 := by
    intro ℓ hℓ
    obtain ⟨-, h2, -⟩ := hmem ℓ hℓ
    refine ⟨by positivity, ?_⟩
    calc (ℓ : ℝ) ^ (σ - 1) ≤ (2 : ℝ) ^ (σ - 1) := Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ 3 / 5 := h2pow
  have hfac : ∀ ℓ ∈ Pr, (1 - (ℓ : ℝ) ^ (σ - 1))⁻¹ ≤ Real.exp (5 / 2 * (ℓ : ℝ) ^ (σ - 1)) := by
    intro ℓ hℓ
    obtain ⟨h0, h1⟩ := hx2 ℓ hℓ
    set x := (ℓ : ℝ) ^ (σ - 1)
    have hpos : 0 < 1 - x := by linarith
    have h3 : (1 - x)⁻¹ ≤ 1 + 5 / 2 * x := by
      rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
    have h4 := Real.add_one_le_exp (5 / 2 * x)
    linarith
  calc ∏ ℓ ∈ Pr, (1 - (ℓ : ℝ) ^ (σ - 1))⁻¹ ≤ ∏ ℓ ∈ Pr, Real.exp (5 / 2 * (ℓ : ℝ) ^ (σ - 1)) := by
        apply Finset.prod_le_prod₀
        · intro ℓ hℓ; have := hx2 ℓ hℓ; exact inv_nonneg.2 (by linarith)
        · exact hfac
    _ = Real.exp (∑ ℓ ∈ Pr, 5 / 2 * (ℓ : ℝ) ^ (σ - 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (5 / 2 * Real.exp 1 * (Real.log (Real.log Y) + B')) := by
        apply Real.exp_le_exp.2
        rw [← Finset.mul_sum]
        have h1 : ∑ ℓ ∈ Pr, (ℓ : ℝ) ^ (σ - 1) ≤ Real.exp 1 * ∑ ℓ ∈ Pr, (1 : ℝ) / ℓ := by
          rw [Finset.mul_sum]; exact sum_le_sum hx1
        have h2 := hMU Pr (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.2⟩)
        have h3 : Real.exp 1 * ∑ ℓ ∈ Pr, (1 : ℝ) / ℓ ≤ Real.exp 1 * (Real.log (Real.log Y) + B') :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
        nlinarith

end E3

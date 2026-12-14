import E3.HeadLowerDet

/-!
# Theorem 10.20, lower recurrence: the error estimates
-/

namespace E3

open Finset Real

lemma two_le_ord2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ≤ ord2 p := by
  have h1 := ord2_pos' hp hp2
  have h2 : ord2 p ≠ 1 := fun h => ord2_ne_one hp (by rw [h])
  omega

open Classical in
/-- (A) Touching tests are covered by the per-block weights. -/
lemma touch_sum_le (A I P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (hAP : A ⊆ P) :
    ∑ p ∈ A.filter (Touches I), f p ≤ ∑ ℓ ∈ I, ∑ p ∈ P.filter (fun p => ℓ ∣ ord2 p), f p := by
  calc ∑ p ∈ A.filter (Touches I), f p
      ≤ ∑ p ∈ A.filter (Touches I), ∑ ℓ ∈ I, (if ℓ ∣ ord2 p then f p else 0) := by
        refine sum_le_sum (fun p hp => ?_)
        obtain ⟨ℓ, hℓ, hdiv⟩ := (mem_filter.1 hp).2
        calc f p = if ℓ ∣ ord2 p then f p else 0 := by rw [if_pos hdiv]
          _ ≤ ∑ ℓ' ∈ I, (if ℓ' ∣ ord2 p then f p else 0) :=
              Finset.single_le_sum (f := fun ℓ' => if ℓ' ∣ ord2 p then f p else 0)
                (fun ℓ' _ => by split_ifs <;> simp [hf]) hℓ
    _ = ∑ ℓ ∈ I, ∑ p ∈ A.filter (Touches I), (if ℓ ∣ ord2 p then f p else 0) := Finset.sum_comm
    _ ≤ ∑ ℓ ∈ I, ∑ p ∈ P.filter (fun p => ℓ ∣ ord2 p), f p := by
        refine sum_le_sum (fun ℓ _ => ?_)
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [mem_filter] at hp ⊢
          exact ⟨hAP hp.1.1, hp.2⟩
        · intro _ _ _; exact hf _

/-- (B) The weight of the tests whose order is divisible by `ℓ`. -/
lemma block_weight_le (K : ℕ) (C_A C_T : ℝ) (P : Finset ℕ) (t : ℕ → ℕ) (z : ℝ) (hz : 3 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z)
    (hat : ∀ p ∈ P, hitProb K p t ≤ 1 / p + C_A * (ord2 p : ℝ) ^ (-(20 : ℝ)))
    (hTW : ∀ (ℓ : ℕ) (X : ℝ), ℓ.Prime → 3 ≤ X →
      ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % ℓ = 1), (1 : ℝ) / p
        ≤ C_T * (1 + Real.log (Real.log X)) / ((ℓ : ℝ) - 1))
    (hhit0 : ∀ p, 0 ≤ hitProb K p t)
    (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∑ p ∈ P.filter (fun p => ℓ ∣ ord2 p), hitProb K p t
      ≤ (1 + max C_A 0) * (max C_T 0 * (1 + Real.log (Real.log (z ^ 10))) + 1) / ((ℓ : ℝ) - 1) := by
  classical
  set CA := max C_A 0
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  set Pl := P.filter (fun p => ℓ ∣ ord2 p) with hPl
  set Dn := Pl.filter (fun p : ℕ => (p : ℝ) < (ord2 p : ℝ) ^ 10) with hDn
  set Sp := Pl.filter (fun p : ℕ => ¬ (p : ℝ) < (ord2 p : ℝ) ^ 10) with hSp
  have hper : ∀ p ∈ Pl, hitProb K p t ≤
      (1 + CA) * ((if (p : ℝ) < (ord2 p : ℝ) ^ 10 then 1 / (p : ℝ) else 0) +
        (if (p : ℝ) < (ord2 p : ℝ) ^ 10 then 0 else 1 / (ord2 p : ℝ) ^ 3)) := by
    intro p hp
    have hpP := (mem_filter.1 hp).1
    obtain ⟨hpp, hp2, -⟩ := hP p hpP
    have hd2 : (2 : ℝ) ≤ ord2 p := by exact_mod_cast two_le_ord2 hpp hp2
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hd20 : (ord2 p : ℝ) ^ (-(20 : ℝ)) = 1 / (ord2 p : ℝ) ^ 20 := by
      rw [Real.rpow_neg (by linarith), show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    have hCA : C_A * (ord2 p : ℝ) ^ (-(20 : ℝ)) ≤ CA * (1 / (ord2 p : ℝ) ^ 20) := by
      rw [hd20]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h1 := hat p hpP
    split_ifs with hden
    · -- dense: d^{-20} ≤ 1/p
      have : 1 / (ord2 p : ℝ) ^ 20 ≤ 1 / (p : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (ord2 p : ℝ) ^ 10 ≤ (ord2 p : ℝ) ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      have : CA * (1 / (ord2 p : ℝ) ^ 20) ≤ CA * (1 / (p : ℝ)) := mul_le_mul_of_nonneg_left this (le_max_right _ _)
      nlinarith
    · push_neg at hden
      have h2 : 1 / (p : ℝ) ≤ 1 / (ord2 p : ℝ) ^ 3 := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (ord2 p : ℝ) ^ 3 ≤ (ord2 p : ℝ) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      have h3 : 1 / (ord2 p : ℝ) ^ 20 ≤ 1 / (ord2 p : ℝ) ^ 3 := by
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by linarith) (by norm_num)
      have : CA * (1 / (ord2 p : ℝ) ^ 20) ≤ CA * (1 / (ord2 p : ℝ) ^ 3) := mul_le_mul_of_nonneg_left h3 (le_max_right _ _)
      have e : (1 + CA) * (0 + 1 / (ord2 p : ℝ) ^ 3) = 1 / (ord2 p : ℝ) ^ 3 + CA * (1 / (ord2 p : ℝ) ^ 3) := by ring
      rw [e]; linarith
  have hsum : ∑ p ∈ Pl, hitProb K p t ≤ (1 + CA) * (∑ p ∈ Dn, 1 / (p : ℝ) + ∑ p ∈ Sp, 1 / (ord2 p : ℝ) ^ 3) := by
    calc ∑ p ∈ Pl, hitProb K p t
        ≤ ∑ p ∈ Pl, (1 + CA) * ((if (p : ℝ) < (ord2 p : ℝ) ^ 10 then 1 / (p : ℝ) else 0) +
          (if (p : ℝ) < (ord2 p : ℝ) ^ 10 then 0 else 1 / (ord2 p : ℝ) ^ 3)) := sum_le_sum hper
      _ = (1 + CA) * (∑ p ∈ Dn, 1 / (p : ℝ) + ∑ p ∈ Sp, 1 / (ord2 p : ℝ) ^ 3) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
          simp [hDn, hSp]
  -- dense part via the touching weight
  have hz10 : (3 : ℝ) ≤ z ^ 10 := by
    have : z ≤ z ^ 10 := by
      calc z = z ^ 1 := (pow_one z).symm
        _ ≤ z ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hdense : ∑ p ∈ Dn, 1 / (p : ℝ) ≤ max C_T 0 * (1 + Real.log (Real.log (z ^ 10))) / ((ℓ : ℝ) - 1) := by
    have hsub : Dn ⊆ (Finset.range (⌊z ^ 10⌋₊ + 1)).filter (fun p => p.Prime ∧ p % ℓ = 1) := by
      intro p hp
      have hp1 := mem_filter.1 hp
      have hp2 := mem_filter.1 hp1.1
      obtain ⟨hpp, hpne, hdz⟩ := hP p hp2.1
      simp only [mem_filter, mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), hpp, ?_⟩
      · have : (ord2 p : ℝ) ^ 10 ≤ z ^ 10 := pow_le_pow_left₀ (by positivity) hdz 10
        linarith [hp1.2]
      · -- ℓ ∣ ord2 p ∣ p - 1
        have hdvd : ord2 p ∣ p - 1 := by
          haveI : Fact p.Prime := ⟨hpp⟩
          have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hpp hpne
          exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2)
        have hℓp : ℓ ∣ p - 1 := dvd_trans hp2.2 hdvd
        have hp1' : 1 ≤ p := hpp.one_lt.le
        have : p % ℓ = 1 % ℓ := by
          have := (Nat.modEq_iff_dvd' hp1').2 hℓp
          exact this.symm
        rw [this, Nat.mod_eq_of_lt hℓ.one_lt]
    calc ∑ p ∈ Dn, 1 / (p : ℝ) ≤ ∑ p ∈ (Finset.range (⌊z ^ 10⌋₊ + 1)).filter (fun p => p.Prime ∧ p % ℓ = 1), (1 : ℝ) / p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ C_T * (1 + Real.log (Real.log (z ^ 10))) / ((ℓ : ℝ) - 1) := hTW ℓ (z ^ 10) hℓ hz10
      _ ≤ max C_T 0 * (1 + Real.log (Real.log (z ^ 10))) / ((ℓ : ℝ) - 1) := by
          apply div_le_div_of_nonneg_right _ hℓ1.le
          have : 0 ≤ 1 + Real.log (Real.log (z ^ 10)) := by
            have h1 : 1 ≤ Real.log (z ^ 10) := by
              rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by
                have := Real.exp_one_lt_d9; linarith)
            have := Real.log_nonneg h1; linarith
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  -- sparse part
  have hsparse : ∑ p ∈ Sp, 1 / (ord2 p : ℝ) ^ 3 ≤ 1 / ((ℓ : ℝ) - 1) := by
    -- group by order
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => ord2 p) (t := Sp.image ord2)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    have hPrime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
    calc ∑ d ∈ Sp.image ord2, ∑ p ∈ Sp.filter (fun p => ord2 p = d), 1 / (ord2 p : ℝ) ^ 3
        = ∑ d ∈ Sp.image ord2, ((Sp.filter (fun p => ord2 p = d)).card : ℝ) * (1 / (d : ℝ) ^ 3) := by
          refine sum_congr rfl (fun d _ => ?_)
          rw [Finset.sum_congr rfl (fun p hp => by rw [(mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ Sp.image ord2, (d : ℝ) * (1 / (d : ℝ) ^ 3) := by
          refine sum_le_sum (fun d _ => mul_le_mul_of_nonneg_right ?_ (by positivity))
          have : (Sp.filter (fun p => ord2 p = d)).card ≤ d :=
            le_trans (Finset.card_le_card (fun p hp => by
              simp only [mem_filter] at hp ⊢
              exact ⟨(mem_filter.1 (mem_filter.1 hp.1).1).1, hp.2⟩)) (card_ord_eq_le P hPrime d)
          exact_mod_cast this
      _ = ∑ d ∈ Sp.image ord2, 1 / (d : ℝ) ^ 2 := by
          refine sum_congr rfl (fun d hd => ?_)
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
          have hpp := hP p (mem_filter.1 (mem_filter.1 hp).1).1
          have hd2 : (2 : ℝ) ≤ ord2 p := by exact_mod_cast two_le_ord2 hpp.1 hpp.2.1
          field_simp
      _ ≤ 1 / ((ℓ : ℝ) - 1) := by
          apply sum_inv_sq_le _ ℓ hℓ.two_le
          intro d hd
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
          have hdiv := (mem_filter.1 (mem_filter.1 hp).1).2
          have hpp := hP p (mem_filter.1 (mem_filter.1 hp).1).1
          exact Nat.le_of_dvd (ord2_pos' hpp.1 hpp.2.1) hdiv
  have hfin : (1 + CA) * (∑ p ∈ Dn, 1 / (p : ℝ) + ∑ p ∈ Sp, 1 / (ord2 p : ℝ) ^ 3)
      ≤ (1 + CA) * (max C_T 0 * (1 + Real.log (Real.log (z ^ 10))) / ((ℓ : ℝ) - 1) + 1 / ((ℓ : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left (add_le_add hdense hsparse) (by positivity)
  calc ∑ p ∈ Pl, hitProb K p t ≤ _ := hsum
    _ ≤ _ := hfin
    _ = (1 + CA) * (max C_T 0 * (1 + Real.log (Real.log (z ^ 10))) + 1) / ((ℓ : ℝ) - 1) := by
        field_simp

end E3

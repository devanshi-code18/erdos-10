import E7.CollisionCons

/-!
# E7 / removing `GMean`: dyadic blocks of `w(q) = Π_{p∣q} 1/(p−2)` carry `O(1)` mass, unconditionally

`sum_qF_le`: `Σ_{q≤x, q odd squarefree} q·w(q) ≤ e^{3/2} x` (since `q w(q) = Σ_{d∣q} Π_{p∣d} 2/(p−2)`,
and `Π_p (1 + 2/(p(p−2))) ≤ e^{3/2}`).
`dyadic_mass : DyadicMass`: `Σ_{2^j ≤ q < 2^{j+1}} F(q) ≤ 2e^{3/2}`. This is the only consequence of
`GMean` that Lemma 8.1's consequences use.
-/

open Finset BigOperators

namespace E7.CollisionCons

/-- `Σ_{3≤n≤x} (1/(n−2) − 1/n) ≤ 3/2` -/
lemma tele_le (x : ℕ) : ∑ n ∈ Icc 3 x, ((1 : ℝ) / ((n : ℝ) - 2) - 1 / n) ≤ 3 / 2 := by
  have tele : ∀ M : ℕ, ∑ n ∈ Icc 3 (M + 3), ((1 : ℝ) / ((n : ℝ) - 2) - 1 / n) =
      3 / 2 - 1 / ((M : ℝ) + 2) - 1 / ((M : ℝ) + 3) := by
    intro M
    induction M with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      have e : (m : ℝ) + 3 + 1 - 2 = m + 2 := by ring
      rw [e]
      have h1 : (m : ℝ) + 2 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 3 ≠ 0 := by positivity
      have h3 : (m : ℝ) + 3 + 1 ≠ 0 := by positivity
      have h4 : (m : ℝ) + 1 + 2 ≠ 0 := by positivity
      have h5 : (m : ℝ) + 1 + 3 ≠ 0 := by positivity
      field_simp
      ring
  rcases Nat.lt_or_ge x 3 with hx | hx
  · have : Icc 3 x = ∅ := by ext n; simp; omega
    rw [this, sum_empty]; norm_num
  · obtain ⟨M, rfl⟩ : ∃ M, x = M + 3 := ⟨x - 3, by omega⟩
    rw [tele]
    have : 0 ≤ 1 / ((M : ℝ) + 2) := by positivity
    have : 0 ≤ 1 / ((M : ℝ) + 3) := by positivity
    linarith

lemma qg_eq (q : ℕ) (hq : oddSqfree q) :
    (q : ℝ) * g q = ∑ t ∈ q.primeFactors.powerset, ∏ p ∈ t, (2 : ℝ) / ((p : ℝ) - 2) := by
  have hqr : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hq.2).symm
    push_cast at this; exact this
  rw [← prod_one_add, hqr]
  unfold g
  rw [← prod_mul_distrib]
  apply prod_congr rfl; intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl; exact (Nat.not_even_iff_odd.mpr hq.1) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hpp.two_le; omega)
  have h4 : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- `Σ_{q≤x} q F(q) ≤ e^{3/2} x` -/
theorem sum_qF_le (x : ℕ) : ∑ q ∈ Icc 1 x, (q : ℝ) * F q ≤ Real.exp (3 / 2) * x := by
  set P := Nat.primesLE x
  set S := (Icc 1 x).filter oddSqfree
  set a : Finset ℕ → ℝ := fun t => ∏ p ∈ t, (2 : ℝ) / ((p : ℝ) - 2)
  have ha : ∀ t ⊆ P, 0 ≤ a t := by
    intro t ht; apply prod_nonneg; intro p hp
    have := (Nat.mem_primesLE.mp (ht hp)).2.two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    exact div_nonneg (by norm_num) (by linarith)
  have hpfP : ∀ q ∈ S, q.primeFactors ⊆ P := by
    intro q hq p hp
    have hq' := mem_filter.mp hq
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.le_of_dvd (by have := (mem_Icc.mp hq'.1).1; omega) (Nat.dvd_of_mem_primeFactors hp)).trans
      (mem_Icc.mp hq'.1).2, Nat.prime_of_mem_primeFactors hp⟩
  -- step 1: rewrite as a sum over divisor-sets
  have h1 : ∑ q ∈ Icc 1 x, (q : ℝ) * F q = ∑ t ∈ P.powerset, a t * (S.filter (fun q => t ⊆ q.primeFactors)).card := by
    have e1 : ∑ q ∈ Icc 1 x, (q : ℝ) * F q = ∑ q ∈ S, ∑ t ∈ P.powerset, if t ⊆ q.primeFactors then a t else 0 := by
      rw [sum_filter]
      apply sum_congr rfl; intro q _
      unfold F
      split_ifs with hq
      · rw [qg_eq q hq, ← sum_filter]
        congr 1
        ext t; simp only [mem_powerset, mem_filter]
        constructor
        · intro ht; exact ⟨ht.trans (hpfP q (mem_filter.mpr ⟨by assumption, hq⟩)), ht⟩
        · exact fun h => h.2
      · simp
    rw [e1, sum_comm]
    apply sum_congr rfl; intro t _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  -- step 2: count multiples
  have h2 : ∀ t ∈ P.powerset, ((S.filter (fun q => t ⊆ q.primeFactors)).card : ℝ) ≤ x / ∏ p ∈ t, (p : ℝ) := by
    intro t ht
    rw [mem_powerset] at ht
    set d := ∏ p ∈ t, p
    have hd0 : 0 < d := prod_pos (fun p hp => (Nat.mem_primesLE.mp (ht hp)).2.pos)
    have hsub : S.filter (fun q => t ⊆ q.primeFactors) ⊆ (Ioc 0 x).filter (fun q => d ∣ q) := by
      intro q hq
      rw [mem_filter] at hq ⊢
      have hq1 := mem_filter.mp hq.1
      refine ⟨mem_Ioc.mpr ⟨by have := (mem_Icc.mp hq1.1).1; omega, (mem_Icc.mp hq1.1).2⟩, ?_⟩
      exact (prod_dvd_prod_of_subset _ _ (fun p => p) hq.2).trans (Nat.prod_primeFactors_dvd q)
    have hc := card_le_card hsub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at hc
    have : ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / d := Nat.cast_div_le
    calc ((S.filter (fun q => t ⊆ q.primeFactors)).card : ℝ) ≤ ((x / d : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ (x : ℝ) / d := this
      _ = x / ∏ p ∈ t, (p : ℝ) := by simp only [d]; push_cast; rfl
  -- step 3: Euler product
  have h3 : ∑ t ∈ P.powerset, a t * (x / ∏ p ∈ t, (p : ℝ)) =
      x * ∏ p ∈ P, (1 + (2 : ℝ) / (((p : ℝ) - 2) * p)) := by
    rw [prod_one_add, mul_sum]
    apply sum_congr rfl; intro t _
    simp only [a]
    rw [show (∏ p ∈ t, (2 : ℝ) / ((p : ℝ) - 2)) * (x / ∏ p ∈ t, (p : ℝ)) =
        x * ((∏ p ∈ t, (2 : ℝ) / ((p : ℝ) - 2)) / ∏ p ∈ t, (p : ℝ)) by ring, ← prod_div_distrib]
    congr 1
    apply prod_congr rfl; intro p _
    rw [div_div]
  have h4 : ∏ p ∈ P, (1 + (2 : ℝ) / (((p : ℝ) - 2) * p)) ≤ Real.exp (3 / 2) := by
    have hnn : ∀ p ∈ P, 0 ≤ (2 : ℝ) / (((p : ℝ) - 2) * p) := by
      intro p hp
      have := (Nat.mem_primesLE.mp hp).2.two_le
      have : (2 : ℝ) ≤ p := by exact_mod_cast this
      exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
    calc ∏ p ∈ P, (1 + (2 : ℝ) / (((p : ℝ) - 2) * p)) ≤ ∏ p ∈ P, Real.exp ((2 : ℝ) / (((p : ℝ) - 2) * p)) := by
          apply prod_le_prod₀ (fun p hp => by linarith [hnn p hp])
          intro p _; rw [add_comm]; exact Real.add_one_le_exp _
      _ = Real.exp (∑ p ∈ P, (2 : ℝ) / (((p : ℝ) - 2) * p)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (3 / 2) := by
          apply Real.exp_le_exp.mpr
          have hsub : P.filter (fun p => 3 ≤ p) ⊆ Icc 3 x := by
            intro p hp; rw [mem_filter, Nat.mem_primesLE] at hp; exact mem_Icc.mpr ⟨hp.2, hp.1.1⟩
          have e : ∑ p ∈ P, (2 : ℝ) / (((p : ℝ) - 2) * p) = ∑ p ∈ P.filter (fun p => 3 ≤ p), (2 : ℝ) / (((p : ℝ) - 2) * p) := by
            rw [sum_filter]; apply sum_congr rfl; intro p hp
            split_ifs with h
            · rfl
            · have := (Nat.mem_primesLE.mp hp).2.two_le
              have : p = 2 := by omega
              subst this; norm_num
          rw [e]
          refine le_trans ?_ (tele_le x)
          refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => ?_))
          · apply sum_congr rfl; intro p hp
            have : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2
            have h5 : (p : ℝ) - 2 ≠ 0 := by linarith
            have h6 : (p : ℝ) ≠ 0 := by linarith
            field_simp; ring
          · have : (3 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
            rw [sub_nonneg]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [h1]
  calc ∑ t ∈ P.powerset, a t * ((S.filter (fun q => t ⊆ q.primeFactors)).card : ℝ)
      ≤ ∑ t ∈ P.powerset, a t * (x / ∏ p ∈ t, (p : ℝ)) :=
        sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (h2 t ht) (ha t (mem_powerset.mp ht)))
    _ = x * ∏ p ∈ P, (1 + (2 : ℝ) / (((p : ℝ) - 2) * p)) := h3
    _ ≤ x * Real.exp (3 / 2) := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **`DyadicMass` holds unconditionally** -/
theorem dyadic_mass : DyadicMass := by
  refine ⟨2 * Real.exp (3 / 2), by positivity, fun j _ => ?_⟩
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  calc ∑ q ∈ Ico (2 ^ j) (2 ^ (j + 1)), F q ≤ ∑ q ∈ (Ico (2 ^ j) (2 ^ (j + 1)) : Finset ℕ), (q : ℝ) * F q / 2 ^ j := by
        apply sum_le_sum; intro q hq
        rw [le_div_iff₀ h2j]
        have : (2 : ℝ) ^ j ≤ q := by exact_mod_cast (mem_Ico.mp hq).1
        nlinarith [F_nonneg q]
    _ = (∑ q ∈ (Ico (2 ^ j) (2 ^ (j + 1)) : Finset ℕ), (q : ℝ) * F q) / 2 ^ j := by rw [sum_div]
    _ ≤ (∑ q ∈ (Icc 1 (2 ^ (j + 1)) : Finset ℕ), (q : ℝ) * F q) / 2 ^ j := by
        apply div_le_div_of_nonneg_right _ h2j.le
        apply sum_le_sum_of_subset_of_nonneg
        · intro q hq; rw [mem_Ico] at hq; rw [mem_Icc]
          exact ⟨le_trans (Nat.one_le_two_pow) hq.1, hq.2.le⟩
        · intro q _ _; exact mul_nonneg (Nat.cast_nonneg _) (F_nonneg q)
    _ ≤ (Real.exp (3 / 2) * (2 ^ (j + 1) : ℕ)) / 2 ^ j := div_le_div_of_nonneg_right (sum_qF_le _) h2j.le
    _ = 2 * Real.exp (3 / 2) := by push_cast; rw [pow_succ]; field_simp

end E7.CollisionCons

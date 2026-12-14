import E2.Quadrature

/-!
# The Poisson functional `L_μ(p) = e^{−μ} Σ_n μⁿ/n! · p(n)` on `ℝ[X]`

`FF j = X(X−1)⋯(X−j+1)`; `Lp μ (FF j) = μ^j` (`Lp_FF`); `Lp μ` is positive definite for `μ > 0`
(`Lp_pd`). `span_family`: any polynomial of degree `≤ n` is a combination of a family `B 0, …, B n`
with `deg B j = j` and nonzero leading coefficients. Kernel proofs.
-/

open Polynomial Finset

namespace Erdos10.E2.Quadrature

/-- `FF j = X(X−1)⋯(X−j+1)`. -/
noncomputable def FF (j : ℕ) : ℝ[X] := ∏ i ∈ range j, (X - C (i : ℝ))

theorem FF_monic (j : ℕ) : (FF j).Monic :=
  monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)

theorem FF_natDegree (j : ℕ) : (FF j).natDegree = j := by
  unfold FF
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

theorem FF_eval (j : ℕ) (x : ℝ) : (FF j).eval x = ∏ i ∈ range j, (x - i) := by
  unfold FF; rw [eval_prod]; simp

/-- Every polynomial of degree `≤ n` is a combination of `B 0, …, B n`. -/
theorem span_family (B : ℕ → ℝ[X]) : ∀ n : ℕ, (∀ j ≤ n, (B j).natDegree = j) →
    (∀ j ≤ n, (B j).leadingCoeff ≠ 0) → ∀ p : ℝ[X], p.natDegree ≤ n →
    ∃ c : ℕ → ℝ, p = ∑ j ∈ range (n + 1), C (c j) * B j := by
  intro n
  induction n with
  | zero =>
    intro hd hl p hp
    obtain ⟨a, rfl⟩ : ∃ a, p = C a := ⟨p.coeff 0, eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)⟩
    have hb0 : (B 0).leadingCoeff ≠ 0 := hl 0 le_rfl
    generalize hb : (B 0).leadingCoeff = b at hb0
    have hB0 : B 0 = C b := by
      rw [← hb]; have := eq_C_of_natDegree_eq_zero (hd 0 le_rfl)
      conv_lhs => rw [this]
      simp [leadingCoeff, hd 0 le_rfl]
    refine ⟨fun _ => a / b, ?_⟩
    simp only [zero_add, range_one, sum_singleton]
    rw [hB0, ← C_mul, div_mul_cancel₀ _ hb0]
  | succ n ih =>
    intro hd hl p hp
    set a := p.coeff (n + 1) / (B (n + 1)).leadingCoeff
    have hp' : (p - C a * B (n + 1)).natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [coeff_sub, coeff_C_mul]
      rcases Nat.lt_or_ge (n + 1) m with h | h
      · have h1 : p.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        have h2 : (B (n + 1)).coeff m = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [hd (n + 1) le_rfl]; exact h)
        rw [h1, h2]; ring
      · have hm' : m = n + 1 := by
          have : n < m := by exact_mod_cast hm
          omega
        subst hm'
        have : (B (n + 1)).coeff (n + 1) = (B (n + 1)).leadingCoeff := by
          rw [leadingCoeff, hd (n + 1) le_rfl]
        rw [this]
        simp only [a]
        field_simp [hl (n + 1) le_rfl]
        ring
    obtain ⟨c, hc⟩ := ih (fun j hj => hd j (by omega)) (fun j hj => hl j (by omega)) _ hp'
    refine ⟨Function.update c (n + 1) a, ?_⟩
    rw [Finset.sum_range_succ]
    have : ∑ j ∈ range (n + 1), C (Function.update c (n + 1) a j) * B j =
        ∑ j ∈ range (n + 1), C (c j) * B j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (by have := Finset.mem_range.mp hj; omega)]
    rw [this, Function.update_self, ← hc]
    ring

/-! ## Series -/

theorem ff_nat_eq (j m : ℕ) :
    (∏ i ∈ range j, (((m + j : ℕ) : ℝ) - i)) = ((m + j).factorial : ℝ) / (m.factorial : ℝ) := by
  induction j generalizing m with
  | zero => simp [div_self (by positivity : (m.factorial : ℝ) ≠ 0)]
  | succ j ih =>
    rw [Finset.prod_range_succ]
    have := ih (m + 1)
    rw [show m + 1 + j = m + (j + 1) by ring] at this
    rw [show (∏ i ∈ range j, (((m + (j + 1) : ℕ) : ℝ) - i)) = ((m + (j + 1)).factorial : ℝ) /
      ((m + 1).factorial : ℝ) from this]
    rw [Nat.factorial_succ m]
    push_cast
    have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

theorem ff_nat_zero (j n : ℕ) (h : n < j) : (∏ i ∈ range j, ((n : ℝ) - i)) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)

theorem summable_FF (μ : ℝ) (j : ℕ) :
    Summable (fun n : ℕ => μ ^ n / (n.factorial : ℝ) * (FF j).eval (n : ℝ)) := by
  rw [← summable_nat_add_iff j]
  have : (fun n : ℕ => μ ^ (n + j) / ((n + j).factorial : ℝ) * (FF j).eval ((n + j : ℕ) : ℝ)) =
      fun n => μ ^ j * (μ ^ n / (n.factorial : ℝ)) := by
    funext n
    rw [FF_eval, ff_nat_eq]
    have h1 : ((n + j).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [this]
  exact (Real.summable_pow_div_factorial μ).mul_left _

theorem tsum_FF (μ : ℝ) (j : ℕ) :
    ∑' n : ℕ, μ ^ n / (n.factorial : ℝ) * (FF j).eval (n : ℝ) = μ ^ j * Real.exp μ := by
  rw [← (summable_FF μ j).sum_add_tsum_nat_add j]
  have h0 : ∑ i ∈ range j, μ ^ i / (i.factorial : ℝ) * (FF j).eval (i : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [FF_eval, ff_nat_zero j i (Finset.mem_range.mp hi), mul_zero]
  rw [h0, zero_add]
  have : (fun n : ℕ => μ ^ (n + j) / ((n + j).factorial : ℝ) * (FF j).eval ((n + j : ℕ) : ℝ)) =
      fun n => μ ^ j * (μ ^ n / (n.factorial : ℝ)) := by
    funext n
    rw [FF_eval, ff_nat_eq]
    have h1 : ((n + j).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  simp only [Nat.cast_add] at this ⊢
  rw [show (fun n : ℕ => μ ^ (n + j) / ((n + j).factorial : ℝ) * (FF j).eval ((n : ℝ) + (j : ℝ))) =
    fun n => μ ^ j * (μ ^ n / (n.factorial : ℝ)) from by
      funext n; have := congrFun this n; simpa using this]
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

theorem summable_poly (μ : ℝ) (p : ℝ[X]) :
    Summable (fun n : ℕ => μ ^ n / (n.factorial : ℝ) * p.eval (n : ℝ)) := by
  obtain ⟨c, hc⟩ := span_family FF p.natDegree (fun j _ => FF_natDegree j)
    (fun j _ => by rw [(FF_monic j).leadingCoeff]; exact one_ne_zero) p le_rfl
  rw [hc]
  simp only [eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
  apply summable_sum
  intro j _
  have := (summable_FF μ j).mul_left (c j)
  refine this.congr (fun n => ?_)
  ring

/-- The Poisson functional. -/
noncomputable def Lp (μ : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := Real.exp (-μ) * ∑' n : ℕ, μ ^ n / (n.factorial : ℝ) * p.eval (n : ℝ)
  map_add' p q := by
    simp only [eval_add, mul_add]
    rw [(summable_poly μ p).tsum_add (summable_poly μ q)]
    ring
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
    have h : ∀ n : ℕ, μ ^ n / (n.factorial : ℝ) * (c * p.eval (n : ℝ)) =
        c * (μ ^ n / (n.factorial : ℝ) * p.eval (n : ℝ)) := fun n => by ring
    simp_rw [h, tsum_mul_left]
    ring

theorem Lp_FF (μ : ℝ) (j : ℕ) : Lp μ (FF j) = μ ^ j := by
  change Real.exp (-μ) * _ = _
  rw [tsum_FF, ← mul_assoc, mul_comm (Real.exp (-μ)), mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, mul_one]

theorem Lp_one (μ : ℝ) : Lp μ 1 = 1 := by
  have := Lp_FF μ 0
  simp only [FF, Finset.range_zero, Finset.prod_empty, pow_zero] at this
  exact this

/-- `Lp μ` is positive definite for `μ > 0`. -/
theorem Lp_pd (μ : ℝ) (hμ : 0 < μ) (q : ℝ[X]) (hq : q ≠ 0) : 0 < Lp μ (q * q) := by
  change 0 < Real.exp (-μ) * _
  apply mul_pos (Real.exp_pos _)
  have hex : ∃ n : ℕ, q.eval (n : ℝ) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hq
    apply eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℝ)) Nat.cast_injective
    intro n; exact h n
  obtain ⟨n, hn⟩ := hex
  apply (summable_poly μ (q * q)).tsum_pos (fun m => by
    rw [eval_mul]; have : 0 ≤ q.eval (m : ℝ) * q.eval (m : ℝ) := mul_self_nonneg _
    positivity) n
  rw [eval_mul]
  have : 0 < q.eval (n : ℝ) * q.eval (n : ℝ) := mul_self_pos.mpr hn
  positivity

end Erdos10.E2.Quadrature

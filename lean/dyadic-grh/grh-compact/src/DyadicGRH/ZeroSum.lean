import DyadicGRH.ZeroInterface

/-!
# Finite zero sums on the critical line

From the uniform unit-strip count `PrimitiveLocalCount` we get, for every primitive nonprincipal
dyadic character `χ` and every `T ≥ 2`:

* the critical-line zeros with `|Im s| ≤ T` form a finite set (`lineZeros_finite`);
* `∑_{ρ} zeroMult χ ρ / ‖ρ‖ ≤ A · log (q (T+2)) · log (T+2)` with `A` uniform
  (`zeroSum_bound`).

The proof covers `[-T, T]` by the unit strips `[n, n+1]` and `[-(n+1), -n]`, `n < ⌈T⌉ + 1`.
On the pair of strips with index `n` every zero has `‖ρ‖ ≥ (n+1)/3`, so the weighted sum is at
most a harmonic sum times the uniform strip count. Only finite sums are used.
-/

namespace DyadicGRH

open Complex Finset

noncomputable section

/-- a point with `|Re s| ≥ 1/2` and `|Im s| ≥ n` has norm at least `(n+1)/3` -/
lemma norm_ge_of_line {s : ℂ} (hre : 1 / 2 ≤ |s.re|) (n : ℕ) (hn : (n : ℝ) ≤ |s.im|) :
    ((n : ℝ) + 1) / 3 ≤ ‖s‖ := by
  have h1 := Complex.abs_im_le_norm s
  have h2 := Complex.abs_re_le_norm s
  linarith

/-- the logarithmic scale at a nearby height is at most twice the scale at `T` -/
lemma logScale_le_two_mul (Q : ℝ) (hQ : 1 ≤ Q) (T t : ℝ) (hT : 2 ≤ T) (ht : |t| ≤ T + 2) :
    Real.log (Q * (|t| + 2)) ≤ 2 * Real.log (Q * (T + 2)) := by
  have hpos : (0 : ℝ) < Q * (T + 2) := by nlinarith
  have h2 : (2 : ℝ) ≤ Q * (T + 2) := by nlinarith
  calc Real.log (Q * (|t| + 2)) ≤ Real.log (Q * (T + 2) * 2) := by
        apply Real.log_le_log (by have := abs_nonneg t; nlinarith)
        have : (|t| + 2 : ℝ) ≤ (T + 2) * 2 := by linarith
        nlinarith
    _ = Real.log (Q * (T + 2)) + Real.log 2 := Real.log_mul hpos.ne' (by norm_num)
    _ ≤ 2 * Real.log (Q * (T + 2)) := by
        have := Real.log_le_log (by norm_num) h2
        linarith

lemma one_le_log_add_two (T : ℝ) (hT : 2 ≤ T) : 1 ≤ Real.log (T + 2) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- harmonic sum bound in real form -/
lemma sum_inv_succ_le (M : ℕ) :
    ∑ n ∈ range M, (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 + Real.log M := by
  have h := harmonic_le_one_add_log M
  have e : ((harmonic M : ℚ) : ℝ) = ∑ n ∈ range M, (1 : ℝ) / ((n : ℝ) + 1) := by
    simp [harmonic]
  linarith

/-- sum over a `biUnion` of a nonnegative function is at most the sum of the sums -/
lemma sum_biUnion_le_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ℕ) (P : ℕ → Finset ι)
    (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion P, f x ≤ ∑ n ∈ s, ∑ x ∈ P n, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := P a) (s₂ := s.biUnion P) (f := f)
    have hi : 0 ≤ ∑ x ∈ P a ∩ s.biUnion P, f x := Finset.sum_nonneg (fun x _ => hf x)
    linarith

/-- the points of `Z` with imaginary part in `[a, b]` -/
def strip (Z : Set ℂ) (a b : ℝ) : Set ℂ := {s | s ∈ Z ∧ a ≤ s.im ∧ s.im ≤ b}

/-- **Generic finite-fiber zero sum.** Let `Z` be a set of points with `|Re s| ≥ 1/2` and `m` a
nonnegative weight. If every unit strip `t ≤ Im s ≤ t + 1` of `Z` is a finite set of total
weight at most `C log (Q (|t|+2))`, then `Z ∩ {|Im s| ≤ T}` is an explicit finite set with
`∑ m(ρ)/‖ρ‖ ≤ 24 C log (Q (T+2)) log (T+2)` for `T ≥ 2`. -/
theorem strip_sum_bound (Z : Set ℂ) (hZ : ∀ s ∈ Z, 1 / 2 ≤ |s.re|) (m : ℂ → ℝ)
    (hm : ∀ s, 0 ≤ m s) (C Q : ℝ) (hC0 : 0 ≤ C) (hQ : 1 ≤ Q)
    (hloc : ∀ t : ℝ, ∃ S : Finset ℂ, (↑S : Set ℂ) = strip Z t (t + 1) ∧
      (∑ s ∈ S, m s) ≤ C * Real.log (Q * (|t| + 2)))
    (T : ℝ) (hT : 2 ≤ T) :
    ∃ S : Finset ℂ, (↑S : Set ℂ) = strip Z (-T) T ∧
      (∑ s ∈ S, m s / ‖s‖) ≤ 24 * C * Real.log (Q * (T + 2)) * Real.log (T + 2) := by
  classical
  choose F hF hFsum using hloc
  have memF : ∀ (t : ℝ) (s : ℂ), s ∈ F t ↔ (s ∈ Z ∧ t ≤ s.im ∧ s.im ≤ t + 1) := by
    intro t s; rw [← Finset.mem_coe, hF t]; rfl
  set L : ℝ := Real.log (Q * (T + 2)) with hL
  set M : ℕ := ⌈T⌉₊ + 1 with hM
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hceil : (⌈T⌉₊ : ℝ) < T + 1 := Nat.ceil_lt_add_one hT0
  set P : ℕ → Finset ℂ := fun n => F (n : ℝ) ∪ F (-((n : ℝ) + 1)) with hP
  refine ⟨((range M).biUnion P).filter (fun s => -T ≤ s.im ∧ s.im ≤ T), ?_, ?_⟩
  · ext s
    simp only [Finset.coe_filter, Finset.mem_biUnion, Finset.mem_range, hP, Finset.mem_union,
      memF, strip, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨n, -, (⟨hz, -, -⟩ | ⟨hz, -, -⟩)⟩, h1, h2⟩ <;> exact ⟨hz, h1, h2⟩
    · rintro ⟨hz, h1, h2⟩
      refine ⟨?_, h1, h2⟩
      rcases le_or_gt 0 s.im with h0 | h0
      · refine ⟨⌊s.im⌋₊, ?_, Or.inl ⟨hz, Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩⟩
        have a := Nat.floor_le_floor (a := s.im) (b := T) h2
        have b := Nat.floor_le_ceil T
        omega
      · have hn0 : 0 ≤ -s.im := by linarith
        refine ⟨⌊-s.im⌋₊, ?_, Or.inr ⟨hz, ?_, ?_⟩⟩
        · have a := Nat.floor_le_floor (a := -s.im) (b := T) (by linarith)
          have b := Nat.floor_le_ceil T
          omega
        · have := Nat.lt_floor_add_one (-s.im); linarith
        · have := Nat.floor_le hn0; linarith
  · set f : ℂ → ℝ := fun s => m s / ‖s‖ with hf
    have fnn : ∀ s, 0 ≤ f s := fun s => by simp only [hf]; have := hm s; positivity
    have hLnn : 0 ≤ L := by
      simp only [hL]
      apply Real.log_nonneg
      nlinarith
    -- weight on the pair of strips `n`
    have hcount : ∀ n ∈ range M, ∑ s ∈ P n, m s ≤ 4 * C * L := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hn' : (n : ℝ) ≤ ⌈T⌉₊ := by exact_mod_cast (show n ≤ ⌈T⌉₊ by omega)
      have hu := Finset.sum_union_inter (s₁ := F (n : ℝ)) (s₂ := F (-((n : ℝ) + 1))) (f := m)
      have hi : 0 ≤ ∑ s ∈ F (n : ℝ) ∩ F (-((n : ℝ) + 1)), m s :=
        Finset.sum_nonneg (fun s _ => hm s)
      have h1 : C * Real.log (Q * (|(n : ℝ)| + 2)) ≤ C * (2 * L) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        apply logScale_le_two_mul Q hQ T _ hT
        rw [abs_of_nonneg (by positivity)]; linarith
      have h2 : C * Real.log (Q * (|-((n : ℝ) + 1)| + 2)) ≤ C * (2 * L) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        apply logScale_le_two_mul Q hQ T _ hT
        rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
      have := hFsum (n : ℝ)
      have := hFsum (-((n : ℝ) + 1))
      simp only [hP]
      linarith
    have hweight : ∀ n ∈ range M, ∑ s ∈ P n, f s ≤ 3 / ((n : ℝ) + 1) * (4 * C * L) := by
      intro n hn
      have hpt : ∀ s ∈ P n, f s ≤ 3 / ((n : ℝ) + 1) * m s := by
        intro s hs
        simp only [hP, Finset.mem_union, memF] at hs
        have hre : 1 / 2 ≤ |s.re| := by rcases hs with h | h <;> exact hZ s h.1
        have him : (n : ℝ) ≤ |s.im| := by
          rcases hs with ⟨-, h1, -⟩ | ⟨-, -, h2⟩
          · exact h1.trans (le_abs_self _)
          · have : (n : ℝ) ≤ -s.im := by linarith
            exact this.trans (neg_le_abs _)
        have hns := norm_ge_of_line hre n him
        have hpos : (0 : ℝ) < ((n : ℝ) + 1) / 3 := by positivity
        simp only [hf]
        calc m s / ‖s‖ ≤ m s / (((n : ℝ) + 1) / 3) :=
              div_le_div_of_nonneg_left (hm s) hpos hns
          _ = 3 / ((n : ℝ) + 1) * m s := by field_simp
      calc ∑ s ∈ P n, f s ≤ ∑ s ∈ P n, 3 / ((n : ℝ) + 1) * m s := Finset.sum_le_sum hpt
        _ = 3 / ((n : ℝ) + 1) * ∑ s ∈ P n, m s := by rw [Finset.mul_sum]
        _ ≤ 3 / ((n : ℝ) + 1) * (4 * C * L) :=
            mul_le_mul_of_nonneg_left (hcount n hn) (by positivity)
    have hlogM : Real.log M ≤ Real.log (T + 2) := by
      have hMpos : (0 : ℝ) < M := by positivity
      apply Real.log_le_log hMpos
      simp only [hM]; push_cast; linarith
    have hlog1 := one_le_log_add_two T hT
    have hharm := sum_inv_succ_le M
    calc ∑ s ∈ ((range M).biUnion P).filter (fun s => -T ≤ s.im ∧ s.im ≤ T), f s
        ≤ ∑ s ∈ (range M).biUnion P, f s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun s _ _ => fnn s)
      _ ≤ ∑ n ∈ range M, ∑ s ∈ P n, f s := sum_biUnion_le_of_nonneg _ _ _ fnn
      _ ≤ ∑ n ∈ range M, 3 / ((n : ℝ) + 1) * (4 * C * L) := Finset.sum_le_sum hweight
      _ = 12 * C * L * ∑ n ∈ range M, (1 : ℝ) / ((n : ℝ) + 1) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
      _ ≤ 12 * C * L * (2 * Real.log (T + 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = 24 * C * L * Real.log (T + 2) := by ring

lemma lineZeros_eq_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b : ℝ) :
    lineZeros χ a b = strip {s | s.re = 1 / 2 ∧ χ.LFunction s = 0} a b := by
  ext s; simp only [lineZeros, strip, Set.mem_ofPred_eq]; tauto

/-- **Zero sum.** Under the uniform local count, the critical-line zeros with `|Im| ≤ T` form an
explicit finite set, and `∑ zeroMult / ‖ρ‖ ≪ log (q (T+2)) · log (T+2)`, uniformly over
primitive nonprincipal dyadic characters and `T ≥ 2`. -/
theorem zeroSum_bound (h : PrimitiveLocalCount) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : ℕ), 0 < k → ∀ χ : DirichletCharacter ℂ (dyadic k),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 2 ≤ T → ∃ S : Finset ℂ,
        (↑S : Set ℂ) = lineZeros χ (-T) T ∧
        (∑ s ∈ S, (zeroMult χ s : ℝ) / ‖s‖) ≤
          A * zeroScale (dyadic k) T * Real.log (T + 2) := by
  obtain ⟨C, hC0, hC⟩ := h
  refine ⟨24 * C, by positivity, ?_⟩
  intro k hk χ hprim hne T hT
  have hq : (1 : ℝ) ≤ (dyadic k : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  obtain ⟨S, hS, hsum⟩ := strip_sum_bound {s | s.re = 1 / 2 ∧ χ.LFunction s = 0}
    (fun s hs => by
      simp only [Set.mem_ofPred_eq] at hs
      rw [hs.1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
    (fun s => (zeroMult χ s : ℝ)) (fun s => by positivity) C _ hC0 hq
    (fun t => by
      obtain ⟨S, hS, hs⟩ := hC k hk χ hprim hne t
      exact ⟨S, by rw [hS, lineZeros_eq_strip], hs⟩) T hT
  refine ⟨S, by rw [hS, lineZeros_eq_strip], ?_⟩
  have e : zeroScale (dyadic k) T = Real.log ((dyadic k : ℝ) * (T + 2)) := by
    unfold zeroScale; rw [abs_of_nonneg (by linarith)]
  rw [e]; exact hsum

/-- **Finiteness.** The critical-line zeros with `|Im| ≤ T` form a finite set. -/
theorem lineZeros_finite (h : PrimitiveLocalCount) (k : ℕ) (hk : 0 < k)
    (χ : DirichletCharacter ℂ (dyadic k)) (hprim : χ.IsPrimitive) (hne : χ ≠ 1) (T : ℝ)
    (hT : 2 ≤ T) : (lineZeros χ (-T) T).Finite := by
  obtain ⟨A, -, hA⟩ := zeroSum_bound h
  obtain ⟨S, hS, -⟩ := hA k hk χ hprim hne T hT
  rw [← hS]; exact S.finite_toSet

end
end DyadicGRH

import E6.Variance

/-!
# Bounding `c_e` on a range of moduli

For odd squarefree `e ≤ Y`, `∏_{q ∣ e} (q/(q-1))² ≤ ∏_{j < k} (p_j/(p_j-1))²` where `p_0 = 3, p_1 = 5, …`
are the odd primes in order and `k` is the largest number with `p_0 ⋯ p_{k-1} ≤ Y`. Hence
`c_e = ∏_{q ∣ e}(q-1)^{-2} ≤ R(Y)/e²`.
-/

open Finset

namespace Erdos10.Delta10

open Erdos10.Variance

/-- Odd primes. -/
def IsOddPrime (p : ℕ) : Prop := p.Prime ∧ p ≠ 2

instance : DecidablePred IsOddPrime := fun p => inferInstanceAs (Decidable (p.Prime ∧ p ≠ 2))

lemma infinite_oddPrime : {p | IsOddPrime p}.Infinite := by
  have h := Nat.infinite_setOfPred_prime
  have : {p | IsOddPrime p} = {p | p.Prime} \ {2} := by
    ext p; simp only [Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff]; rfl
  rw [this]; exact h.sdiff (Set.finite_singleton 2)

/-- The `j`-th odd prime (`op 0 = 3`). -/
noncomputable def op (j : ℕ) : ℕ := Nat.nth IsOddPrime j

lemma op_spec (j : ℕ) : IsOddPrime (op j) := Nat.nth_mem_of_infinite infinite_oddPrime j

lemma three_le_op (j : ℕ) : 3 ≤ op j := by
  obtain ⟨hp, h2⟩ := op_spec j
  have := hp.two_le
  rcases Nat.lt_or_ge (op j) 3 with h | h
  · interval_cases (op j) <;> simp_all
  · exact h

lemma op_strictMono : StrictMono op := Nat.nth_strictMono infinite_oddPrime

/-- The maximum of a `k`-element set of odd primes is at least `op (k-1)`. -/
lemma op_le_of_max (P : Finset ℕ) (hP : ∀ q ∈ P, IsOddPrime q) {M : ℕ} (hM : ∀ q ∈ P, q ≤ M)
    (hne : P.Nonempty) : op (P.card - 1) ≤ M := by
  have hsub : P ⊆ (range (M + 1)).filter IsOddPrime := fun q hq => by
    simp only [mem_filter, mem_range]; exact ⟨Nat.lt_succ_of_le (hM q hq), hP q hq⟩
  have hc : P.card ≤ Nat.count IsOddPrime (M + 1) := by
    rw [Nat.count_eq_card_filter_range]; exact card_le_card hsub
  have hpos : 0 < P.card := card_pos.mpr hne
  have := Nat.nth_lt_of_lt_count (p := IsOddPrime) (n := M + 1) (k := P.card - 1) (by omega)
  unfold op; omega

/-- For `f` antitone and nonnegative on `[3, ∞)`, `∏_{q ∈ P} f(q) ≤ ∏_{j < |P|} f(op j)`. -/
lemma prod_le_prod_op (f : ℕ → ℝ) (hf0 : ∀ x, 3 ≤ x → 0 ≤ f x)
    (hfa : ∀ x y, 3 ≤ x → x ≤ y → f y ≤ f x) :
    ∀ P : Finset ℕ, (∀ q ∈ P, IsOddPrime q) → ∏ q ∈ P, f q ≤ ∏ j ∈ range P.card, f (op j) := by
  intro P
  induction P using Finset.induction_on_max with
  | empty => intro _; simp
  | insert M R hM ih =>
    intro hP
    have hMnot : M ∉ R := fun h => lt_irrefl M (hM M h)
    rw [prod_insert hMnot, card_insert_of_notMem hMnot, prod_range_succ]
    have hR : ∀ q ∈ R, IsOddPrime q := fun q hq => hP q (mem_insert_of_mem hq)
    have h3 : ∀ q ∈ insert M R, 3 ≤ q := fun q hq => by
      obtain ⟨hp, h2⟩ := hP q hq
      have := hp.two_le
      rcases Nat.lt_or_ge q 3 with h | h
      · interval_cases q <;> simp_all
      · exact h
    have hle : op R.card ≤ M := by
      have := op_le_of_max (insert M R) hP (M := M)
        (fun q hq => by
          rcases mem_insert.mp hq with h | h
          · exact h.le
          · exact (hM q h).le) (insert_nonempty M R)
      rwa [card_insert_of_notMem hMnot, Nat.add_sub_cancel] at this
    have hfM : f M ≤ f (op R.card) := hfa _ _ (three_le_op _) hle
    have hRprod := ih hR
    have hp0 : 0 ≤ ∏ q ∈ R, f q := prod_nonneg (fun q hq => hf0 q (h3 q (mem_insert_of_mem hq)))
    have hop0 : 0 ≤ f (op R.card) := hf0 _ (three_le_op _)
    calc f M * ∏ q ∈ R, f q ≤ f (op R.card) * ∏ j ∈ range R.card, f (op j) :=
          mul_le_mul hfM hRprod hp0 hop0
      _ = (∏ j ∈ range R.card, f (op j)) * f (op R.card) := mul_comm _ _

/-- `∏_{j < |P|} op j ≤ ∏_{q ∈ P} q` for a set of odd primes. -/
lemma prod_op_le_prod (P : Finset ℕ) (hP : ∀ q ∈ P, IsOddPrime q) :
    ∏ j ∈ range P.card, op j ≤ ∏ q ∈ P, q := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert M R hM ih =>
    have hMnot : M ∉ R := fun h => lt_irrefl M (hM M h)
    rw [prod_insert hMnot, card_insert_of_notMem hMnot, prod_range_succ]
    have hR : ∀ q ∈ R, IsOddPrime q := fun q hq => hP q (mem_insert_of_mem hq)
    have hle : op R.card ≤ M := by
      have := op_le_of_max (insert M R) hP (M := M)
        (fun q hq => by
          rcases mem_insert.mp hq with h | h
          · exact h.le
          · exact (hM q h).le) (insert_nonempty M R)
      rwa [card_insert_of_notMem hMnot, Nat.add_sub_cancel] at this
    calc (∏ j ∈ range R.card, op j) * op R.card ≤ (∏ q ∈ R, q) * M :=
          Nat.mul_le_mul (ih hR) hle
      _ = M * ∏ q ∈ R, q := mul_comm _ _

/-- `R(k) = ∏_{j<k} (op j/(op j - 1))²`. -/
noncomputable def Rk (k : ℕ) : ℝ := ∏ j ∈ range k, ((op j : ℝ) / ((op j : ℝ) - 1)) ^ 2

/-- **The `c_e` bound.** If `e` is odd and squarefree and `∏_{j ≤ k} op j > e`, then
`c_e · e² ≤ R(k)`. -/
theorem cc_mul_sq_le {e k : ℕ} (he : Odd e) (hsq : Squarefree e)
    (hk : e < ∏ j ∈ range (k + 1), op j) : cc e * (e : ℝ) ^ 2 ≤ Rk k := by
  set P := e.primeFactors with hPdef
  have hP : ∀ q ∈ P, IsOddPrime q := fun q hq => by
    have hq' := Nat.prime_of_mem_primeFactors hq
    refine ⟨hq', fun h2 => ?_⟩
    subst h2
    have := Nat.dvd_of_mem_primeFactors hq
    exact (Nat.not_even_iff_odd.mpr he) (even_iff_two_dvd.mpr this)
  have he0 : e ≠ 0 := by rintro rfl; exact absurd he (by decide)
  have hprod : ∏ q ∈ P, q = e := Nat.prod_primeFactors_of_squarefree hsq
  -- `|P| ≤ k`
  have hcard : P.card ≤ k := by
    by_contra h
    rw [not_le] at h
    have h1 := prod_op_le_prod P hP
    rw [hprod] at h1
    have h2 : ∏ j ∈ range (k + 1), op j ≤ ∏ j ∈ range P.card, op j :=
      prod_le_prod_of_subset_of_one_le (range_subset_range.mpr h)
        (fun j _ _ => by have := three_le_op j; omega)
    omega
  -- rewrite `c_e · e²`
  have hq1 : ∀ q ∈ P, (1 : ℝ) < q := fun q hq => by
    have := (hP q hq).1.two_le; exact_mod_cast (by omega : 1 < q)
  have hcc : cc e * (e : ℝ) ^ 2 = ∏ q ∈ P, ((q : ℝ) / ((q : ℝ) - 1)) ^ 2 := by
    unfold cc
    rw [← hPdef]
    have : (e : ℝ) ^ 2 = ∏ q ∈ P, ((q : ℝ)) ^ 2 := by
      rw [prod_pow, ← Nat.cast_prod, hprod]
    rw [this, ← prod_mul_distrib]
    refine prod_congr rfl (fun q hq => ?_)
    have := hq1 q hq
    have hne : (q : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [hcc]
  set f : ℕ → ℝ := fun x => ((x : ℝ) / ((x : ℝ) - 1)) ^ 2
  have hf0 : ∀ x, 3 ≤ x → 0 ≤ f x := fun x _ => by positivity
  have hf1 : ∀ x, 3 ≤ x → 1 ≤ f x := fun x hx => by
    have hx' : (3 : ℝ) ≤ x := by exact_mod_cast hx
    simp only [f]
    rw [one_le_sq_iff_one_le_abs, abs_of_pos (by apply div_pos <;> linarith)]
    rw [le_div_iff₀ (by linarith)]; linarith
  have hfa : ∀ x y, 3 ≤ x → x ≤ y → f y ≤ f x := fun x y hx hxy => by
    have hx' : (3 : ℝ) ≤ x := by exact_mod_cast hx
    have hy' : (x : ℝ) ≤ y := by exact_mod_cast hxy
    simp only [f]
    apply pow_le_pow_left₀ (by apply div_nonneg <;> linarith)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  calc ∏ q ∈ P, f q ≤ ∏ j ∈ range P.card, f (op j) := prod_le_prod_op f hf0 hfa P hP
    _ ≤ ∏ j ∈ range k, f (op j) := by
        rw [← prod_range_mul_prod_Ico (fun j => f (op j)) hcard]
        have h1 : (1 : ℝ) ≤ ∏ j ∈ Ico P.card k, f (op j) :=
          one_le_prod₀ (fun j _ => hf1 _ (three_le_op j))
        have h0 : 0 ≤ ∏ j ∈ range P.card, f (op j) := prod_nonneg (fun j _ => hf0 _ (three_le_op j))
        nlinarith
    _ = Rk k := rfl

/-! ## The odd primes below 72 -/

set_option maxRecDepth 100000 in
lemma op_values : op 0 = 3 ∧ op 1 = 5 ∧ op 2 = 7 ∧ op 3 = 11 ∧ op 4 = 13 ∧ op 5 = 17 ∧ op 6 = 19 ∧
    op 7 = 23 ∧ op 8 = 29 ∧ op 9 = 31 ∧ op 10 = 37 ∧ op 11 = 41 ∧ op 12 = 43 ∧ op 13 = 47 ∧
    op 14 = 53 ∧ op 15 = 59 ∧ op 16 = 61 ∧ op 17 = 67 ∧ op 18 = 71 := by
  have h : ∀ n, IsOddPrime n → op (Nat.count IsOddPrime n) = n := fun n hn => Nat.nth_count hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | exact (show Nat.count IsOddPrime 3 = 0 by decide) ▸ h 3 (by decide)
  | exact (show Nat.count IsOddPrime 5 = 1 by decide) ▸ h 5 (by decide)
  | exact (show Nat.count IsOddPrime 7 = 2 by decide) ▸ h 7 (by decide)
  | exact (show Nat.count IsOddPrime 11 = 3 by decide) ▸ h 11 (by decide)
  | exact (show Nat.count IsOddPrime 13 = 4 by decide) ▸ h 13 (by decide)
  | exact (show Nat.count IsOddPrime 17 = 5 by decide) ▸ h 17 (by decide)
  | exact (show Nat.count IsOddPrime 19 = 6 by decide) ▸ h 19 (by decide)
  | exact (show Nat.count IsOddPrime 23 = 7 by decide) ▸ h 23 (by decide)
  | exact (show Nat.count IsOddPrime 29 = 8 by decide) ▸ h 29 (by decide)
  | exact (show Nat.count IsOddPrime 31 = 9 by decide) ▸ h 31 (by decide)
  | exact (show Nat.count IsOddPrime 37 = 10 by decide) ▸ h 37 (by decide)
  | exact (show Nat.count IsOddPrime 41 = 11 by decide) ▸ h 41 (by decide)
  | exact (show Nat.count IsOddPrime 43 = 12 by decide) ▸ h 43 (by decide)
  | exact (show Nat.count IsOddPrime 47 = 13 by decide) ▸ h 47 (by decide)
  | exact (show Nat.count IsOddPrime 53 = 14 by decide) ▸ h 53 (by decide)
  | exact (show Nat.count IsOddPrime 59 = 15 by decide) ▸ h 59 (by decide)
  | exact (show Nat.count IsOddPrime 61 = 16 by decide) ▸ h 61 (by decide)
  | exact (show Nat.count IsOddPrime 67 = 17 by decide) ▸ h 67 (by decide)
  | exact (show Nat.count IsOddPrime 71 = 18 by decide) ▸ h 71 (by decide)

end Erdos10.Delta10

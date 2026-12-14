import E7.FL2Aux

/-!
# E7 / 8.3 conjunct 2, piece P4a: singular series versus the local density at `P_z`

* `twin_le`: the twin-prime constant `C₂ = ∏'_{p odd} (1 − 1/(p−1)²)` (E1's `twinConstant`) is at most
  every finite partial product (the product converges: `Σ log(1 − 1/(p−1)²)` is summable);
* `ld Q x = 2·cpair(x)/(V²P)` is the local density of a shift difference `x` at the primes of `Q`;
  `ld_eq`: `ld = 2 Π_{q∈Q}(1 − 1/(q−1)²) Σ_{d ∣ x, d ∣ P} w(d)`;
* `sing_sub_ld_le`: `𝔖(x) − ld(x) ≤ 2C₂ Σ_{d ∣ x odd squarefree, d ∤ P} w(d)`.
-/

open Finset Filter Real

namespace E7.FL2

open Erdos10.Variance

/-! ### the twin-prime constant -/

lemma twin_term_pos (p : Erdos10.E1.OddPrime) : 0 < 1 - 1 / ((p.val : ℝ) - 1) ^ 2 := by
  have h3 : (3 : ℝ) ≤ p.val := by exact_mod_cast p.2.2
  have : 1 / ((p.val : ℝ) - 1) ^ 2 < 1 := by
    rw [div_lt_one (by nlinarith)]; nlinarith
  linarith

lemma twin_summable : Summable (fun p : Erdos10.E1.OddPrime => Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) := by
  have hs : Summable (fun p : Erdos10.E1.OddPrime => -(1 / ((p.val : ℝ) - 1) ^ 2)) := by
    apply Summable.neg
    have h4 : Summable (fun n : ℕ => 4 / (n : ℝ) ^ 2) := by
      have := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)).mul_left 4
      exact this.congr (fun n => mul_one_div 4 _)
    have hinj : Function.Injective (fun p : Erdos10.E1.OddPrime => p.val) := fun a b h => Subtype.ext h
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) (h4.comp_injective hinj)
    have h3 : (3 : ℝ) ≤ p.val := by exact_mod_cast p.2.2
    simp only [Function.comp]
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith
  have := Real.summable_log_one_add_of_summable hs
  simpa [sub_eq_add_neg] using this

lemma twin_eq_exp : Erdos10.E1.twinConstant =
    Real.exp (∑' p : Erdos10.E1.OddPrime, Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) := by
  unfold Erdos10.E1.twinConstant
  rw [Real.rexp_tsum_eq_tprod (fun p => twin_term_pos p) twin_summable]

lemma twin_nonneg : 0 ≤ Erdos10.E1.twinConstant := by rw [twin_eq_exp]; exact (Real.exp_pos _).le

/-- `C₂ ≤ Π_{q∈Q} (1 − 1/(q−1)²)` for every finite set `Q` of odd primes -/
lemma twin_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 2 < q) :
    Erdos10.E1.twinConstant ≤ ∏ q ∈ Q, (1 - 1 / ((q : ℝ) - 1) ^ 2) := by
  rw [twin_eq_exp]
  set f : Erdos10.E1.OddPrime → ℝ := fun p => Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2)
  have hf0 : ∀ p, f p ≤ 0 := fun p => by
    apply Real.log_nonpos (twin_term_pos p).le
    have : 0 ≤ 1 / ((p.val : ℝ) - 1) ^ 2 := by positivity
    linarith
  set Q' : Finset Erdos10.E1.OddPrime := Q.attach.map ⟨fun q => ⟨q.1, hQ q.1 q.2⟩, by
    intro a b h; apply Subtype.ext; have := congrArg (fun p : Erdos10.E1.OddPrime => p.val) h; simpa using this⟩
  have hle : ∑' p, f p ≤ ∑ p ∈ Q', f p := by
    have := twin_summable.neg.sum_le_tsum Q' (fun p _ => neg_nonneg.mpr (hf0 p))
    rw [tsum_neg, sum_neg_distrib] at this
    linarith
  have hprod : ∑ p ∈ Q', f p = ∑ q ∈ Q, Real.log (1 - 1 / ((q : ℝ) - 1) ^ 2) := by
    simp only [Q', sum_map, Function.Embedding.coeFn_mk, f]
    exact sum_attach Q (fun q => Real.log (1 - 1 / ((q : ℝ) - 1) ^ 2))
  calc Real.exp (∑' p, f p) ≤ Real.exp (∑ q ∈ Q, Real.log (1 - 1 / ((q : ℝ) - 1) ^ 2)) := by
        rw [← hprod]; exact Real.exp_le_exp.mpr hle
    _ = ∏ q ∈ Q, (1 - 1 / ((q : ℝ) - 1) ^ 2) := by
        rw [Real.exp_sum]
        apply prod_congr rfl; intro q hq
        apply Real.exp_log
        have h3 : (3 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).2
        have : 1 / ((q : ℝ) - 1) ^ 2 < 1 := by rw [div_lt_one (by nlinarith)]; nlinarith
        linarith

/-! ### local density -/

/-- `cpair(x) = Π_{q∈Q} (q − 1 if q ∣ x else q − 2)` -/
noncomputable def cpair (Q : Finset ℕ) (x : ℤ) : ℝ :=
  ∏ q ∈ Q, (if (q : ℤ) ∣ x then (q : ℝ) - 1 else (q : ℝ) - 2)

/-- the local density `ld(x) = 2·cpair(x)/(V²P)` -/
noncomputable def ld (Q : Finset ℕ) (x : ℤ) : ℝ := 2 * cpair Q x / (VV Q ^ 2 * (PP Q : ℝ))

lemma ld_eq (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 2 < q) (x : ℤ) :
    ld Q x = 2 * (∏ q ∈ Q, (1 - 1 / ((q : ℝ) - 1) ^ 2)) *
      ∏ q ∈ Q.filter (fun q : ℕ => (q : ℤ) ∣ x), (1 + 1 / ((q : ℝ) - 2)) := by
  unfold ld cpair VV PP
  rw [prod_filter]
  push_cast
  rw [← prod_pow, ← prod_mul_distrib, mul_assoc, ← prod_mul_distrib, mul_div_assoc]
  congr 1
  rw [← prod_div_distrib]
  apply prod_congr rfl; intro q hq
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).2
  have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (q : ℝ) - 2 ≠ 0 := by linarith
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  split_ifs <;> field_simp <;> ring

/-- the divisors `d ∣ x` that are odd, squarefree and divide `P` -/
lemma prod_filter_eq_sum (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 2 < q) (x : ℤ) (hx : x ≠ 0) :
    ∏ q ∈ Q.filter (fun q : ℕ => (q : ℤ) ∣ x), (1 + 1 / ((q : ℝ) - 2)) =
      ∑ d ∈ x.natAbs.divisors.filter (fun d => (Odd d ∧ Squarefree d) ∧ d ∣ PP Q), ww d := by
  rw [prod_one_add]
  set S := Q.filter (fun q : ℕ => (q : ℤ) ∣ x)
  have hSp : ∀ q ∈ S, q.Prime := fun q hq => (hQ q (mem_filter.mp hq).1).1
  apply sum_nbij' (fun T => ∏ q ∈ T, q) (fun d => d.primeFactors)
  · intro T hT
    rw [mem_powerset] at hT
    have hTp : ∀ q ∈ T, q.Prime := fun q hq => hSp q (hT hq)
    rw [mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, Int.natAbs_ne_zero.mpr hx⟩, ⟨?_, ?_⟩, ?_⟩
    · -- product of distinct primes dividing x divides x
      apply Finset.prod_primes_dvd
      · intro q hq; exact (Nat.prime_iff.mp (hTp q hq))
      · intro q hq
        have := (mem_filter.mp (hT hq)).2
        exact Int.natCast_dvd.mp this
    · apply Finset.prod_induction (fun q => q) Odd (fun a b ha hb => ha.mul hb) odd_one
      intro q hq
      exact (hTp q hq).odd_of_ne_two (ne_of_gt (hQ q (mem_filter.mp (hT hq)).1).2)
    · apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro a ha b hb hab
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hTp a ha) (hTp b hb)).mpr hab)
      · intro i hi; exact (hTp i hi).prime.squarefree
    · exact Finset.prod_dvd_prod_of_subset _ _ _ (fun q hq => (mem_filter.mp (hT hq)).1)
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    rw [mem_powerset]
    intro q hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    simp only [S, mem_filter]
    refine ⟨?_, ?_⟩
    · have hqP : q ∣ PP Q := hqd.trans hd.2.2
      obtain ⟨q', hq', hqq'⟩ := hqp.prime.exists_mem_finset_dvd hqP
      rw [(Nat.prime_dvd_prime_iff_eq hqp (hQ q' hq').1).mp hqq']; exact hq'
    · exact Int.natCast_dvd.mpr (hqd.trans hd.1.1)
  · intro T hT
    rw [mem_powerset] at hT
    exact Nat.primeFactors_prod (fun q hq => hSp q (hT hq))
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    exact Nat.prod_primeFactors_of_squarefree hd.2.1.2
  · intro T hT
    simp only [mem_powerset] at hT
    unfold ww
    rw [Nat.primeFactors_prod (fun q hq => hSp q (hT hq))]
    apply prod_congr rfl; intro q _; rw [one_div]

lemma ww_nonneg' {e : ℕ} (he : Odd e) : 0 ≤ ww e := by
  unfold ww; apply prod_nonneg; intro q hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have : q ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.2 he) (even_iff_two_dvd.2 hqd)
  have h3 : (3 : ℝ) ≤ q := by have := hqp.two_le; exact_mod_cast (by omega : 3 ≤ q)
  have : (0 : ℝ) < q - 2 := by linarith
  positivity

/-- **`𝔖 − ld ≤` the tail of the singular series beyond `P`** -/
lemma sing_sub_ld_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 2 < q) (x : ℤ) (hx : x ≠ 0) :
    Erdos10.E1.fixedSingularSeries x - ld Q x ≤ 2 * Erdos10.E1.twinConstant *
      ∑ d ∈ x.natAbs.divisors.filter (fun d => (Odd d ∧ Squarefree d) ∧ ¬ d ∣ PP Q), ww d := by
  unfold Erdos10.E1.fixedSingularSeries
  rw [← sum_filter_add_sum_filter_not (x.natAbs.divisors.filter (fun q => Odd q ∧ Squarefree q))
    (fun d => d ∣ PP Q), filter_filter, filter_filter]
  rw [ld_eq Q hQ x, prod_filter_eq_sum Q hQ x hx]
  set Sin := ∑ d ∈ x.natAbs.divisors.filter (fun d => (Odd d ∧ Squarefree d) ∧ d ∣ PP Q), ww d
  set Sout := ∑ d ∈ x.natAbs.divisors.filter (fun d => (Odd d ∧ Squarefree d) ∧ ¬ d ∣ PP Q), ww d
  have hSin : 0 ≤ Sin := sum_nonneg (fun d hd => ww_nonneg' (mem_filter.mp hd).2.1.1)
  have hC := twin_le Q hQ
  have hC0 := twin_nonneg
  have : 2 * Erdos10.E1.twinConstant * Sin ≤ 2 * (∏ q ∈ Q, (1 - 1 / ((q : ℝ) - 1) ^ 2)) * Sin := by
    apply mul_le_mul_of_nonneg_right _ hSin; linarith
  linarith

end E7.FL2

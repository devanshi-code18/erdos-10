import ErdosE0.Step1Mix
import ErdosE0.OneOrder
import ErdosE0.Vendor.E1Mertens

/-!
# Analytic tools for Theorem 9.4

* `euler_bound`: a sum of a multiplicative weight over a finite set of `L`-smooth numbers is at most
  the Euler product of the partial sums.
* `smooth_rpow_sum`: `∑_{d ∈ D} d^{-s} ≤ ∏_{ℓ ∈ L} (1 − ℓ^{-s})⁻¹`.
* `card_ordTwo_le`: at most `d` primes have order `d`.
* Mertens input: E1's `Erdos10.E1.MertensReciprocal` (vendored verbatim); `mertens_upper`
  extracts `∑_{p ≤ x} 1/p ≤ log log x + C`.
* tail sums `∑_{n > Q} n^{-2} ≤ 1/Q`, `∑_{n > Q} n^{-3/2} ≤ 2/√Q`, and `log x ≤ x^ε/ε`.
-/

namespace Erdos10.E0

open Finset

/-- Upper half of E1's Mertens input. -/
theorem mertens_upper (hM : Erdos10.E1.MertensReciprocal) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ≤ Real.log (Real.log x) + C := by
  obtain ⟨C, hC, h⟩ := hM
  exact ⟨C, hC, fun x hx => by have := (abs_le.1 (h x hx)).2; linarith⟩

/-- Factorisation over a set of primes containing the support. -/
theorem prod_pow_factorization_of_subset {d : ℕ} (hd : d ≠ 0) {L : Finset ℕ}
    (hL : d.primeFactors ⊆ L) : ∏ ℓ ∈ L, ℓ ^ d.factorization ℓ = d := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd]
  rw [Finsupp.prod, Nat.support_factorization]
  refine (Finset.prod_subset hL (fun x _ hx => ?_)).symm
  have : d.factorization x = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  rw [this, pow_zero]

/-- **Euler product bound** over a finite set of smooth numbers. -/
theorem euler_bound (L : Finset ℕ) (D : Finset ℕ) (hD : ∀ d ∈ D, d ≠ 0 ∧ d.primeFactors ⊆ L)
    (f : ℕ → ℕ → ℝ) (hf0 : ∀ ℓ k, 0 ≤ f ℓ k) (B : ℕ → ℝ)
    (hB : ∀ ℓ ∈ L, ∀ E : ℕ, ∑ k ∈ Finset.range E, f ℓ k ≤ B ℓ) :
    ∑ d ∈ D, ∏ ℓ ∈ L, f ℓ (d.factorization ℓ) ≤ ∏ ℓ ∈ L, B ℓ := by
  classical
  set E := D.sup id + 1
  have hE : ∀ d ∈ D, ∀ ℓ, d.factorization ℓ < E := by
    intro d hd ℓ
    have h1 : d.factorization ℓ < d := Nat.factorization_lt ℓ (hD d hd).1
    have h2 : d ≤ D.sup id := Finset.le_sup (f := id) hd
    omega
  set φ : ℕ → (L → ℕ) := fun d ℓ => d.factorization ℓ
  set Gt : (L → ℕ) → ℝ := fun e => ∏ ℓ : L, f ℓ (e ℓ)
  have hG : ∀ d, ∏ ℓ ∈ L, f ℓ (d.factorization ℓ) = Gt (φ d) := by
    intro d
    simp only [Gt, φ]
    exact (Finset.prod_coe_sort L (fun ℓ => f ℓ (d.factorization ℓ))).symm
  have hinj : Set.InjOn φ D := by
    intro a ha b hb hab
    rw [← prod_pow_factorization_of_subset (hD a ha).1 (hD a ha).2,
      ← prod_pow_factorization_of_subset (hD b hb).1 (hD b hb).2]
    refine Finset.prod_congr rfl fun ℓ hℓ => ?_
    have := congrFun hab ⟨ℓ, hℓ⟩
    simp only [φ] at this
    rw [this]
  have hGnn : ∀ e, 0 ≤ Gt e := fun e => Finset.prod_nonneg fun ℓ _ => hf0 _ _
  calc ∑ d ∈ D, ∏ ℓ ∈ L, f ℓ (d.factorization ℓ) = ∑ d ∈ D, Gt (φ d) :=
        Finset.sum_congr rfl fun d _ => hG d
    _ = ∑ e ∈ D.image φ, Gt e := (Finset.sum_image hinj).symm
    _ ≤ ∑ e ∈ Fintype.piFinset (fun _ : L => Finset.range E), Gt e := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e he
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
          rw [Fintype.mem_piFinset]
          intro ℓ
          exact Finset.mem_range.2 (hE d hd ℓ)
        · intro e _ _; exact hGnn e
    _ = ∏ ℓ : L, ∑ k ∈ Finset.range E, f ℓ k := by
        simp only [Gt]
        rw [Finset.prod_univ_sum]
    _ ≤ ∏ ℓ : L, B ℓ := by
        gcongr with ℓ
        · exact fun i _ => Finset.sum_nonneg fun k _ => hf0 _ _
        · exact hB ℓ ℓ.2 E
    _ = ∏ ℓ ∈ L, B ℓ := Finset.prod_coe_sort L B

/-- Geometric partial sums. -/
theorem geom_partial_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (E : ℕ) :
    ∑ k ∈ Finset.range E, x ^ k ≤ (1 - x)⁻¹ := by
  rw [geom_sum_eq hx1.ne]
  have h1 : 0 < 1 - x := by linarith
  rw [show (x ^ E - 1) / (x - 1) = (1 - x ^ E) * (1 - x)⁻¹ by
    rw [div_eq_mul_inv, show (x - 1) = -(1 - x) by ring, inv_neg]; ring]
  have : 0 ≤ x ^ E := pow_nonneg hx0 E
  have : (1 - x ^ E) ≤ 1 := by linarith
  calc (1 - x ^ E) * (1 - x)⁻¹ ≤ 1 * (1 - x)⁻¹ := by gcongr
    _ = (1 - x)⁻¹ := one_mul _

theorem prod_rpow_of_nonneg' {ι : Type*} (L : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ L, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ L, f i) ^ r = ∏ i ∈ L, f i ^ r := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | insert a L ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- `∑_{d ∈ D} d^{-s} ≤ ∏_{ℓ ∈ L} (1 − ℓ^{-s})⁻¹` for `L`-smooth `D` and `s > 0`. -/
theorem smooth_rpow_sum (L : Finset ℕ) (hL : ∀ ℓ ∈ L, ℓ.Prime) (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ≠ 0 ∧ d.primeFactors ⊆ L) {s : ℝ} (hs : 0 < s) :
    ∑ d ∈ D, (d : ℝ) ^ (-s) ≤ ∏ ℓ ∈ L, (1 - (ℓ : ℝ) ^ (-s))⁻¹ := by
  have key := euler_bound L D hD (fun ℓ k => ((ℓ : ℝ) ^ (-s)) ^ k) (fun ℓ k => by positivity)
    (fun ℓ => (1 - (ℓ : ℝ) ^ (-s))⁻¹) (fun ℓ hℓ E => by
      have h1 : (1 : ℝ) < ℓ := by exact_mod_cast (hL ℓ hℓ).one_lt
      exact geom_partial_le (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)) E)
  refine le_trans (le_of_eq ?_) key
  refine Finset.sum_congr rfl fun d hd => ?_
  conv_lhs => rw [← prod_pow_factorization_of_subset (hD d hd).1 (hD d hd).2]
  push_cast
  rw [prod_rpow_of_nonneg' _ _ (fun ℓ _ => by positivity)]
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), mul_comm]

/-- At most `d` primes have `d(p) = d`. -/
theorem card_ordTwo_le (d : ℕ) (hd : 1 ≤ d) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ ordTwo p = d) :
    S.card ≤ d := by
  have hsub : S ⊆ (2 ^ d - 1).primeFactors := fun p hp => ordTwo_eq_mem (hS p hp).1 (hS p hp).2 (by omega)
  have h1 : ∏ p ∈ S, p ∣ 2 ^ d - 1 :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)
  have hpos : 0 < 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by calc 2 = 2 ^ 1 := rfl
                                _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  have h2 : 2 ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (hS p hp).1.two_le
  have h3 : 2 ^ S.card < 2 ^ d := by
    calc 2 ^ S.card ≤ ∏ p ∈ S, p := h2
      _ ≤ 2 ^ d - 1 := Nat.le_of_dvd hpos h1
      _ < 2 ^ d := Nat.sub_lt (by positivity) one_pos
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3 |>.le

/-- Tail along an interval, by induction: `∑_{Q < n ≤ N} g n ≤ G Q − G N` when
`g (n+1) ≤ G n − G (n+1)`. -/
theorem tail_Ioc (g G : ℕ → ℝ) (Q : ℕ) (hstep : ∀ n, Q ≤ n → g (n + 1) ≤ G n - G (n + 1)) :
    ∀ N, Q ≤ N → ∑ n ∈ Finset.Ioc Q N, g n ≤ G Q - G N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have := hstep N hN
    linarith

/-- Tail over a finite set: `∑_{n ∈ S} g n ≤ G Q` for `S ⊆ (Q, ∞)`, `g ≥ 0`, `G ≥ 0`. -/
theorem tail_finset (g G : ℕ → ℝ) (Q : ℕ) (hg : ∀ n, 0 ≤ g n) (hG : ∀ n, 0 ≤ G n)
    (hstep : ∀ n, Q ≤ n → g (n + 1) ≤ G n - G (n + 1)) (S : Finset ℕ) (hS : ∀ n ∈ S, Q < n) :
    ∑ n ∈ S, g n ≤ G Q := by
  classical
  set N := max Q (S.sup id)
  have hsub : S ⊆ Finset.Ioc Q N := fun n hn =>
    Finset.mem_Ioc.2 ⟨hS n hn, le_trans (Finset.le_sup (f := id) hn) (le_max_right _ _)⟩
  calc ∑ n ∈ S, g n ≤ ∑ n ∈ Finset.Ioc Q N, g n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hg n)
    _ ≤ G Q - G N := tail_Ioc g G Q hstep N (le_max_left _ _)
    _ ≤ G Q := by linarith [hG N]

/-- `∑_{n ∈ S, n > Q} n^{-2} ≤ 1/Q`. -/
theorem tail_inv_sq (Q : ℕ) (hQ : 1 ≤ Q) (S : Finset ℕ) (hS : ∀ n ∈ S, Q < n) :
    ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / Q := by
  apply tail_finset (fun n => (1 : ℝ) / (n : ℝ) ^ 2) (fun n => (1 : ℝ) / n) Q
    (fun n => by positivity) (fun n => by positivity) _ S hS
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hQ.trans hn
  push_cast
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `∑_{n ∈ S, n > Q} n^{-3/2} ≤ 2/√Q`. -/
theorem tail_rpow_three_halves (Q : ℕ) (hQ : 1 ≤ Q) (S : Finset ℕ) (hS : ∀ n ∈ S, Q < n) :
    ∑ n ∈ S, (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 / Real.sqrt Q := by
  apply tail_finset (fun n => (n : ℝ) ^ (-(3 / 2 : ℝ))) (fun n => 2 / Real.sqrt n) Q
    (fun n => by positivity) (fun n => by positivity) _ S hS
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hQ.trans hn
  set a := Real.sqrt n
  set b := Real.sqrt ((n + 1 : ℕ) : ℝ)
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = n := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = n + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
  have hb3 : b ^ 3 = ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show b = ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hpow : ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / b ^ 3 := by
    rw [Real.rpow_neg (by positivity), ← hb3, one_div]
  rw [hpow, div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have key : a * (a + b) ≤ 2 * b ^ 2 := by nlinarith
  have hba : 2 * b - 2 * a = 2 / (a + b) := by
    field_simp
    nlinarith [ha2, hb2]
  have h3 : (2 * b - a * 2) * b ^ 3 = 2 * b ^ 3 / (a + b) := by
    rw [show 2 * b - a * 2 = 2 * b - 2 * a by ring, hba]; ring
  have h4 : 1 * (a * b) ≤ 2 * b ^ 3 / (a + b) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [key, hb]
  linarith

/-- `log x ≤ x^ε / ε` for `x > 0`, `ε > 0`. -/
theorem log_le_rpow_div {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) : Real.log x ≤ x ^ ε / ε := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [Real.log_rpow hx] at h
  rw [le_div_iff₀ hε]
  nlinarith [Real.rpow_pos_of_pos hx ε]

end Erdos10.E0

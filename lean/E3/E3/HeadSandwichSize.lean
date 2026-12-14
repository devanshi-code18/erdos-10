module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

/-!
# Cardinal bounds for the block construction

Bounded-size finite subsets can be encoded by padded words. Distinct prime factors can
be counted uniformly by splitting at the square root of the logarithmic size bound.
-/

namespace E3

/-- There are at most `(card ι + 1)^k` finite subsets of `ι` of size at most `k`. -/
theorem card_finset_le_pow {ι : Type*} [Fintype ι] (k : ℕ) :
    Fintype.card {s : Finset ι // s.card ≤ k} ≤ (Fintype.card ι + 1) ^ k := by
  classical
  let encode (s : {s : Finset ι // s.card ≤ k}) : List (Option ι) :=
    s.val.toList.map some ++ List.replicate (k - s.val.card) none
  have hlen (s : {s : Finset ι // s.card ≤ k}) : (encode s).length = k := by
    simp only [encode, List.length_append, List.length_map, List.length_replicate,
      Finset.length_toList, Nat.add_sub_of_le s.property]
  let word (s : {s : Finset ι // s.card ≤ k}) (i : Fin k) : Option ι :=
    (encode s)[i.val]'(by simpa only [hlen s] using i.isLt)
  have hrecover (s : {s : Finset ι // s.card ≤ k}) :
      ((encode s).filterMap id).toFinset = s.val := by
    simp [encode, List.filterMap_map]
  have hinj : Function.Injective word := by
    intro s t h
    have hlists : encode s = encode t := by
      apply List.ext_getElem ((hlen s).trans (hlen t).symm)
      intro i hi _
      exact congrFun h ⟨i, by simpa only [hlen s] using hi⟩
    apply Subtype.ext
    rw [← hrecover s, ← hrecover t, hlists]
  simpa only [Fintype.card_pi_const, Fintype.card_option] using Fintype.card_le_of_injective word hinj

/-- Uniform logarithmic bound on the number of distinct prime factors of any `0 < d ≤ Z`.
Above `log Z = 1` this gives the usual `log Z / log (log Z)` bound. -/
theorem primeFactors_card_mul_log_log_le {d : ℕ} {Z : ℝ} (hd : d ≠ 0) (hdZ : (d : ℝ) ≤ Z) :
    (d.primeFactors.card : ℝ) * Real.log (Real.log Z) ≤ 4 * Real.log Z := by
  let L := Real.log Z
  change (d.primeFactors.card : ℝ) * Real.log L ≤ 4 * L
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hL0 : 0 ≤ L := Real.log_nonneg (hd1.trans hdZ)
  by_cases hBelow : L < 1
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (Real.log_nonpos hL0 hBelow.le)).trans (by positivity)
  have hL : 1 ≤ L := le_of_not_gt hBelow
  have hsqrt0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have hsqrt : 0 < Real.sqrt L := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one hL)
  let small := d.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt L)
  let large := d.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt L)
  have hpPrime (p : ℕ) (hp : p ∈ d.primeFactors) : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors hp
  have hsmallSub : small ⊆ Finset.Icc 1 ⌊Real.sqrt L⌋₊ := by
    intro p hp
    obtain ⟨hp, hle⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨(hpPrime p hp).pos, (Nat.le_floor_iff hsqrt0).2 hle⟩
  have hsmallCard : (small.card : ℝ) ≤ Real.sqrt L := by
    have hNat : small.card ≤ ⌊Real.sqrt L⌋₊ := by
      simpa using Finset.card_le_card hsmallSub
    exact (Nat.cast_le.mpr hNat).trans (Nat.floor_le hsqrt0)
  have hlogL : Real.log L ≤ 2 * Real.sqrt L := by
    have h := Real.log_le_sub_one_of_pos hsqrt
    rw [Real.log_sqrt hL0] at h
    linarith
  have hsmall : (small.card : ℝ) * Real.log L ≤ 2 * L := calc
    _ ≤ Real.sqrt L * Real.log L := mul_le_mul_of_nonneg_right hsmallCard (Real.log_nonneg hL)
    _ ≤ Real.sqrt L * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left hlogL hsqrt0
    _ = 2 * L := by nlinarith only [Real.sq_sqrt hL0]
  have hpPos (p : ℕ) (hp : p ∈ d.primeFactors) : (0 : ℝ) < p := by
    exact_mod_cast (hpPrime p hp).pos
  have hlogSum : (∑ p ∈ d.primeFactors, Real.log (p : ℝ)) ≤ L := calc
    _ = Real.log (∏ p ∈ d.primeFactors, (p : ℝ)) :=
      (Real.log_prod (fun p hp => (hpPos p hp).ne')).symm
    _ ≤ Real.log (d : ℝ) := by
      apply Real.log_le_log (Finset.prod_pos hpPos)
      rw [← Nat.cast_prod (R := ℝ) (fun p : ℕ => p) d.primeFactors]
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.prod_primeFactors_dvd d)
    _ ≤ L := Real.log_le_log hdpos hdZ
  have hlargeSqrt : (large.card : ℝ) * Real.log (Real.sqrt L) ≤ L := calc
    _ = ∑ _p ∈ large, Real.log (Real.sqrt L) := by simp
    _ ≤ ∑ p ∈ large, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact Real.log_le_log hsqrt (lt_of_not_ge (Finset.mem_filter.mp hp).2).le
    _ ≤ ∑ p ∈ d.primeFactors, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (hpPrime p hp).one_lt.le)
    _ ≤ L := hlogSum
  have hlarge : (large.card : ℝ) * Real.log L ≤ 2 * L := by
    rw [Real.log_sqrt hL0] at hlargeSqrt
    nlinarith only [hlargeSqrt]
  have hsplit : small.card + large.card = d.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (fun p : ℕ => (p : ℝ) ≤ Real.sqrt L)
  rw [← hsplit, Nat.cast_add, add_mul]
  linarith only [hsmall, hlarge]

/-- The distinct-prime-factor bound in quotient form. -/
theorem primeFactors_card_le_log_div_log_log {d : ℕ} {Z : ℝ} (hd : d ≠ 0)
    (hdZ : (d : ℝ) ≤ Z) (hZ : 1 < Real.log Z) :
    (d.primeFactors.card : ℝ) ≤ 4 * Real.log Z / Real.log (Real.log Z) :=
  (le_div_iff₀ (Real.log_pos hZ)).2 (primeFactors_card_mul_log_log_le hd hdZ)

/-- An explicit uniform polynomial bound once `log Z ≥ C + 1`. -/
theorem primeFactors_log_pow_le {d B : ℕ} {C Z : ℝ} (hd : d ≠ 0) (hdZ : (d : ℝ) ≤ Z)
    (hC : 0 ≤ C) (hZ : C + 1 ≤ Real.log Z) :
    (C * Real.log Z + 1) ^ (B * d.primeFactors.card) ≤ Z ^ (8 * B) := by
  let L := Real.log Z
  change (C * L + 1) ^ (B * d.primeFactors.card) ≤ Z ^ (8 * B)
  have hCL : C + 1 ≤ L := hZ
  have hL : 1 ≤ L := by linarith only [hC, hCL]
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hbase : 0 < C * L + 1 := by positivity
  have hZpos : 0 < Z := (show (0 : ℝ) < d by exact_mod_cast Nat.pos_of_ne_zero hd).trans_le hdZ
  have hbaseLe : C * L + 1 ≤ L ^ 2 := calc
    _ ≤ (C + 1) * L := by nlinarith only [hL]
    _ ≤ L ^ 2 := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (show C + 1 ≤ L from hZ) hL0
  have hlogBase : Real.log (C * L + 1) ≤ 2 * Real.log L := calc
    _ ≤ Real.log (L ^ 2) := Real.log_le_log hbase hbaseLe
    _ = _ := by simp [Real.log_pow]
  have hcount : (d.primeFactors.card : ℝ) * Real.log L ≤ 4 * L :=
    primeFactors_card_mul_log_log_le hd hdZ
  apply (Real.log_le_log_iff (pow_pos hbase _) (pow_pos hZpos _)).1
  simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  change ((B : ℝ) * (d.primeFactors.card : ℝ)) * Real.log (C * L + 1) ≤ 8 * B * L
  calc
    _ ≤ ((B : ℝ) * (d.primeFactors.card : ℝ)) * (2 * Real.log L) :=
      mul_le_mul_of_nonneg_left hlogBase (by positivity)
    _ = (2 * (B : ℝ)) * ((d.primeFactors.card : ℝ) * Real.log L) := by ring
    _ ≤ (2 * (B : ℝ)) * (4 * L) := mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by ring

/-- The same polynomial bound with an explicit threshold on `Z`. -/
theorem primeFactors_log_pow_le_of_exp_le {d B : ℕ} {C Z : ℝ} (hd : d ≠ 0)
    (hdZ : (d : ℝ) ≤ Z) (hC : 0 ≤ C) (hZ : Real.exp (C + 1) ≤ Z) :
    (C * Real.log Z + 1) ^ (B * d.primeFactors.card) ≤ Z ^ (8 * B) := by
  apply primeFactors_log_pow_le hd hdZ hC
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hZ

end E3

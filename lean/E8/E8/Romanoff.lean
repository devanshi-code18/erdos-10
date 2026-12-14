import E8.Inputs
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Romanoff convergence for the energy bound

The prime weight is `2/p`, the factor from the two-dimensional upper-bound sieve.
The dyadic argument uses Chebyshev’s primorial bound, so no Mertens input is needed.
-/

open Finset Real
open scoped Classical

namespace E8.Romanoff

/-- The multiplicative order of two, used on odd moduli. -/
noncomputable def ordTwo (d : ℕ) : ℕ := orderOf (2 : ZMod d)

/-- The squarefree Euler weight `2^ω(d)/d`. -/
noncomputable def sieveWeight (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, (2 : ℝ) / p

lemma isUnit_two {e : ℕ} (he : Odd e) : IsUnit (2 : ZMod e) := by
  rw [show (2 : ZMod e) = ((2 : ℕ) : ZMod e) by norm_cast, ZMod.isUnit_iff_coprime]
  exact (Nat.coprime_two_left).2 he

lemma ordTwo_pos {e : ℕ} (he : Odd e) : 0 < ordTwo e := by
  letI : NeZero e := ⟨by rintro rfl; simp at he⟩
  have hu := isUnit_two he
  have h : orderOf ((hu.unit : (ZMod e)ˣ) : ZMod e) = orderOf hu.unit := orderOf_units
  rw [IsUnit.unit_spec] at h
  rw [ordTwo, h]; exact orderOf_pos _


/-! ## Primes in dyadic blocks -/

/-- The primes in `(2^i, 2^{i+1}]`. -/
noncomputable def block (i : ℕ) : Finset ℕ := (Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime

lemma block_card_mul_le (i : ℕ) : (block i).card * i ≤ 2 ^ (i + 2) := by
  have h1 : ∏ p ∈ block i, p ≤ primorial (2 ^ (i + 1)) := by
    unfold primorial
    apply Nat.le_of_dvd (Finset.prod_pos (fun p hp => (mem_filter.1 hp).2.pos))
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    simp only [block, mem_filter, mem_Ioc] at hp
    simp only [mem_filter, mem_range]
    exact ⟨by omega, hp.2⟩
  have h2 : (2 ^ i) ^ (block i).card ≤ ∏ p ∈ block i, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun p hp => ?_)
    simp only [block, mem_filter, mem_Ioc] at hp; omega
  have h3 : primorial (2 ^ (i + 1)) ≤ 2 ^ (2 ^ (i + 2)) := by
    calc primorial (2 ^ (i + 1)) ≤ 4 ^ (2 ^ (i + 1)) := primorial_le_four_pow _
      _ = 2 ^ (2 ^ (i + 2)) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  have h4 : 2 ^ (i * (block i).card) ≤ 2 ^ (2 ^ (i + 2)) := by
    rw [pow_mul]; exact h2.trans (h1.trans h3)
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h4
  linarith [mul_comm i (block i).card]

lemma block_sum_le (i : ℕ) (hi : 1 ≤ i) : ∑ p ∈ block i, (1 : ℝ) / p ≤ 4 / i := by
  have h1 : ∑ p ∈ block i, (1 : ℝ) / p ≤ (block i).card * (1 / 2 ^ i) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    simp only [block, mem_filter, mem_Ioc] at hp
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hp.1.1.le
  have h2 : ((block i).card : ℝ) * i ≤ 2 ^ (i + 2) := by exact_mod_cast block_card_mul_le i
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  calc ∑ p ∈ block i, (1 : ℝ) / p ≤ (block i).card * (1 / 2 ^ i) := h1
    _ = ((block i).card * i) / (i * 2 ^ i) := by field_simp
    _ ≤ 2 ^ (i + 2) / (i * 2 ^ i) := by gcongr
    _ = 4 / i := by rw [pow_add]; field_simp; norm_num

/-- `Σ_{p ≤ 2^m} 1/p ≤ 1/2 + 4(1 + log m)` for `m ≥ 1`. -/
lemma sum_inv_primes_le (m : ℕ) (_hm : 1 ≤ m) :
    ∑ p ∈ (Icc 1 (2 ^ m)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 2 + 4 * (1 + Real.log m) := by
  have hsub : (Icc 1 (2 ^ m)).filter Nat.Prime ⊆ {2} ∪ (Ico 1 m).biUnion block := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp
    simp only [mem_union, mem_singleton, mem_biUnion, mem_Ico, block, mem_filter, mem_Ioc]
    by_cases h2 : p = 2
    · exact Or.inl h2
    · right
      have hp3 : 3 ≤ p := by have := hp.2.two_le; omega
      refine ⟨Nat.log 2 (p - 1), ⟨?_, ?_⟩, ?_, hp.2⟩
      · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
      · apply Nat.log_lt_of_lt_pow (by omega)
        have := hp.1.2; omega
      · constructor
        · have := Nat.pow_log_le_self 2 (show p - 1 ≠ 0 by omega); omega
        · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1); omega
  calc ∑ p ∈ (Icc 1 (2 ^ m)).filter Nat.Prime, (1 : ℝ) / p
      ≤ ∑ p ∈ {2} ∪ (Ico 1 m).biUnion block, (1 : ℝ) / p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / p + ∑ p ∈ (Ico 1 m).biUnion block, (1 : ℝ) / p := by
        apply sum_union
        rw [disjoint_singleton_left]
        simp only [mem_biUnion, mem_Ico, block, mem_filter, mem_Ioc, not_exists, not_and]
        intro i hi _ h
        have : 2 ≤ 2 ^ i := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi.1
        omega
    _ = 1 / 2 + ∑ i ∈ Ico 1 m, ∑ p ∈ block i, (1 : ℝ) / p := by
        rw [sum_singleton, sum_biUnion]
        · push_cast; ring
        · intro i _ j _ hij
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hpi hpj
          simp only [block, mem_filter, mem_Ioc] at hpi hpj
          rcases lt_or_gt_of_ne hij with h | h
          · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
            omega
          · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
            omega
    _ ≤ 1 / 2 + ∑ i ∈ Ico 1 m, (4 : ℝ) / i := by
        gcongr with i hi
        exact block_sum_le i (mem_Ico.1 hi).1
    _ ≤ 1 / 2 + 4 * (1 + Real.log m) := by
        have hh : ∑ i ∈ Ico 1 m, (4 : ℝ) / i ≤ 4 * (harmonic m : ℝ) := by
          rw [harmonic_eq_sum_Icc]
          push_cast
          rw [mul_sum]
          calc ∑ i ∈ Ico 1 m, (4 : ℝ) / i = ∑ i ∈ Ico 1 m, 4 * (i : ℝ)⁻¹ := by
                refine sum_congr rfl (fun i _ => ?_); ring
            _ ≤ ∑ i ∈ Icc 1 m, 4 * (i : ℝ)⁻¹ :=
                sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self (fun _ _ _ => by positivity)
        have hl := harmonic_le_one_add_log m
        linarith

/-! ## Prime factors of a bounded number -/

/-- For `1 ≤ N ≤ 2^B` and `m ≥ 1`: `Σ_{q | N} 1/q ≤ Σ_{p ≤ 2^m} 1/p + B/(m·2^m)`. -/
lemma sum_inv_primeFactors_le (N B m : ℕ) (hN : 1 ≤ N) (hNB : N ≤ 2 ^ B) (hm : 1 ≤ m) :
    ∑ q ∈ N.primeFactors, (1 : ℝ) / q ≤
      ∑ p ∈ (Icc 1 (2 ^ m)).filter Nat.Prime, (1 : ℝ) / p + B / (m * 2 ^ m) := by
  set L := N.primeFactors.filter (fun q => q ≤ 2 ^ m)
  set U := N.primeFactors.filter (fun q => ¬ q ≤ 2 ^ m)
  rw [← sum_filter_add_sum_filter_not N.primeFactors (fun q => q ≤ 2 ^ m)]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [mem_filter, Nat.mem_primeFactors] at hq
      simp only [mem_filter, mem_Icc]
      exact ⟨⟨hq.1.1.one_lt.le, hq.2⟩, hq.1.1⟩
    · intro _ _ _; positivity
  · -- `U` has at most `B/m` elements, each `> 2^m`
    have hU : U.card * m ≤ B := by
      have h1 : ∏ q ∈ U, q ∣ N := by
        calc ∏ q ∈ U, q ∣ ∏ q ∈ N.primeFactors, q := prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
          _ ∣ N := Nat.prod_primeFactors_dvd N
      have h2 : (2 ^ m) ^ U.card ≤ ∏ q ∈ U, q := by
        rw [← prod_const]
        apply prod_le_prod (fun q hq => ?_)
        simp only [U, mem_filter] at hq; omega
      have h3 : 2 ^ (m * U.card) ≤ 2 ^ B := by
        rw [pow_mul]; exact h2.trans ((Nat.le_of_dvd (by omega) h1).trans hNB)
      have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h3
      linarith [mul_comm m U.card]
    have h1 : ∑ q ∈ U, (1 : ℝ) / q ≤ U.card * (1 / 2 ^ m) := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro q hq
      simp only [U, mem_filter, not_le] at hq
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hq.2.le
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hU' : (U.card : ℝ) * m ≤ B := by exact_mod_cast hU
    calc ∑ q ∈ U, (1 : ℝ) / q ≤ U.card * (1 / 2 ^ m) := h1
      _ = (U.card * m) / (m * 2 ^ m) := by field_simp
      _ ≤ B / (m * 2 ^ m) := by gcongr

/-! ## The numbers `N_j` -/

/-- `N_j = ∏_{1 ≤ l < 2^{j+1}} (2^l - 1)`. -/
def Nj (j : ℕ) : ℕ := ∏ l ∈ Ico 1 (2 ^ (j + 1)), (2 ^ l - 1)

lemma two_le_two_pow {l : ℕ} (hl : 1 ≤ l) : 2 ≤ 2 ^ l := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl

lemma Nj_pos (j : ℕ) : 1 ≤ Nj j := by
  unfold Nj
  apply Finset.one_le_prod
  intro l hl
  have := two_le_two_pow (mem_Ico.1 hl).1
  omega

lemma Nj_le (j : ℕ) : Nj j ≤ 2 ^ (2 ^ (2 * j + 2)) := by
  unfold Nj
  calc ∏ l ∈ Ico 1 (2 ^ (j + 1)), (2 ^ l - 1) ≤ ∏ l ∈ Ico 1 (2 ^ (j + 1)), 2 ^ l :=
        Finset.prod_le_prod (fun l _ => Nat.sub_le _ _)
    _ = 2 ^ (∑ l ∈ Ico 1 (2 ^ (j + 1)), l) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ (2 ^ (2 * j + 2)) := by
        apply Nat.pow_le_pow_right (by norm_num)
        calc ∑ l ∈ Ico 1 (2 ^ (j + 1)), l ≤ ∑ l ∈ Ico 1 (2 ^ (j + 1)), 2 ^ (j + 1) :=
              Finset.sum_le_sum (fun l hl => (mem_Ico.1 hl).2.le)
          _ ≤ 2 ^ (j + 1) * 2 ^ (j + 1) := by
              rw [sum_const, Nat.card_Ico, smul_eq_mul]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = 2 ^ (2 * j + 2) := by rw [← pow_add]; ring_nf

lemma dvd_Nj {e j : ℕ} (he : Odd e) (hT : ordTwo e < 2 ^ (j + 1)) : e ∣ Nj j := by
  letI : NeZero e := ⟨by rintro rfl; simp at he⟩
  have hTpos := ordTwo_pos he
  have h1 : e ∣ 2 ^ ordTwo e - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, ordTwo, pow_orderOf_eq_one, sub_self]
  exact h1.trans (Finset.dvd_prod_of_mem (fun l => 2 ^ l - 1) (mem_Ico.2 ⟨hTpos, hT⟩))

/-- Chebyshev bounds the sum of the prime weights in a dyadic block. -/
lemma sum_weight_Nj_le (j : ℕ) :
    ∑ q ∈ (Nj j).primeFactors, (2 : ℝ) / q ≤ 11 + 8 * Real.log (2 * j + 2) := by
  have h2 := sum_inv_primeFactors_le (Nj j) (2 ^ (2 * j + 2)) (2 * j + 2) (Nj_pos j) (Nj_le j) (by omega)
  have h3 := sum_inv_primes_le (2 * j + 2) (by omega)
  have h4 : ((2 ^ (2 * j + 2) : ℕ) : ℝ) / (((2 * j + 2 : ℕ) : ℝ) * 2 ^ (2 * j + 2)) ≤ 1 := by
    push_cast
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ 2 * j + 2 := by linarith [show (0 : ℝ) ≤ j by positivity]
    nlinarith [show (0 : ℝ) < 2 ^ (2 * j + 2) by positivity]
  have hcast : ((2 * j + 2 : ℕ) : ℝ) = 2 * j + 2 := by push_cast; ring
  rw [hcast] at h3
  rw [show (∑ q ∈ (Nj j).primeFactors, (2 : ℝ) / q) =
    2 * ∑ q ∈ (Nj j).primeFactors, (1 : ℝ) / q by
      rw [mul_sum]; apply sum_congr rfl; intro q _; ring]
  linarith

/-- `Σ_{e ∈ F} w(e) ≤ ∏_{q | N_j} (1 + 1/(q-2))` for odd squarefree `e` with `T_e < 2^{j+1}`. -/
lemma sum_sieveWeight_le_prod (j : ℕ) (F : Finset ℕ) (hF : ∀ e ∈ F, Odd e ∧ Squarefree e ∧ ordTwo e < 2 ^ (j + 1)) :
    ∑ e ∈ F, sieveWeight e ≤ ∏ q ∈ (Nj j).primeFactors, (((2 : ℝ) / q) + 1) := by
  rw [Finset.prod_add]
  simp only [prod_const_one, mul_one]
  have hinj : Set.InjOn Nat.primeFactors (F : Set ℕ) := by
    intro a ha b hb h
    have ha' := (hF a ha).2.1; have hb' := (hF b hb).2.1
    rw [← Nat.prod_primeFactors_of_squarefree ha', ← Nat.prod_primeFactors_of_squarefree hb']
    rw [h]
  have hsub : F.image Nat.primeFactors ⊆ (Nj j).primeFactors.powerset := by
    intro t ht
    simp only [mem_image] at ht
    obtain ⟨e, he, rfl⟩ := ht
    rw [mem_powerset]
    exact Nat.primeFactors_mono (dvd_Nj (hF e he).1 (hF e he).2.2) (by have := Nj_pos j; omega)
  calc ∑ e ∈ F, sieveWeight e = ∑ t ∈ F.image Nat.primeFactors, ∏ q ∈ t, ((2 : ℝ) / q) := by
        rw [Finset.sum_image hinj]; rfl
    _ ≤ ∑ t ∈ (Nj j).primeFactors.powerset, ∏ q ∈ t, ((2 : ℝ) / q) := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro t ht _
        apply prod_nonneg
        intro q hq
        positivity

/-- The dyadic bound `G_j = exp(11) (2j+2)^8`. -/
noncomputable def Gj (j : ℕ) : ℝ := Real.exp 11 * (2 * j + 2) ^ 8

lemma prod_le_Gj (j : ℕ) : ∏ q ∈ (Nj j).primeFactors, (((2 : ℝ) / q) + 1) ≤ Gj j := by
  calc ∏ q ∈ (Nj j).primeFactors, (((2 : ℝ) / q) + 1)
      ≤ ∏ q ∈ (Nj j).primeFactors, Real.exp (((2 : ℝ) / q)) := by
        apply prod_le_prod₀
        · intro q hq
          positivity
        · intro q _; exact Real.add_one_le_exp _
    _ = Real.exp (∑ q ∈ (Nj j).primeFactors, ((2 : ℝ) / q)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (11 + 8 * Real.log (2 * j + 2)) := Real.exp_le_exp.2 (sum_weight_Nj_le j)
    _ = Gj j := by
        unfold Gj
        have hpos : (0 : ℝ) < 2 * j + 2 := by positivity
        rw [Real.exp_add, ← Real.log_rpow hpos, Real.exp_log (by positivity)]
        norm_cast

lemma summable_Gj : Summable (fun j : ℕ => Gj j * (1 / 2) ^ j) := by
  have h := (summable_nat_add_iff 1).2
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 8 (r := 1 / 2) (by norm_num))
  have h2 := h.mul_left (Real.exp 11 * 2 ^ 8 * 2)
  refine h2.congr (fun j => ?_)
  unfold Gj
  push_cast
  rw [show (2 * (j : ℝ) + 2) = 2 * ((j : ℝ) + 1) by ring, mul_pow, pow_succ]
  ring

/-- The sum of the squarefree Selberg weights divided by the order of two is finite. -/
theorem romanoff_summable :
    Summable (fun e : ℕ => if Odd e ∧ Squarefree e then sieveWeight e / ordTwo e else 0) := by
  set f := fun e : ℕ => if Odd e ∧ Squarefree e then sieveWeight e / ordTwo e else 0
  have hsieveWeight : ∀ e : ℕ, 0 ≤ sieveWeight e := by
    intro e
    unfold sieveWeight
    exact prod_nonneg (fun _ _ => by positivity)
  have hf0 : 0 ≤ f := by
    intro e; simp only [f]; split_ifs with h
    · exact div_nonneg (hsieveWeight e) (Nat.cast_nonneg _)
    · exact le_rfl
  refine summable_of_sum_le hf0 (c := ∑' j, Gj j * (1 / 2) ^ j) (fun u => ?_)
  set F := u.filter (fun e => Odd e ∧ Squarefree e)
  have h1 : ∑ e ∈ u, f e = ∑ e ∈ F, sieveWeight e / ordTwo e := by
    rw [sum_filter]
  rw [h1]
  set jf : ℕ → ℕ := fun e => Nat.log 2 (ordTwo e)
  rw [← Finset.sum_fiberwise_of_maps_to (t := F.image jf) (g := jf) (fun e he => mem_image_of_mem jf he)]
  calc ∑ j ∈ F.image jf, ∑ e ∈ F with jf e = j, sieveWeight e / ordTwo e
      ≤ ∑ j ∈ F.image jf, Gj j * (1 / 2) ^ j := by
        apply sum_le_sum
        intro j _
        have hfib : ∀ e ∈ F.filter (fun e => jf e = j), Odd e ∧ Squarefree e ∧ ordTwo e < 2 ^ (j + 1) := by
          intro e he
          simp only [F, mem_filter] at he
          refine ⟨he.1.2.1, he.1.2.2, ?_⟩
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (ordTwo e)
          simpa [jf, he.2] using this
        calc ∑ e ∈ F with jf e = j, sieveWeight e / ordTwo e
            ≤ ∑ e ∈ F with jf e = j, sieveWeight e * (1 / 2) ^ j := by
              apply sum_le_sum
              intro e he
              have hodd := (hfib e he).1
              have hT := ordTwo_pos hodd
              have hjT : 2 ^ j ≤ ordTwo e := by
                have := Nat.pow_log_le_self 2 (show ordTwo e ≠ 0 by omega)
                simp only [F, mem_filter] at he
                rwa [show Nat.log 2 (ordTwo e) = j from he.2] at this
              rw [div_eq_mul_inv]
              apply mul_le_mul_of_nonneg_left _ (hsieveWeight e)
              rw [one_div_pow, ← one_div]
              apply one_div_le_one_div_of_le (by positivity)
              exact_mod_cast hjT
          _ = (∑ e ∈ F with jf e = j, sieveWeight e) * (1 / 2) ^ j := by rw [sum_mul]
          _ ≤ Gj j * (1 / 2) ^ j := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact (sum_sieveWeight_le_prod j _ hfib).trans (prod_le_Gj j)
    _ ≤ ∑' j, Gj j * (1 / 2) ^ j :=
        summable_Gj.sum_le_tsum _ (fun j _ => by unfold Gj; positivity)

/-- Euler factor used by Selberg's upper bound. -/
noncomputable def sieveFactor (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (2 / (p : ℝ) + 1)

lemma sieveWeight_nonneg (n : ℕ) : 0 ≤ sieveWeight n := by
  unfold sieveWeight
  exact prod_nonneg (fun _ _ => by positivity)

lemma sieveFactor_nonneg (n : ℕ) : 0 ≤ sieveFactor n := by
  unfold sieveFactor
  exact prod_nonneg (fun _ _ => by positivity)

lemma sieveWeight_eq_two_pow_div {d : ℕ} (hd : Squarefree d) :
    sieveWeight d = 2 ^ d.primeFactors.card / (d : ℝ) := by
  rw [sieveWeight, Finset.prod_div_distrib, Finset.prod_const, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hd]

/-- Expanding the product over primes picks out precisely the squarefree divisors. -/
lemma sieveFactor_eq_sum (n : ℕ) (hn : n ≠ 0) :
    sieveFactor n = ∑ d ∈ n.divisors.filter Squarefree, sieveWeight d := by
  classical
  rw [sieveFactor, prod_add]
  simp only [prod_const_one, mul_one]
  symm
  refine Finset.sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
  · intro d hd
    exact mem_powerset.2 (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (mem_filter.1 hd).1) hn)
  · intro a ha b hb hab
    rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.1 ha).2,
      ← Nat.prod_primeFactors_of_squarefree (mem_filter.1 hb).2, hab]
  · intro t ht
    have hsub := mem_powerset.1 ht
    have hpr : ∀ p ∈ t, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    refine ⟨∏ p ∈ t, p, mem_filter.2 ⟨Nat.mem_divisors.2 ⟨?_, hn⟩, ?_⟩,
      Nat.primeFactors_prod hpr⟩
    · exact (prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n)
    · exact squarefree_prod_of_pairwise_isCoprime
        (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
          ((Nat.coprime_primes (hpr p hp) (hpr q hq)).2 hpq))
        (fun p hp => (hpr p hp).prime.squarefree)
  · intro d hd; rfl

lemma odd_two_pow_sub_one {i : ℕ} (hi : 1 ≤ i) : Odd (2 ^ i - 1) := by
  exact Nat.Even.sub_odd (by have := two_le_two_pow hi; omega)
    (Nat.even_pow.2 ⟨even_two, by omega⟩) odd_one

lemma dvd_two_pow_sub_one_iff {d i : ℕ} (hd : Odd d) :
    d ∣ 2 ^ i - 1 ↔ ordTwo d ∣ i := by
  letI : NeZero d := ⟨by rintro rfl; simp at hd⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, sub_eq_zero, ordTwo, orderOf_dvd_iff_pow_eq_one]

/-- The exact Romanoff series used to bound the mean Euler factor. -/
noncomputable def romanoffConstant : ℝ :=
  ∑' d : ℕ, if Odd d ∧ Squarefree d then sieveWeight d / ordTwo d else 0

lemma romanoffConstant_nonneg : 0 ≤ romanoffConstant := by
  apply tsum_nonneg
  intro d
  split_ifs
  · exact div_nonneg (sieveWeight_nonneg d) (Nat.cast_nonneg _)
  · exact le_rfl

lemma card_order_multiples_le (L t : ℕ) (ht : 0 < t) :
    (((Ico 1 L).filter (fun i => t ∣ i)).card : ℝ) ≤ L / (t : ℝ) := by
  have hsub : (Ico 1 L).filter (fun i => t ∣ i) ⊆ (range L.succ).filter (fun i => i ≠ 0 ∧ t ∣ i) := by
    intro i hi
    simp only [mem_filter, mem_Ico] at hi
    simp only [mem_filter, mem_range]
    exact ⟨by omega, by omega, hi.2⟩
  have hc := card_le_card hsub
  rw [Nat.card_multiples'] at hc
  rw [le_div_iff₀ (by exact_mod_cast ht : (0 : ℝ) < t), ← Nat.cast_mul]
  exact_mod_cast (Nat.mul_le_mul_right t hc).trans (Nat.div_mul_le_self L t)

/-- `∑_{1 ≤ i < L} ∏_{p ∣ 2^i−1} (1+2/p) ≤ L · C` uniformly in `L`. -/
theorem romanoff_mean (L : ℕ) :
    ∑ i ∈ Ico 1 L, sieveFactor (2 ^ i - 1) ≤ (L : ℝ) * romanoffConstant := by
  classical
  let H := Ico 1 L
  let N : ℕ := ∏ i ∈ H, (2 ^ i - 1)
  let F := N.divisors.filter (fun d => Odd d ∧ Squarefree d)
  have hN : N ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro i hi
    have := two_le_two_pow (mem_Ico.1 hi).1
    omega
  have hexpand : ∀ i ∈ H, sieveFactor (2 ^ i - 1) =
      ∑ d ∈ F, if ordTwo d ∣ i then sieveWeight d else 0 := by
    intro i hi
    have hi1 := (mem_Ico.1 hi).1
    have hp2 := two_le_two_pow hi1
    have hn : 2 ^ i - 1 ≠ 0 := by omega
    rw [sieveFactor_eq_sum _ hn, ← sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    constructor
    · intro hd
      obtain ⟨hm, hs⟩ := mem_filter.1 hd
      have hdvd := Nat.dvd_of_mem_divisors hm
      have ho := (odd_two_pow_sub_one hi1).of_dvd_nat hdvd
      exact mem_filter.2 ⟨mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdvd.trans
        (dvd_prod_of_mem (fun i => 2 ^ i - 1) hi), hN⟩, ho, hs⟩, (dvd_two_pow_sub_one_iff ho).1 hdvd⟩
    · intro hd
      obtain ⟨hm, hdvd⟩ := mem_filter.1 hd
      obtain ⟨_, ho, hs⟩ := mem_filter.1 hm
      exact mem_filter.2 ⟨Nat.mem_divisors.2 ⟨(dvd_two_pow_sub_one_iff ho).2 hdvd, hn⟩, hs⟩
  change ∑ i ∈ H, sieveFactor (2 ^ i - 1) ≤ _
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  calc
    (∑ d ∈ F, ∑ i ∈ H, if ordTwo d ∣ i then sieveWeight d else 0) ≤
        ∑ d ∈ F, (L : ℝ) * (sieveWeight d / ordTwo d) := by
      apply sum_le_sum
      intro d hd
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h := mul_le_mul_of_nonneg_right
        (card_order_multiples_le L (ordTwo d) (ordTwo_pos (mem_filter.1 hd).2.1))
        (sieveWeight_nonneg d)
      convert h using 1
      ring
    _ ≤ (L : ℝ) * romanoffConstant := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      unfold romanoffConstant
      convert romanoff_summable.sum_le_tsum F (fun d _ => ?_) using 1
      · apply sum_congr rfl
        intro d hd
        rw [ite_eq_left (mem_filter.1 hd).2]
      · split_ifs
        · exact div_nonneg (sieveWeight_nonneg d) (Nat.cast_nonneg _)
        · exact le_rfl

open MeasureTheory
open scoped Interval

/-- The integer-frequency phase `exp(2πixn)`. -/
noncomputable def phase (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ))

lemma phase_eq_circleExp (n : ℤ) (x : ℝ) : phase n x = E8.circleExp ((n : ℝ) * x) := by
  unfold phase E8.circleExp
  push_cast
  congr 1
  ring

lemma phase_continuous (n : ℤ) : Continuous (phase n) := by
  unfold phase
  fun_prop

lemma phase_add (m n : ℤ) (x : ℝ) : phase (m + n) x = phase m x * phase n x := by
  rw [phase, phase, phase, ← Complex.exp_add]; push_cast; ring_nf

lemma phase_conj (n : ℤ) (x : ℝ) : (starRingEnd ℂ) (phase n x) = phase (-n) x := by
  unfold phase
  rw [← Complex.exp_conj]
  simp only [map_mul, map_intCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
  ring_nf

lemma phase_norm (n : ℤ) (x : ℝ) : ‖phase n x‖ = 1 := by
  unfold phase
  rw [show (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) =
    ((n * (2 * Real.pi) * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma integral_phase (n : ℤ) : (∫ x : ℝ in 0..1, phase n x) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n; simp [phase]
  · rw [ite_eq_right hn]
    unfold phase
    have hc : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast hn)
        (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    rw [integral_exp_mul_complex hc]
    simp [Complex.exp_int_mul_two_pi_mul_I]

/-- Parseval in the form that allows repeated frequencies. -/
theorem integral_fourier_energy {ι : Type*} (s : Finset ι) (freq : ι → ℤ) (a : ι → ℝ) :
    (∫ x : ℝ in 0..1, ‖∑ i ∈ s, (a i : ℂ) * phase (freq i) x‖ ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, if freq i = freq j then a i * a j else 0 := by
  classical
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_mul, Complex.ofReal_zero]
  have hexpand (x : ℝ) :
      ((‖∑ i ∈ s, (a i : ℂ) * phase (freq i) x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, ((a i : ℂ) * (a j : ℂ)) * phase (freq i - freq j) x := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [map_sum, map_mul, Complex.conj_ofReal, phase_conj, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sub_eq_add_neg, phase_add]
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul, integral_phase]
      simp [sub_eq_zero]
    · intro j hj
      exact (continuous_const.mul (phase_continuous _)).intervalIntegrable 0 1
  · intro i hi
    exact (continuous_finsetSum _ (fun j _ => continuous_const.mul (phase_continuous _))).intervalIntegrable 0 1

private def shift (j : ℕ) : ℕ := 2 ^ (j + 1)

lemma sieveFactor_shift_le (i j : ℕ) (hij : i < j) :
    sieveFactor (shift j - shift i) ≤ 2 * sieveFactor (2 ^ (j - i) - 1) := by
  have he : shift j - shift i = shift i * (2 ^ (j - i) - 1) := by
    have h : j + 1 = i + 1 + (j - i) := by omega
    rw [shift, shift, h, pow_add, Nat.mul_sub, mul_one]
  have hd : 2 ^ (j - i) - 1 ≠ 0 := by have := two_le_two_pow (l := j - i) (by omega); omega
  have htwo : 2 ∉ (2 ^ (j - i) - 1).primeFactors := by
    intro h
    have ho := odd_two_pow_sub_one (i := j - i) (by omega)
    exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors h))
  rw [he, sieveFactor, Nat.primeFactors_mul (by unfold shift; positivity) hd,
    shift, Nat.primeFactors_pow _ (by omega), Nat.prime_two.primeFactors, singleton_union,
    prod_insert htwo]
  norm_num [sieveFactor]

/-- Prime range used in the paper, inclusive of the upper endpoint `3Y`. -/
noncomputable def primes (Y : ℝ) : Finset ℕ := (Ioc 0 ⌊3 * Y⌋₊).filter Nat.Prime

/-- Unnormalised weighted correlation of two distinct shifts (or the diagonal). -/
noncomputable def correlation (P : Finset ℕ) (a : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ q ∈ P, ∑ p ∈ P, if p + shift i = q + shift j then a p * a q else 0

lemma correlation_comm (P : Finset ℕ) (a : ℕ → ℝ) (i j : ℕ) :
    correlation P a i j = correlation P a j i := by
  unfold correlation
  rw [Finset.sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases h : p + shift i = q + shift j <;> simp [h, eq_comm, mul_comm]

lemma correlation_eq_pairs (P : Finset ℕ) (a : ℕ → ℝ) (i j d : ℕ)
    (hd : shift i + d = shift j) :
    correlation P a i j = ∑ q ∈ P.filter (fun q => q + d ∈ P), a (q + d) * a q := by
  unfold correlation
  rw [sum_filter]
  apply sum_congr rfl
  intro q _
  have h (p : ℕ) : p + shift i = q + shift j ↔ p = q + d := by omega
  simp only [h, Finset.sum_ite_eq']

lemma correlation_self (P : Finset ℕ) (a : ℕ → ℝ) (i : ℕ) :
    correlation P a i i = ∑ p ∈ P, a p ^ 2 := by
  rw [correlation_eq_pairs P a i i 0 (by simp)]
  simp [pow_two]

lemma correlation_le_count (P : Finset ℕ) (a : ℕ → ℝ) (B : ℝ) (i j d : ℕ)
    (hd : shift i + d = shift j) (ha : ∀ p ∈ P, 0 ≤ a p ∧ a p ≤ B) :
    correlation P a i j ≤ ((P.filter (fun q => q + d ∈ P)).card : ℝ) * B ^ 2 := by
  rw [correlation_eq_pairs P a i j d hd, pow_two, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro q hq
  obtain ⟨hq, hqd⟩ := mem_filter.1 hq
  exact mul_le_mul (ha _ hqd).2 (ha _ hq).2 (ha _ hq).1 ((ha _ hqd).1.trans (ha _ hqd).2)

/-- Summing correlations converts the two directions of each gap to a linear Euler-factor sum. -/
lemma sum_correlation_le (P : Finset ℕ) (a : ℕ → ℝ) (L : ℕ) (D A : ℝ) (g : ℕ → ℝ)
    (hA : 0 ≤ A) (hg : ∀ k, 0 ≤ g k)
    (hdiag : ∀ i ∈ range L, correlation P a i i ≤ D)
    (hoff : ∀ i ∈ range L, ∀ j ∈ range L, i < j → correlation P a i j ≤ A * g (j - i)) :
    ∑ i ∈ range L, ∑ j ∈ range L, correlation P a i j ≤
      (L : ℝ) * (D + 2 * A * ∑ k ∈ Ico 1 L, g k) := by
  classical
  have hs (F : Finset ℕ) (m : ℕ → ℕ) (hm : Set.InjOn m (F : Set ℕ))
      (hF : ∀ j ∈ F, m j ∈ Ico 1 L) : ∑ j ∈ F, A * g (m j) ≤ A * ∑ k ∈ Ico 1 L, g k := by
    rw [← (sum_image (g := m) (f := fun k => A * g k) hm), mul_sum]
    exact sum_le_sum_of_subset_of_nonneg
      (by intro k hk; obtain ⟨j, hj, rfl⟩ := mem_image.1 hk; exact hF _ hj)
      (fun k _ _ => mul_nonneg hA (hg k))
  rw [show (L : ℝ) * (D + 2 * A * ∑ k ∈ Ico 1 L, g k) =
    ∑ _i ∈ range L, (D + 2 * A * ∑ k ∈ Ico 1 L, g k) by
      simp only [sum_const, card_range, nsmul_eq_mul] ]
  apply sum_le_sum
  intro i hi
  have hsplit : ∑ j ∈ range L, correlation P a i j ≤
      ∑ j ∈ range L, ((if j = i then D else 0) + (if i < j then A * g (j-i) else 0) +
        (if j < i then A * g (i-j) else 0)) := by
    apply sum_le_sum
    intro j hj
    rcases lt_trichotomy i j with h | rfl | h
    · simpa [h, h.ne.symm, h.not_gt] using hoff _ hi _ hj h
    · simpa using hdiag _ hi
    · rw [correlation_comm]
      simpa [h, h.ne, h.not_gt] using hoff _ hj _ hi h
  refine hsplit.trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left hi, ← sum_filter, ← sum_filter]
  have hu := hs ((range L).filter (fun j => i < j)) (fun j => j - i)
    (by
      intro j hj k hk he
      change j - i = k - i at he
      have hj' := (mem_filter.1 (show j ∈ (range L).filter (fun j => i < j) from hj)).2
      have hk' := (mem_filter.1 (show k ∈ (range L).filter (fun j => i < j) from hk)).2
      omega)
    (by intro j hj; simp only [mem_filter, mem_range] at hj; exact mem_Ico.2 (by omega))
  have hl := hs ((range L).filter (fun j => j < i)) (fun j => i - j)
    (by
      intro j hj k hk he
      change i - j = i - k at he
      have hj' := (mem_filter.1 (show j ∈ (range L).filter (fun j => j < i) from hj)).2
      have hk' := (mem_filter.1 (show k ∈ (range L).filter (fun j => j < i) from hk)).2
      omega)
    (by intro j hj; simp only [mem_filter, mem_range] at hj; exact mem_Ico.2 (by have := mem_range.1 hi; omega))
  linarith

/-- Trigonometric polynomial with nonnegative integer frequencies. -/
noncomputable def polynomial (P : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑ p ∈ P, (a p : ℂ) * phase p x

/-- The paper's normalized average of the phases at `2^1,...,2^L`. -/
noncomputable def powerAverage (L : ℕ) (x : ℝ) : ℂ :=
  (∑ i ∈ range L, phase (shift i : ℕ) x) / (L : ℂ)

lemma polynomial_continuous (P : Finset ℕ) (a : ℕ → ℝ) : Continuous (polynomial P a) := by
  exact continuous_finsetSum _ (fun p _ => continuous_const.mul (phase_continuous _))

lemma powerAverage_continuous (L : ℕ) : Continuous (powerAverage L) := by
  exact (continuous_finsetSum _ (fun i _ => phase_continuous _)).div_const _

lemma norm_powerAverage_le_one (L : ℕ) (x : ℝ) : ‖powerAverage L x‖ ≤ 1 := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp [powerAverage]
  rw [powerAverage, norm_div, Complex.norm_natCast, div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hL)]
  exact (norm_sum_le _ _).trans (by simp [phase_norm])

lemma integral_polynomial_sq (P : Finset ℕ) (a : ℕ → ℝ) :
    (∫ x : ℝ in 0..1, ‖polynomial P a x‖ ^ 2) = ∑ p ∈ P, a p ^ 2 := by
  simpa [polynomial, Finset.sum_ite_eq, pow_two] using integral_fourier_energy P (fun p : ℕ => (p : ℤ)) a

lemma energy_eq_correlation (P : Finset ℕ) (a : ℕ → ℝ) (L : ℕ) :
    (∫ x : ℝ in 0..1, ‖polynomial P a x * powerAverage L x‖ ^ 2) =
      (∑ i ∈ range L, ∑ j ∈ range L, correlation P a i j) / (L : ℝ) ^ 2 := by
  classical
  let F := range L ×ˢ P
  let f : ℕ × ℕ → ℤ := fun ip => (ip.2 + shift ip.1 : ℕ)
  let b : ℕ × ℕ → ℝ := fun ip => a ip.2
  have hmul (x : ℝ) : polynomial P a x * powerAverage L x =
      (∑ ip ∈ F, (b ip : ℂ) * phase (f ip) x) / (L : ℂ) := by
    dsimp only [F]
    rw [powerAverage, polynomial, ← mul_div_assoc, mul_comm (∑ p ∈ P, (a p : ℂ) * phase p x),
      sum_mul_sum, Finset.sum_product]
    congr 1
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro p hp
    simp only [b, f, Nat.cast_add, phase_add]
    ring
  simp_rw [hmul, norm_div, Complex.norm_natCast, div_pow]
  rw [intervalIntegral.integral_div, integral_fourier_energy]
  congr 1
  simp only [F, Finset.sum_product, f, b, Int.natCast_inj]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [correlation, sum_comm]

/-- The positive-shift restriction of the Selberg pair bound (I2). The count used here
contains both cutoffs; the usual I2 count with only the first cutoff is larger. -/
def SelbergPositive : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : ℝ) (d : ℕ), 2 ≤ Y → 0 < d → (d : ℝ) ≤ 3 * Y →
    (((primes Y).filter (fun q => q + d ∈ primes Y)).card : ℝ) ≤
      C * Y / Real.log Y ^ 2 * sieveFactor d

/-- Restrict the exact signed (I2) count to positive shifts and two bounded primes. -/
theorem selbergPositive_of_I2 (h : E8.I2) : SelbergPositive := by
  obtain ⟨C, hC, hs⟩ := h
  refine ⟨C, hC.le, ?_⟩
  intro Y d hY hd hd'
  have hsub : (primes Y).filter (fun q => q + d ∈ primes Y) ⊆ E8.shiftedPrimePairs Y (d : ℤ) := by
    intro q hq
    obtain ⟨hq₁, hq₂⟩ := mem_filter.1 hq
    have hle := (mem_Ioc.1 (mem_filter.1 hq₁).1).2
    have hq₁p := (mem_filter.1 hq₁).2
    have hq₂p := (mem_filter.1 hq₂).2
    unfold E8.shiftedPrimePairs
    refine mem_filter.2 ⟨mem_range.2 (by omega), hq₁p, ?_⟩
    exact (show Nat.Prime ((q : ℤ) + (d : ℤ)).toNat by exact_mod_cast hq₂p)
  have hraw := hs Y (d : ℤ) hY (by exact_mod_cast hd.ne') (by simpa using hd')
  have hcard : (((primes Y).filter (fun q => q + d ∈ primes Y)).card : ℝ) ≤
      ((E8.shiftedPrimePairs Y (d : ℤ)).card : ℝ) := by exact_mod_cast card_le_card hsub
  exact hcard.trans (by
    simpa only [Int.natAbs_natCast, sieveFactor, add_comm (1 : ℝ)] using hraw)

lemma weighted_diagonal (Y : ℝ) (a : ℕ → ℝ) (i : ℕ) (hY : 2 ≤ Y)
    (ha : ∀ p ∈ primes Y, 0 ≤ a p ∧ a p ≤ Real.log p) :
    correlation (primes Y) a i i ≤ (3 * Real.log 4 * Y) * Real.log (3 * Y) := by
  have hpr {p : ℕ} (hp : p ∈ primes Y) : 0 < (p : ℝ) ∧ (p : ℝ) ≤ 3 * Y := by
    have hr := mem_Ioc.1 (mem_filter.1 hp).1
    exact ⟨by exact_mod_cast hr.1, (Nat.le_floor_iff (by linarith : 0 ≤ 3 * Y)).1 hr.2⟩
  rw [correlation_self]
  calc
    (∑ p ∈ primes Y, a p ^ 2) ≤ ∑ p ∈ primes Y, Real.log p * Real.log (3 * Y) := by
      apply sum_le_sum
      intro p hp
      have hlog := Real.log_le_log (hpr hp).1 (hpr hp).2
      rw [pow_two]
      exact mul_le_mul (ha _ hp).2 ((ha _ hp).2.trans hlog) (ha _ hp).1 ((ha _ hp).1.trans (ha _ hp).2)
    _ = Chebyshev.theta (3 * Y) * Real.log (3 * Y) := by rw [← sum_mul]; rfl
    _ ≤ (3 * Real.log 4 * Y) * Real.log (3 * Y) := by
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
      have ht := Chebyshev.theta_le_log4_mul_x (x := 3 * Y) (by linarith)
      linarith only [ht]

lemma weighted_off_diagonal (C Y : ℝ) (a : ℕ → ℝ) (L i j : ℕ) (hC : 0 ≤ C)
    (hY : 2 ≤ Y) (hshift : (2 : ℝ) ^ L ≤ 3 * Y) (hj : j ∈ range L) (hij : i < j)
    (ha : ∀ p ∈ primes Y, 0 ≤ a p ∧ a p ≤ Real.log p)
    (hs : ∀ d : ℕ, 0 < d → (d : ℝ) ≤ 3 * Y →
      (((primes Y).filter (fun q => q + d ∈ primes Y)).card : ℝ) ≤
        C * Y / Real.log Y ^ 2 * sieveFactor d) :
    correlation (primes Y) a i j ≤ (18 * C * Y) * sieveFactor (2 ^ (j - i) - 1) := by
  have hj' := mem_range.1 hj
  have hlt : shift i < shift j := Nat.pow_lt_pow_right (by norm_num) (by omega)
  let d := shift j - shift i
  have hd : 0 < d := by dsimp [d]; omega
  have hd' : (d : ℝ) ≤ 3 * Y := by
    calc (d : ℝ) ≤ (shift j : ℝ) := by exact_mod_cast Nat.sub_le (shift j) (shift i)
      _ ≤ (2 : ℝ) ^ L := by
        unfold shift; push_cast
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 3 * Y := hshift
  have ha' (p : ℕ) (hp : p ∈ primes Y) : 0 ≤ a p ∧ a p ≤ Real.log (3 * Y) := by
    have hr := mem_Ioc.1 (mem_filter.1 hp).1
    exact ⟨(ha _ hp).1, (ha _ hp).2.trans (Real.log_le_log (by exact_mod_cast hr.1)
      ((Nat.le_floor_iff (by linarith : 0 ≤ 3 * Y)).1 hr.2))⟩
  have hln : 0 < Real.log Y := Real.log_pos (by linarith)
  have hl : Real.log (3 * Y) ≤ 3 * Real.log Y := by
    have hYsq : 3 ≤ Y ^ 2 := by nlinarith [sq_nonneg (Y - 2)]
    have hp : 3 * Y ≤ Y ^ 3 := by nlinarith only [mul_le_mul_of_nonneg_left hYsq (show 0 ≤ Y by linarith)]
    calc Real.log (3 * Y) ≤ Real.log (Y ^ (3 : ℕ)) := Real.log_le_log (by linarith) hp
      _ = 3 * Real.log Y := by rw [Real.log_pow]; norm_num
  have hl2 : Real.log (3 * Y) ^ 2 ≤ 9 * Real.log Y ^ 2 := by
    have hp := pow_le_pow_left₀ (Real.log_nonneg (show 1 ≤ 3 * Y by linarith)) hl 2
    nlinarith only [hp]
  calc
    correlation (primes Y) a i j ≤ _ := correlation_le_count _ _ (Real.log (3 * Y)) _ _ d
      (by dsimp [d]; omega) ha'
    _ ≤ (C * Y / Real.log Y ^ 2 * sieveFactor d) * (9 * Real.log Y ^ 2) := by
      exact mul_le_mul (hs d hd hd') hl2 (sq_nonneg _) (by positivity [sieveFactor_nonneg d])
    _ = 9 * C * Y * sieveFactor d := by field_simp [hln.ne']
    _ ≤ (18 * C * Y) * sieveFactor (2 ^ (j - i) - 1) := by
      calc
        9 * C * Y * sieveFactor d ≤ 9 * C * Y * (2 * sieveFactor (2 ^ (j - i) - 1)) :=
          mul_le_mul_of_nonneg_left (sieveFactor_shift_le i j hij) (by positivity)
        _ = _ := by ring

/-- Weighted prime Fourier sum from Lemma 6.2. -/
noncomputable def primeSum (w : ℝ → ℝ) (Y : ℝ) : ℝ → ℂ :=
  polynomial (primes Y) (fun p => w (p / Y) * Real.log p)

/-- Weighted odd-integer model Fourier sum from Lemma 6.2. -/
noncomputable def modelSum (w : ℝ → ℝ) (Y : ℝ) : ℝ → ℂ :=
  polynomial ((Ioc 0 ⌊3 * Y⌋₊).filter Odd) (fun m => 2 * w (m / Y))

/-- The `S₀` clause is unconditional and has constant 12. -/
theorem model_energy (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1) (Y : ℝ)
    (hY : 0 ≤ Y) (L : ℕ) :
    (∫ x : ℝ in 0..1, ‖modelSum w Y x * powerAverage L x‖ ^ 2) ≤
      (∫ x : ℝ in 0..1, ‖modelSum w Y x‖ ^ 2) ∧
    (∫ x : ℝ in 0..1, ‖modelSum w Y x‖ ^ 2) ≤ 12 * Y := by
  have hcont : Continuous (modelSum w Y) := polynomial_continuous _ _
  constructor
  · apply intervalIntegral.integral_mono_on (by norm_num)
      (((hcont.mul (powerAverage_continuous L)).norm.pow 2).intervalIntegrable 0 1)
      ((hcont.norm.pow 2).intervalIntegrable 0 1)
    intro x _
    change ‖modelSum w Y x * powerAverage L x‖ ^ 2 ≤ ‖modelSum w Y x‖ ^ 2
    rw [norm_mul]
    apply pow_le_pow_left₀ (by positivity) _ 2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_powerAverage_le_one L x) (norm_nonneg _)
  · let M := (Ioc 0 ⌊3 * Y⌋₊).filter (fun m : ℕ => Odd m)
    rw [modelSum, integral_polynomial_sq]
    change ∑ m ∈ M, (2 * w (m / Y)) ^ 2 ≤ 12 * Y
    have hc : (M.card : ℝ) ≤ 3 * Y := by
      have h := card_le_card (filter_subset (fun m : ℕ => Odd m) (Ioc 0 ⌊3 * Y⌋₊))
      rw [Nat.card_Ioc, Nat.sub_zero] at h
      exact (show (M.card : ℝ) ≤ (⌊3 * Y⌋₊ : ℝ) by exact_mod_cast h).trans (Nat.floor_le (by positivity))
    calc
      (∑ m ∈ M, (2 * w (m / Y)) ^ 2) ≤ ∑ _m ∈ M, (4 : ℝ) := by
        apply sum_le_sum
        intro m hm
        have he := hw ((m : ℝ) / Y)
        have hp := pow_le_pow_left₀ (show 0 ≤ 2 * w (m / Y) by linarith [he.1])
          (show 2 * w (m / Y) ≤ 2 by linarith [he.2]) 2
        norm_num at hp
        exact hp
      _ ≤ 12 * Y := by rw [sum_const, nsmul_eq_mul]; linarith only [hc]

/-- The weighted prime energy is `O(Y)`, conditional only on the positive-shift
part of (I2). The explicit window conditions isolate the choice of `L`. -/
theorem prime_energy (hs : SelbergPositive) (B : ℝ) :
    ∃ K : ℝ, ∀ (w : ℝ → ℝ) (Y : ℝ) (L : ℕ),
      (∀ t, 0 ≤ w t ∧ w t ≤ 1) → 2 ≤ Y → 0 < L → (2 : ℝ) ^ L ≤ 3 * Y →
      Real.log (3 * Y) ≤ B * L →
      (∫ x : ℝ in 0..1, ‖primeSum w Y x * powerAverage L x‖ ^ 2) ≤ K * Y := by
  obtain ⟨C, hC, hs⟩ := hs
  refine ⟨3 * Real.log 4 * B + 36 * C * romanoffConstant, ?_⟩
  intro w Y L hw hY hL hshift hlog
  let a : ℕ → ℝ := fun p => w (p / Y) * Real.log p
  have ha : ∀ p ∈ primes Y, 0 ≤ a p ∧ a p ≤ Real.log p := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.one_lt.le
    have hl := Real.log_nonneg hp1
    have ht := hw ((p : ℝ) / Y)
    exact ⟨mul_nonneg ht.1 hl, by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 hl⟩
  rw [primeSum, energy_eq_correlation]
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  let D := (3 * Real.log 4 * Y) * Real.log (3 * Y)
  let A := 18 * C * Y
  let g : ℕ → ℝ := fun k => sieveFactor (2 ^ k - 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD (i : ℕ) (_ : i ∈ range L) : correlation (primes Y) a i i ≤ D :=
    weighted_diagonal Y a i hY ha
  have hO (i : ℕ) (_ : i ∈ range L) (j : ℕ) (hj : j ∈ range L) (hij : i < j) :
      correlation (primes Y) a i j ≤ A * g (j-i) :=
    weighted_off_diagonal C Y a L i j hC hY hshift hj hij ha (fun d hd hd' => hs Y d hY hd hd')
  have hD' : D ≤ (3 * Real.log 4 * Y) * (B * L) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hG : ∑ k ∈ Ico 1 L, g k ≤ (L : ℝ) * romanoffConstant := romanoff_mean L
  have hsum := sum_correlation_le (primes Y) a L D A g hA (fun k => sieveFactor_nonneg _) hD hO
  calc
    ((∑ i ∈ range L, ∑ j ∈ range L, correlation (primes Y) a i j) / (L : ℝ) ^ 2)
        ≤ ((L : ℝ) * ((3 * Real.log 4 * Y) * (B * L) + 2 * A * ((L : ℝ) * romanoffConstant))) /
          (L : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact hsum.trans (mul_le_mul_of_nonneg_left
        (add_le_add hD' (mul_le_mul_of_nonneg_left hG (by positivity))) hLr.le)
    _ = (3 * Real.log 4 * B + 36 * C * romanoffConstant) * Y := by
      unfold A
      field_simp [hLr.ne']
      ring

/-- `⌊log₂(Y/(16h))⌋` for the window in the proof. -/
noncomputable def paperLength (Y : ℝ) (h : ℕ) : ℕ :=
  ⌊Real.log (Y / (16 * h)) / Real.log 2⌋₊

/-- Uniform window estimates when `16h ≤ √Y`, a convenient sufficient large-block regime. -/
theorem paperLength_bounds (Y : ℝ) (h : ℕ) (hY : 3 ≤ Y) (hh : 1 ≤ h)
    (hsmall : (16 * (h : ℝ)) ^ 2 ≤ Y) :
    0 < paperLength Y h ∧ (2 : ℝ) ^ paperLength Y h ≤ 3 * Y ∧
      Real.log (3 * Y) ≤ 8 * paperLength Y h := by
  let D : ℝ := 16 * h
  let R : ℝ := Y / D
  let l : ℝ := Real.log R / Real.log 2
  let L := paperLength Y h
  have hD : 16 ≤ D := by
    have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
    dsimp [D]; linarith
  have hD0 : 0 < D := by linarith
  have hDR : D ≤ R := (le_div_iff₀ hD0).2 (by simpa only [pow_two] using hsmall)
  have hR2 : 2 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hRY : R ≤ Y := by
    apply (div_le_iff₀ hD0).2
    have hD1 : 1 ≤ D := by linarith
    have hY0 : 0 ≤ Y := by linarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hD1 hY0
  have hYR : Y ≤ R ^ 2 := by
    have hp : R * D = Y := by dsimp [R]; exact div_mul_cancel₀ _ hD0.ne'
    nlinarith only [mul_le_mul_of_nonneg_left hDR hR0.le, hp]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 ≤ 1 := by
    have hl := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)) (by norm_num)
    linarith
  have hl : 1 ≤ l := (le_div_iff₀ hlog2).2 (by simpa using Real.log_le_log (by norm_num) hR2)
  have hLdef : L = ⌊l⌋₊ := rfl
  have hL : 1 ≤ L := by
    rw [hLdef, Nat.le_floor_iff (by linarith : 0 ≤ l)]
    exact_mod_cast hl
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hfloor : (L : ℝ) ≤ l := by rw [hLdef]; exact Nat.floor_le (by linarith)
  have hfloor' : l < (L : ℝ) + 1 := by rw [hLdef]; exact Nat.lt_floor_add_one l
  have hL2 : (2 : ℝ) ^ L ≤ R := by
    apply (Real.log_le_log_iff (by positivity) hR0).1
    rw [Real.log_pow]
    exact (le_div_iff₀ hlog2).1 hfloor
  have hlogYR : Real.log Y ≤ 2 * Real.log R := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (show 0 < Y by linarith) hYR
  have hlog3Y : Real.log (3 * Y) ≤ 2 * Real.log Y := by
    have hY0 : 0 ≤ Y := by linarith
    have hp : 3 * Y ≤ Y ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hY hY0
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (show 0 < 3 * Y by linarith) hp
  have hLc : Real.log R < ((L : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).1 hfloor'
  have hlast : ((L : ℝ) + 1) * Real.log 2 ≤ (L : ℝ) + 1 := by
    simpa using mul_le_mul_of_nonneg_left hlog2' (show 0 ≤ (L : ℝ) + 1 by positivity)
  exact ⟨by omega, hL2.trans (hRY.trans (by linarith)), by linarith⟩

/-- Lemma 6.2 for the paper's specific length, in a sufficient large-block regime. -/
theorem lemma_6_2 (hs : E8.I2) :
    ∃ K : ℝ, ∀ (w : ℝ → ℝ) (Y : ℝ) (h : ℕ),
      (∀ t, 0 ≤ w t ∧ w t ≤ 1) → 3 ≤ Y → 1 ≤ h → (16 * (h : ℝ)) ^ 2 ≤ Y →
      (∫ x : ℝ in 0..1, ‖primeSum w Y x * powerAverage (paperLength Y h) x‖ ^ 2) ≤ K * Y ∧
      (∫ x : ℝ in 0..1, ‖modelSum w Y x * powerAverage (paperLength Y h) x‖ ^ 2) ≤
        (∫ x : ℝ in 0..1, ‖modelSum w Y x‖ ^ 2) ∧
      (∫ x : ℝ in 0..1, ‖modelSum w Y x‖ ^ 2) ≤ 12 * Y := by
  obtain ⟨K, hK⟩ := prime_energy (selbergPositive_of_I2 hs) 8
  refine ⟨K, ?_⟩
  intro w Y h hw hY hh hsmall
  obtain ⟨hL, hpow, hlog⟩ := paperLength_bounds Y h hY hh hsmall
  exact ⟨hK w Y _ hw (by linarith) hL hpow hlog, model_energy w hw Y (by linarith) _⟩

open Filter in
/-- The large-block regime above follows eventually from the paper's logarithmic budget. -/
theorem paper_budget_eventually :
    ∀ᶠ Y : ℝ in atTop, 3 ≤ Y ∧ ∀ h : ℕ,
      (h : ℝ) ≤ (11 / 10 : ℝ) * Real.log Y → (16 * (h : ℝ)) ^ 2 ≤ Y := by
  have hs := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 32 by norm_num)
  filter_upwards [eventually_ge_atTop (3 : ℝ), hs] with Y hY hsmall
  refine ⟨hY, fun h hh => ?_⟩
  have hY0 : 0 ≤ Y := by linarith
  have hl : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hsmall
  apply (Real.le_sqrt (by positivity) hY0).1
  linarith [Real.sqrt_nonneg Y]

lemma phase_cast_shift (j : ℕ) : ((shift j : ℕ) : ℝ) = (2:ℝ)^(j+1) := by
  simp [shift]

end E8.Romanoff

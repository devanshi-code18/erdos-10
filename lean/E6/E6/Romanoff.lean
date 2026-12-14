import E6.VarianceBound

/-!
# Theorem 8.11, "moreover", second part: `Σ_{e odd squarefree} w(e)/T_e < ∞` (Romanoff's argument)

Elementary proof from Chebyshev's bound `primorial n ≤ 4^n` (Mathlib `primorial_le_four_pow`):
* `Σ_{2^i < p ≤ 2^{i+1}} 1/p ≤ 4/i`, hence `Σ_{p ≤ 2^m} 1/p ≤ 1/2 + 4(1 + log m)`;
* for `N ≤ 2^B`, `Σ_{q | N} 1/q ≤ Σ_{p ≤ 2^m} 1/p + B/(m 2^m)`;
* every odd `e` with `T_e < 2^{j+1}` divides `N_j = ∏_{1 ≤ l < 2^{j+1}} (2^l - 1) ≤ 2^{4^{j+1}}`, so
  `Σ_{T_e ∈ [2^j, 2^{j+1})} w(e) ≤ ∏_{q | N_j}(1 + 1/(q-2)) ≤ e^{16.5} (2j+2)^{12}`;
* dyadic grouping: `Σ w(e)/T_e ≤ Σ_j 2^{-j} e^{16.5}(2j+2)^{12} < ∞`.
-/

open Finset Real
open scoped Classical

namespace Erdos10.Variance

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
    apply Finset.prod_le_prod' (fun p hp => ?_)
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
lemma sum_inv_primes_le (m : ℕ) (hm : 1 ≤ m) :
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
        apply prod_le_prod' (fun q hq => ?_)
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
        Finset.prod_le_prod' (fun l _ => Nat.sub_le _ _)
    _ = 2 ^ (∑ l ∈ Ico 1 (2 ^ (j + 1)), l) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ (2 ^ (2 * j + 2)) := by
        apply Nat.pow_le_pow_right (by norm_num)
        calc ∑ l ∈ Ico 1 (2 ^ (j + 1)), l ≤ ∑ l ∈ Ico 1 (2 ^ (j + 1)), 2 ^ (j + 1) :=
              Finset.sum_le_sum (fun l hl => (mem_Ico.1 hl).2.le)
          _ ≤ 2 ^ (j + 1) * 2 ^ (j + 1) := by
              rw [sum_const, Nat.card_Ico, smul_eq_mul]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = 2 ^ (2 * j + 2) := by rw [← pow_add]; ring_nf

lemma prime_dvd_Nj_ne_two {j q : ℕ} (hq : q ∈ (Nj j).primeFactors) : 3 ≤ q := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  unfold Nj at hqd
  obtain ⟨l, hl, hdvd⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).1 hqd
  have h2l := two_le_two_pow (mem_Ico.1 hl).1
  have hodd : Odd (2 ^ l - 1) := by
    have : Even (2 ^ l) := (Nat.even_pow.2 ⟨even_two, by have := (mem_Ico.1 hl).1; omega⟩)
    exact Nat.Even.sub_odd (by omega) this odd_one
  have : q ≠ 2 := by
    rintro rfl; exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hdvd)
  have := hqp.two_le; omega

lemma dvd_Nj {e j : ℕ} (he : Odd e) (hT : ordTwo e < 2 ^ (j + 1)) : e ∣ Nj j := by
  haveI : NeZero e := ⟨by rintro rfl; simp at he⟩
  have hTpos := ordTwo_pos he
  have h1 : e ∣ 2 ^ ordTwo e - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, ordTwo, pow_orderOf_eq_one, sub_self]
  exact h1.trans (Finset.dvd_prod_of_mem (fun l => 2 ^ l - 1) (mem_Ico.2 ⟨hTpos, hT⟩))

/-- `Σ_{q | N_j} 1/(q - 2) ≤ 3(1/2 + 4(1 + log(2j+2)) + 1)`. -/
lemma sum_w_Nj_le (j : ℕ) :
    ∑ q ∈ (Nj j).primeFactors, ((q : ℝ) - 2)⁻¹ ≤ 3 * (1 / 2 + 4 * (1 + Real.log (2 * j + 2)) + 1) := by
  have h1 : ∑ q ∈ (Nj j).primeFactors, ((q : ℝ) - 2)⁻¹ ≤ ∑ q ∈ (Nj j).primeFactors, 3 * ((1 : ℝ) / q) := by
    apply sum_le_sum
    intro q hq
    have h3 : (3 : ℝ) ≤ q := by exact_mod_cast prime_dvd_Nj_ne_two hq
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    rw [show 3 * (1 / (q : ℝ)) * (q - 2) = 3 - 6 / q by field_simp; ring]
    have : 6 / (q : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have h2 := sum_inv_primeFactors_le (Nj j) (2 ^ (2 * j + 2)) (2 * j + 2) (Nj_pos j) (Nj_le j) (by omega)
  have h3 := sum_inv_primes_le (2 * j + 2) (by omega)
  have h4 : ((2 ^ (2 * j + 2) : ℕ) : ℝ) / (((2 * j + 2 : ℕ) : ℝ) * 2 ^ (2 * j + 2)) ≤ 1 := by
    push_cast
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ 2 * j + 2 := by linarith [show (0 : ℝ) ≤ j by positivity]
    nlinarith [show (0 : ℝ) < 2 ^ (2 * j + 2) by positivity]
  rw [← mul_sum] at h1
  have hcast : ((2 * j + 2 : ℕ) : ℝ) = 2 * j + 2 := by push_cast; ring
  rw [hcast] at h3
  linarith

/-- `Σ_{e ∈ F} w(e) ≤ ∏_{q | N_j} (1 + 1/(q-2))` for odd squarefree `e` with `T_e < 2^{j+1}`. -/
lemma sum_ww_le_prod (j : ℕ) (F : Finset ℕ) (hF : ∀ e ∈ F, Odd e ∧ Squarefree e ∧ ordTwo e < 2 ^ (j + 1)) :
    ∑ e ∈ F, ww e ≤ ∏ q ∈ (Nj j).primeFactors, (((q : ℝ) - 2)⁻¹ + 1) := by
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
  calc ∑ e ∈ F, ww e = ∑ t ∈ F.image Nat.primeFactors, ∏ q ∈ t, ((q : ℝ) - 2)⁻¹ := by
        rw [Finset.sum_image hinj]; rfl
    _ ≤ ∑ t ∈ (Nj j).primeFactors.powerset, ∏ q ∈ t, ((q : ℝ) - 2)⁻¹ := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro t ht _
        apply prod_nonneg
        intro q hq
        have : (3 : ℝ) ≤ q := by exact_mod_cast prime_dvd_Nj_ne_two (mem_powerset.1 ht hq)
        have : (0 : ℝ) < q - 2 := by linarith
        positivity

/-- The dyadic bound `G_j = e^{16.5} (2j+2)^{12}`. -/
noncomputable def Gj (j : ℕ) : ℝ := Real.exp (33 / 2) * (2 * j + 2) ^ 12

lemma prod_le_Gj (j : ℕ) : ∏ q ∈ (Nj j).primeFactors, (((q : ℝ) - 2)⁻¹ + 1) ≤ Gj j := by
  calc ∏ q ∈ (Nj j).primeFactors, (((q : ℝ) - 2)⁻¹ + 1)
      ≤ ∏ q ∈ (Nj j).primeFactors, Real.exp (((q : ℝ) - 2)⁻¹) := by
        apply prod_le_prod₀
        · intro q hq
          have : (3 : ℝ) ≤ q := by exact_mod_cast prime_dvd_Nj_ne_two hq
          have : (0 : ℝ) < q - 2 := by linarith
          positivity
        · intro q _; exact Real.add_one_le_exp _
    _ = Real.exp (∑ q ∈ (Nj j).primeFactors, ((q : ℝ) - 2)⁻¹) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (3 * (1 / 2 + 4 * (1 + Real.log (2 * j + 2)) + 1)) := Real.exp_le_exp.2 (sum_w_Nj_le j)
    _ = Gj j := by
        unfold Gj
        have hpos : (0 : ℝ) < 2 * j + 2 := by positivity
        rw [show 3 * (1 / 2 + 4 * (1 + Real.log (2 * j + 2)) + 1) = 33 / 2 + 12 * Real.log (2 * j + 2) by ring,
          Real.exp_add, ← Real.log_rpow hpos, Real.exp_log (by positivity)]
        norm_cast

lemma summable_Gj : Summable (fun j : ℕ => Gj j * (1 / 2) ^ j) := by
  have h := (summable_nat_add_iff 1).2
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 12 (r := 1 / 2) (by norm_num))
  have h2 := h.mul_left (Real.exp (33 / 2) * 2 ^ 12 * 2)
  refine h2.congr (fun j => ?_)
  unfold Gj
  push_cast
  rw [show (2 * (j : ℝ) + 2) = 2 * ((j : ℝ) + 1) by ring, mul_pow, pow_succ]
  ring

/-- **Theorem 8.11, "moreover", second part (Romanoff).** `Σ_{e odd squarefree} w(e)/T_e < ∞`. -/
theorem romanoff_summable :
    Summable (fun e : ℕ => if Odd e ∧ Squarefree e then ww e / ordTwo e else 0) := by
  set f := fun e : ℕ => if Odd e ∧ Squarefree e then ww e / ordTwo e else 0
  have hww : ∀ e, Odd e → 0 ≤ ww e := by
    intro e he; unfold ww; apply prod_nonneg; intro q hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have : q ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.2 he) (even_iff_two_dvd.2 hqd)
    have h3 : (3 : ℝ) ≤ q := by have := hqp.two_le; exact_mod_cast (by omega : 3 ≤ q)
    have : (0 : ℝ) < q - 2 := by linarith
    positivity
  have hf0 : 0 ≤ f := by
    intro e; simp only [f]; split_ifs with h
    · exact div_nonneg (hww e h.1) (Nat.cast_nonneg _)
    · exact le_rfl
  refine summable_of_sum_le hf0 (c := ∑' j, Gj j * (1 / 2) ^ j) (fun u => ?_)
  set F := u.filter (fun e => Odd e ∧ Squarefree e)
  have h1 : ∑ e ∈ u, f e = ∑ e ∈ F, ww e / ordTwo e := by
    rw [sum_filter]
  rw [h1]
  set jf : ℕ → ℕ := fun e => Nat.log 2 (ordTwo e)
  rw [← Finset.sum_fiberwise_of_maps_to (t := F.image jf) (g := jf) (fun e he => mem_image_of_mem jf he)]
  calc ∑ j ∈ F.image jf, ∑ e ∈ F with jf e = j, ww e / ordTwo e
      ≤ ∑ j ∈ F.image jf, Gj j * (1 / 2) ^ j := by
        apply sum_le_sum
        intro j _
        have hfib : ∀ e ∈ F.filter (fun e => jf e = j), Odd e ∧ Squarefree e ∧ ordTwo e < 2 ^ (j + 1) := by
          intro e he
          simp only [F, mem_filter] at he
          refine ⟨he.1.2.1, he.1.2.2, ?_⟩
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (ordTwo e)
          simpa [jf, he.2] using this
        calc ∑ e ∈ F with jf e = j, ww e / ordTwo e
            ≤ ∑ e ∈ F with jf e = j, ww e * (1 / 2) ^ j := by
              apply sum_le_sum
              intro e he
              have hodd := (hfib e he).1
              have hT := ordTwo_pos hodd
              have hjT : 2 ^ j ≤ ordTwo e := by
                have := Nat.pow_log_le_self 2 (show ordTwo e ≠ 0 by omega)
                simp only [F, mem_filter] at he
                rwa [show Nat.log 2 (ordTwo e) = j from he.2] at this
              rw [div_eq_mul_inv]
              apply mul_le_mul_of_nonneg_left _ (hww e hodd)
              rw [one_div_pow, ← one_div]
              apply one_div_le_one_div_of_le (by positivity)
              exact_mod_cast hjT
          _ = (∑ e ∈ F with jf e = j, ww e) * (1 / 2) ^ j := by rw [sum_mul]
          _ ≤ Gj j * (1 / 2) ^ j := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact (sum_ww_le_prod j _ hfib).trans (prod_le_Gj j)
    _ ≤ ∑' j, Gj j * (1 / 2) ^ j :=
        summable_Gj.sum_le_tsum _ (fun j _ => by unfold Gj; positivity)

end Erdos10.Variance

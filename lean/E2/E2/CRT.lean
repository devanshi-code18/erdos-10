import Mathlib
import E2.Weight
import E2.Borrow
import E2.Equiv

/-!
# Paper v22, Proposition 9.15 `prop:cong-crt` (composite coprime blocks)

`crt_block K L` (for `1 ≤ K ≤ L`): an odd `n` with `2^{16L²} ≤ n ≤ 2^{16L²+2}` and, for each
`a ∈ [1, L]`, a shift `σ_a` that is a sum of exactly `K` distinct powers of two, `σ_a < 2^{L+K}`,
such that the `L` remainders `n − σ_a` (the shifts differ in one exponent `a`) are pairwise coprime,
composite, coprime to `2^d − 1` for every `d ≤ L` (so free of the primes of order at most `L`), and
each has a prime factor of multiplicity one. `size_bounds`: for such `n`,
`3L ≤ √(log n) ≤ 4L` and `2^{L+K} ≤ exp(√(log n))`, i.e. `L ≍ √(log n)` and the remainders lie in
`[n − exp(√(log n)), n]`. Since `L` is arbitrary, `n` is arbitrarily large. Kernel proofs.
-/
namespace Erdos10.E2.CRT

open Erdos10.E2.Weight Erdos10.E2.Borrow Erdos10.E2.Equiv Finset

/-- A Bertrand prime in `(2^j, 2^{j+1}]`. -/
noncomputable def bp (j : ℕ) : ℕ := Classical.choose (Nat.exists_prime_lt_and_le_two_mul (2 ^ j)
  (by positivity))

theorem bp_spec (j : ℕ) : (bp j).Prime ∧ 2 ^ j < bp j ∧ bp j ≤ 2 ^ (j + 1) := by
  have := Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (2 ^ j) (by positivity))
  refine ⟨this.1, this.2.1, ?_⟩
  have h3 := this.2.2
  rw [pow_succ, mul_comm]; exact h3

theorem bp_inj {i j : ℕ} (h : bp i = bp j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := (bp_spec i).2.2
    have h2 := (bp_spec j).2.1
    have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
    omega
  · have h1 := (bp_spec j).2.2
    have h2 := (bp_spec i).2.1
    have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hlt
    omega

/-- `M₀ = Π_{d=1}^{L} (2^d − 1)`. -/
def M0 (L : ℕ) : ℕ := ∏ d ∈ Icc 1 L, (2 ^ d - 1)

theorem M0_odd (L : ℕ) : M0 L % 2 = 1 := by
  unfold M0
  rw [Finset.prod_nat_mod]
  rw [Finset.prod_congr rfl (fun d hd => by
    have : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have : (2 ^ d - 1) % 2 = 1 := by
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [pow_succ]; have : 1 ≤ 2 ^ d' := Nat.one_le_two_pow; omega
    exact this)]
  simp

theorem M0_pos (L : ℕ) : 0 < M0 L := by
  have := M0_odd L; omega

theorem dvd_M0 (L d : ℕ) (hd1 : 1 ≤ d) (hdL : d ≤ L) : 2 ^ d - 1 ∣ M0 L :=
  Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hd1, hdL⟩)

theorem M0_le (L : ℕ) : M0 L ≤ 2 ^ (L * L) := by
  unfold M0
  calc ∏ d ∈ Icc 1 L, (2 ^ d - 1) ≤ ∏ d ∈ Icc 1 L, 2 ^ L := by
        refine Finset.prod_le_prod (fun d hd => ?_)
        have := (Finset.mem_Icc.mp hd).2
        have : 2 ^ d ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) this
        exact le_trans (Nat.sub_le _ _) this
    _ = 2 ^ (L * L) := by rw [Finset.prod_const, Nat.card_Icc, ← pow_mul]; simp

/-- A Bertrand prime above `2^L` does not divide `2 M₀`. -/
theorem bp_not_dvd (L j : ℕ) (hL : 1 ≤ L) (hj : L ≤ j) : ¬ bp j ∣ 2 * M0 L := by
  have hspec := bp_spec j
  have hbig : 2 ^ L < bp j := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hj) hspec.2.1
  intro hdvd
  rcases (Nat.Prime.dvd_mul hspec.1).mp hdvd with h | h
  · have := Nat.le_of_dvd (by norm_num) h
    have : 2 ≤ 2 ^ L := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hL)
    omega
  · unfold M0 at h
    obtain ⟨d, hd, hdd⟩ := hspec.1.prime.exists_mem_finset_dvd h
    have hdL := (Finset.mem_Icc.mp hd)
    have hpos : 0 < 2 ^ d - 1 := by
      have : 2 ≤ 2 ^ d := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hdL.1)
      omega
    have := Nat.le_of_dvd hpos hdd
    have : 2 ^ d ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hdL.2
    omega

/-- The prime attached to index `i ∈ [1, 2L]`: `P i ∈ (2^{L+i−1}, 2^{L+i}]`. -/
noncomputable def P (L i : ℕ) : ℕ := bp (L + i - 1)

/-- Exponent of the modulus at index `i`: `p_a²` at odd `i = 2a − 1`, `q_a` at even `i = 2a`. -/
def ex (i : ℕ) : ℕ := if i % 2 = 1 then 2 else 1

/-- The moduli of the Chinese remainder system. -/
noncomputable def md (L i : ℕ) : ℕ := if i = 0 then 2 * M0 L else P L i ^ ex i

/-- The residues: `m ≡ M₀ (mod 2M₀)`, `m ≡ 2^a + p_a (mod p_a²)`, `m ≡ 2^a (mod q_a)`. -/
noncomputable def rs (L i : ℕ) : ℕ :=
  if i = 0 then M0 L else if i % 2 = 1 then 2 ^ ((i + 1) / 2) + P L i else 2 ^ (i / 2)

theorem md_pos (L i : ℕ) : md L i ≠ 0 := by
  unfold md; split_ifs
  · have := M0_pos L; omega
  · exact pow_ne_zero _ (bp_spec _).1.ne_zero

theorem md_coprime (L : ℕ) (hL : 1 ≤ L) :
    Set.Pairwise (↑(range (2 * L + 1)) : Set ℕ) (Function.onFun Nat.Coprime (md L)) := by
  intro i hi j hj hij
  simp only [Function.onFun, md]
  have hP : ∀ i, (P L i).Prime := fun i => (bp_spec _).1
  have hnd : ∀ i, 1 ≤ i → Nat.Coprime (2 * M0 L) (P L i) := by
    intro i hi1
    exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (hP i)).mpr
      (bp_not_dvd L (L + i - 1) hL (by omega))))
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) hij
  · exact Nat.Coprime.pow_right _ (hnd j (by omega))
  · exact (Nat.Coprime.pow_right _ (hnd i (by omega))).symm
  · apply Nat.Coprime.pow
    rw [Nat.coprime_primes (hP i) (hP j)]
    intro heq
    have := bp_inj heq
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    omega

theorem prod_md_lt (L : ℕ) (hL : 1 ≤ L) : ∏ i ∈ range (2 * L + 1), md L i < 2 ^ (16 * L ^ 2) := by
  rw [Finset.prod_range_succ']
  have h0 : md L 0 ≤ 2 ^ (L * L + 1) := by
    simp only [md, ite_true]; rw [pow_succ]; have := M0_le L; omega
  have hi : ∀ i ∈ range (2 * L), md L (i + 1) ≤ 2 ^ (6 * L) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [md, Nat.add_one_ne_zero, ite_false]
    have hb := (bp_spec (L + (i + 1) - 1)).2.2
    have hb2 : bp (L + (i + 1) - 1) ≤ 2 ^ (3 * L) :=
      le_trans hb (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hex : ex (i + 1) ≤ 2 := by unfold ex; split_ifs <;> norm_num
    calc P L (i + 1) ^ ex (i + 1) ≤ P L (i + 1) ^ 2 :=
          Nat.pow_le_pow_right (bp_spec _).1.pos hex
      _ ≤ (2 ^ (3 * L)) ^ 2 := Nat.pow_le_pow_left hb2 2
      _ = 2 ^ (6 * L) := by rw [← pow_mul]; ring_nf
  have hprod : ∏ i ∈ range (2 * L), md L (i + 1) ≤ 2 ^ (12 * L ^ 2) := by
    calc ∏ i ∈ range (2 * L), md L (i + 1) ≤ ∏ i ∈ range (2 * L), 2 ^ (6 * L) :=
          Finset.prod_le_prod hi
      _ = 2 ^ (12 * L ^ 2) := by rw [Finset.prod_const, Finset.card_range, ← pow_mul]; ring_nf
  calc (∏ i ∈ range (2 * L), md L (i + 1)) * md L 0 ≤ 2 ^ (12 * L ^ 2) * 2 ^ (L * L + 1) :=
        Nat.mul_le_mul hprod h0
    _ = 2 ^ (13 * L ^ 2 + 1) := by rw [← pow_add]; ring_nf
    _ < 2 ^ (16 * L ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

/-- The solution `m` of the system with `2^{16L²} ≤ m < 2^{16L²+1}`. -/
theorem exists_m (L : ℕ) (hL : 1 ≤ L) :
    ∃ m, 2 ^ (16 * L ^ 2) ≤ m ∧ m < 2 ^ (16 * L ^ 2 + 1) ∧
      ∀ i ∈ range (2 * L + 1), m ≡ rs L i [MOD md L i] := by
  set PP := ∏ i ∈ range (2 * L + 1), md L i
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset (rs L) (md L) (range (2 * L + 1))
    (fun i _ => md_pos L i) (md_coprime L hL)
  have hPP := prod_md_lt L hL
  have hPPpos : 0 < PP := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => md_pos L i))
  set N := 2 ^ (16 * L ^ 2)
  refine ⟨N + (k + PP - N % PP) % PP, by omega, ?_, ?_⟩
  · have : (k + PP - N % PP) % PP < PP := Nat.mod_lt _ hPPpos
    rw [pow_succ]; omega
  · intro i hi
    have hdvd : md L i ∣ PP := Finset.dvd_prod_of_mem _ hi
    refine Nat.ModEq.trans ?_ (hk i hi)
    apply Nat.ModEq.of_dvd hdvd
    -- `N + (k + Π − N % Π) % Π ≡ k (mod Π)`
    have hNmod : N % PP < PP := Nat.mod_lt _ hPPpos
    have e1 : N = N % PP + PP * (N / PP) := (Nat.mod_add_div N PP).symm
    unfold Nat.ModEq
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : N + (k + PP - N % PP) = k + PP * (N / PP + 1) := by
      rw [Nat.mul_add, mul_one]; omega
    rw [this, Nat.add_mul_mod_self_left]

theorem coprime_pow_two_mersenne (a d : ℕ) (hd : 1 ≤ d) : Nat.Coprime (2 ^ a) (2 ^ d - 1) := by
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_two_left]
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [Nat.odd_iff, pow_succ]; have : 1 ≤ 2 ^ d' := Nat.one_le_two_pow; omega

/-- **Proposition 9.15 (composite coprime blocks).** For `1 ≤ K ≤ L` there is an odd `n` with
`2^{16L²} ≤ n ≤ 2^{16L²+2}`, a set `T` of `K − 1` exponents (all `> L`) and, for `a ∈ [1, L]`, the
shift `σ_a = Σ_{i ∈ T ∪ {a}} 2^i` of exactly `K` distinct powers, `σ_a < 2^{L+K}`, such that the
remainders `r_a = n − σ_a` are composite, pairwise coprime, coprime to `2^d − 1` for `1 ≤ d ≤ L`,
and each has a prime factor of multiplicity one. -/
theorem crt_block (K L : ℕ) (hK : 1 ≤ K) (hKL : K ≤ L) :
    ∃ n T, n % 2 = 1 ∧ 2 ^ (16 * L ^ 2) ≤ n ∧ n ≤ 2 ^ (16 * L ^ 2 + 2) ∧ T.card = K - 1 ∧
      (∀ a ∈ Icc 1 L, a ∉ T ∧ (insert a T).card = K ∧
        ∑ i ∈ insert a T, 2 ^ i < 2 ^ (L + K) ∧ ∑ i ∈ insert a T, 2 ^ i ≤ n) ∧
      (∀ a ∈ Icc 1 L, 1 < n - ∑ i ∈ insert a T, 2 ^ i ∧ ¬ (n - ∑ i ∈ insert a T, 2 ^ i).Prime ∧
        (∀ d ∈ Icc 1 L, Nat.Coprime (n - ∑ i ∈ insert a T, 2 ^ i) (2 ^ d - 1)) ∧
        ∃ p, p.Prime ∧ p ∣ n - ∑ i ∈ insert a T, 2 ^ i ∧ ¬ p ^ 2 ∣ n - ∑ i ∈ insert a T, 2 ^ i) ∧
      (∀ a ∈ Icc 1 L, ∀ b ∈ Icc 1 L, a ≠ b →
        Nat.Coprime (n - ∑ i ∈ insert a T, 2 ^ i) (n - ∑ i ∈ insert b T, 2 ^ i)) := by
  have hL : 1 ≤ L := le_trans hK hKL
  obtain ⟨m, hm1, hm2, hcong⟩ := exists_m L hL
  set T := (Icc 1 (K - 1)).image (fun j => L + j) with hT
  set s0 := ∑ i ∈ T, 2 ^ i with hs0
  have hTcard : T.card = K - 1 := by
    rw [hT, Finset.card_image_of_injective _ (fun x y h => by simpa using h), Nat.card_Icc]; omega
  have hTmem : ∀ i ∈ T, L < i ∧ i < L + K := by
    intro i hi; rw [hT, Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi; rw [Finset.mem_Icc] at hj; omega
  have hs0even : 2 ∣ s0 := Finset.dvd_sum (fun i hi => by
    have := (hTmem i hi).1
    exact dvd_pow_self 2 (by omega))
  have hs0lt : s0 < 2 ^ (L + K) := sum_pow_lt_of_lt T _ (fun i hi => (hTmem i hi).2)
  -- congruence facts
  have h0 := hcong 0 (by simp)
  simp only [md, rs, ite_true] at h0
  have hmodd : m % 2 = 1 := by
    have := Nat.ModEq.of_dvd (dvd_mul_right 2 (M0 L)) h0
    unfold Nat.ModEq at this; rw [this]; exact M0_odd L
  have hM0m : M0 L ∣ m := by
    have := Nat.ModEq.of_dvd (dvd_mul_left (M0 L) 2) h0
    exact (Nat.modEq_zero_iff_dvd).mp (this.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have hpowm : ∀ a ∈ Icc 1 L, 2 ^ a < m := by
    intro a ha
    have := (Finset.mem_Icc.mp ha).2
    have : 2 ^ a < 2 ^ (16 * L ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
    omega
  -- facts about `r a = m − 2^a`
  have hp_facts : ∀ a ∈ Icc 1 L, (P L (2 * a - 1)).Prime ∧ P L (2 * a - 1) ∣ m - 2 ^ a ∧
      ¬ P L (2 * a - 1) ^ 2 ∣ m - 2 ^ a := by
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    have hP := (bp_spec (L + (2 * a - 1) - 1)).1
    have hc := hcong (2 * a - 1) (Finset.mem_range.mpr (by omega))
    have hne : 2 * a - 1 ≠ 0 := by omega
    have hodd : (2 * a - 1) % 2 = 1 := by omega
    have hdiv : (2 * a - 1 + 1) / 2 = a := by omega
    simp only [md, rs, hne, hodd, if_false, if_true, ex, hdiv] at hc
    set p := P L (2 * a - 1)
    have hr : m - 2 ^ a ≡ p [MOD p ^ 2] := by
      have h2 : m - 2 ^ a + 2 ^ a = m := by have := hpowm a ha; omega
      rw [← h2, add_comm (2 ^ a) p] at hc
      exact Nat.ModEq.add_right_cancel' (2 ^ a) hc
    refine ⟨hP, ?_, ?_⟩
    · have := Nat.ModEq.of_dvd (dvd_pow_self p (by norm_num)) hr
      exact (Nat.modEq_zero_iff_dvd).mp (this.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)))
    · intro hdvd
      have h1 : p ≡ 0 [MOD p ^ 2] := hr.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd)
      have h2 : p ^ 2 ≤ p := Nat.le_of_dvd hP.pos ((Nat.modEq_zero_iff_dvd).mp h1)
      have h3 : 2 ≤ p := hP.two_le
      nlinarith
  have hq_facts : ∀ a ∈ Icc 1 L, (P L (2 * a)).Prime ∧ P L (2 * a) ∣ m - 2 ^ a := by
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    have hP := (bp_spec (L + 2 * a - 1)).1
    have hc := hcong (2 * a) (Finset.mem_range.mpr (by omega))
    have hne : 2 * a ≠ 0 := by omega
    have heven : ¬ (2 * a) % 2 = 1 := by omega
    have hdiv : 2 * a / 2 = a := by omega
    simp only [md, rs, hne, heven, if_false, ex, hdiv, pow_one] at hc
    exact ⟨hP, (Nat.modEq_iff_dvd' (le_of_lt (hpowm a ha))).mp hc.symm⟩
  have hpq : ∀ a ∈ Icc 1 L, P L (2 * a - 1) ≠ P L (2 * a) := by
    intro a ha heq
    have := bp_inj heq
    have := (Finset.mem_Icc.mp ha).1
    omega
  have hroddd : ∀ a ∈ Icc 1 L, (m - 2 ^ a) % 2 = 1 := by
    intro a ha
    have h1 := (Finset.mem_Icc.mp ha).1
    have : 2 ^ a % 2 = 0 := by
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rw [pow_succ]; simp
    have := hpowm a ha
    omega
  have hcopM : ∀ a ∈ Icc 1 L, ∀ d ∈ Icc 1 L, Nat.Coprime (m - 2 ^ a) (2 ^ d - 1) := by
    intro a ha d hd
    have hd' := Finset.mem_Icc.mp hd
    set g := Nat.gcd (m - 2 ^ a) (2 ^ d - 1)
    have hg1 : g ∣ m := (Nat.gcd_dvd_right _ _).trans ((dvd_M0 L d hd'.1 hd'.2).trans hM0m)
    have hg2 : g ∣ m - 2 ^ a := Nat.gcd_dvd_left _ _
    have hg3 : g ∣ 2 ^ a := by
      have := Nat.dvd_sub hg1 hg2
      rwa [Nat.sub_sub_self (le_of_lt (hpowm a ha))] at this
    have hg4 : g ∣ Nat.gcd (2 ^ a) (2 ^ d - 1) := Nat.dvd_gcd hg3 (Nat.gcd_dvd_right _ _)
    rw [coprime_pow_two_mersenne a d hd'.1] at hg4
    exact Nat.dvd_one.mp hg4
  -- the integer `n` and the shifts
  have hsig : ∀ a ∈ Icc 1 L, a ∉ T ∧ ∑ i ∈ insert a T, 2 ^ i = 2 ^ a + s0 := by
    intro a ha
    have haT : a ∉ T := fun h => by have := (hTmem a h).1; have := (Finset.mem_Icc.mp ha).2; omega
    exact ⟨haT, Finset.sum_insert haT⟩
  refine ⟨m + s0, T, ?_, by omega, ?_, hTcard, ?_, ?_, ?_⟩
  · omega
  · have : s0 < 2 ^ (16 * L ^ 2 + 1) :=
      lt_of_lt_of_le hs0lt (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
    have h4 : 2 ^ (16 * L ^ 2 + 2) = 2 * 2 ^ (16 * L ^ 2 + 1) := by rw [pow_succ]; ring
    omega
  · intro a ha
    obtain ⟨haT, hs⟩ := hsig a ha
    refine ⟨haT, by rw [Finset.card_insert_of_notMem haT, hTcard]; omega, ?_, ?_⟩
    · apply sum_pow_lt_of_lt
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · have := (Finset.mem_Icc.mp ha).2; omega
      · exact (hTmem i hi).2
    · rw [hs]; have := hpowm a ha; omega
  · intro a ha
    obtain ⟨haT, hs⟩ := hsig a ha
    have hr : m + s0 - ∑ i ∈ insert a T, 2 ^ i = m - 2 ^ a := by rw [hs]; omega
    rw [hr]
    obtain ⟨hpP, hpd, hpnd⟩ := hp_facts a ha
    obtain ⟨hqP, hqd⟩ := hq_facts a ha
    have hrpos : 0 < m - 2 ^ a := by have := hpowm a ha; omega
    refine ⟨lt_of_lt_of_le hqP.one_lt (Nat.le_of_dvd hrpos hqd), ?_, hcopM a ha, ⟨_, hpP, hpd, hpnd⟩⟩
    intro hprime
    have e1 := (Nat.prime_dvd_prime_iff_eq hpP hprime).mp hpd
    have e2 := (Nat.prime_dvd_prime_iff_eq hqP hprime).mp hqd
    exact hpq a ha (e1.trans e2.symm)
  · intro a ha b hb hab
    have hr : ∀ c ∈ Icc 1 L, m + s0 - ∑ i ∈ insert c T, 2 ^ i = m - 2 ^ c := by
      intro c hc; rw [(hsig c hc).2]; omega
    rw [hr a ha, hr b hb]
    -- symmetric argument, assume `a < b`
    have key : ∀ a ∈ Icc 1 L, ∀ b ∈ Icc 1 L, a < b → Nat.Coprime (m - 2 ^ a) (m - 2 ^ b) := by
      intro a ha b hb hab
      set g := Nat.gcd (m - 2 ^ a) (m - 2 ^ b)
      have hga : g ∣ m - 2 ^ a := Nat.gcd_dvd_left _ _
      have hgb : g ∣ m - 2 ^ b := Nat.gcd_dvd_right _ _
      have hdiff : (m - 2 ^ a) - (m - 2 ^ b) = 2 ^ a * (2 ^ (b - a) - 1) := by
        have hpow : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add]; congr 1; omega
        have := hpowm b hb
        have : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab.le
        rw [Nat.mul_sub, mul_one, ← hpow]; omega
      have hg : g ∣ 2 ^ a * (2 ^ (b - a) - 1) := hdiff ▸ Nat.dvd_sub hga hgb
      have hgodd : Nat.Coprime g (2 ^ a) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_two_right]
        exact Nat.odd_iff.mpr (by
          have h := hroddd a ha
          obtain ⟨c, hc⟩ := hga
          rw [hc] at h
          rcases Nat.mod_two_eq_zero_or_one g with h0 | h1
          · rw [Nat.mul_mod, h0] at h; simp at h
          · exact h1)
      have hg2 : g ∣ 2 ^ (b - a) - 1 := hgodd.dvd_of_dvd_mul_left hg
      have hcop := hcopM a ha (b - a) (by
        have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have : g ∣ Nat.gcd (m - 2 ^ a) (2 ^ (b - a) - 1) := Nat.dvd_gcd hga hg2
      rw [hcop] at this
      exact Nat.dvd_one.mp this
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact key a ha b hb h
    · exact (key b hb a ha h).symm

/-- Coprimality to every `2^d − 1`, `d ≤ L`, means: free of the primes of order at most `L`. -/
theorem free_of_small_order (r L ℓ : ℕ) (hℓ : ℓ.Prime)
    (hcop : ∀ d ∈ Icc 1 L, Nat.Coprime r (2 ^ d - 1))
    (hord1 : 1 ≤ orderOf (2 : ZMod ℓ)) (hord2 : orderOf (2 : ZMod ℓ) ≤ L) : ¬ ℓ ∣ r := by
  intro hdvd
  set d := orderOf (2 : ZMod ℓ)
  have hpow : (2 : ZMod ℓ) ^ d = 1 := pow_orderOf_eq_one 2
  have hℓd : ℓ ∣ 2 ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
    push_cast; rw [hpow, sub_self]
  have := Nat.dvd_gcd hdvd hℓd
  rw [hcop d (Finset.mem_Icc.mpr ⟨hord1, hord2⟩)] at this
  exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)

/-- **Proposition 9.15, sizes.** For `L ≥ 1`, `K ≤ L` and `2^{16L²} ≤ n ≤ 2^{16L²+2}`:
`3L ≤ √(log n) ≤ 4L` and `2^{L+K} ≤ exp(√(log n))`. -/
theorem size_bounds (K L n : ℕ) (hL : 1 ≤ L) (hKL : K ≤ L) (hn1 : 2 ^ (16 * L ^ 2) ≤ n)
    (hn2 : n ≤ 2 ^ (16 * L ^ 2 + 2)) :
    3 * (L : ℝ) ≤ Real.sqrt (Real.log n) ∧ Real.sqrt (Real.log n) ≤ 4 * L ∧
      (2 : ℝ) ^ (L + K) ≤ Real.exp (Real.sqrt (Real.log n)) := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hnpos : (0 : ℝ) < n := by
    have : 0 < 2 ^ (16 * L ^ 2) := by positivity
    exact_mod_cast (lt_of_lt_of_le this hn1)
  have hlo : (16 * (L : ℝ) ^ 2) * Real.log 2 ≤ Real.log n := by
    have : ((2 ^ (16 * L ^ 2) : ℕ) : ℝ) ≤ n := by exact_mod_cast hn1
    have h := Real.log_le_log (by positivity) this
    rw [Nat.cast_pow, Real.log_pow] at h
    push_cast at h; linarith
  have hhi : Real.log n ≤ (16 * (L : ℝ) ^ 2 + 2) * Real.log 2 := by
    have : (n : ℝ) ≤ ((2 ^ (16 * L ^ 2 + 2) : ℕ) : ℝ) := by exact_mod_cast hn2
    have h := Real.log_le_log hnpos this
    rw [Nat.cast_pow, Real.log_pow] at h
    push_cast at h; linarith
  have h3 : 3 * (L : ℝ) ≤ Real.sqrt (Real.log n) := by
    rw [show 3 * (L : ℝ) = Real.sqrt ((3 * L) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    nlinarith
  refine ⟨h3, ?_, ?_⟩
  · rw [show 4 * (L : ℝ) = Real.sqrt ((4 * L) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    nlinarith
  · have hKr : ((L + K : ℕ) : ℝ) ≤ 2 * L := by
      push_cast
      have : (K : ℝ) ≤ L := by exact_mod_cast hKL
      linarith
    calc (2 : ℝ) ^ (L + K) = Real.exp (((L + K : ℕ) : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
      _ ≤ Real.exp (3 * L) := by
          apply Real.exp_le_exp.mpr
          have : ((L + K : ℕ) : ℝ) * Real.log 2 ≤ 2 * L * Real.log 2 :=
            mul_le_mul_of_nonneg_right hKr (by linarith)
          nlinarith
      _ ≤ Real.exp (Real.sqrt (Real.log n)) := Real.exp_le_exp.mpr h3

end Erdos10.E2.CRT

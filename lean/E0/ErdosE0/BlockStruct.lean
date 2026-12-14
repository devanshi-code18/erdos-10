import ErdosE0.Blocks

/-!
# Theorem 9.4: the block structure

For a finite set `P` of odd primes put `M = lcm_{p∈P} d(p)`. Block `0` collects the primes `q ≤ Q`
dividing `M`; blocks `1, …, nb` are the primes `q > Q` dividing `M`, in increasing order. Block `j`
has modulus `m_j = ∏_{q ∈ block j} q^{v_q(M)}` and exponent group `I_j = {x ∈ ZMod M : m_j x = 0}`.
-/

namespace Erdos10.E0.Avoid

open Finset

variable (P : Finset ℕ) (Q : ℕ)

/-- `M = lcm_{p ∈ P} d(p)`. -/
noncomputable def bigM : ℕ := P.lcm ordTwo

/-- The primes `q > Q` dividing `M`, increasing. -/
noncomputable def large : List ℕ := (((bigM P).primeFactors).filter (Q < ·)).sort

/-- Number of large blocks. -/
noncomputable def nb : ℕ := (large P Q).length

/-- The prime of block `j ≥ 1`. -/
noncomputable def qOf (j : ℕ) : ℕ := (large P Q).getD (j - 1) 0

/-- The primes of block `j`. -/
noncomputable def blockPrimes (j : ℕ) : Finset ℕ :=
  if j = 0 then (bigM P).primeFactors.filter (· ≤ Q) else if j ≤ nb P Q then {qOf P Q j} else ∅

/-- The block of a prime `q ∣ M`. -/
noncomputable def blockOf (q : ℕ) : ℕ := if q ≤ Q then 0 else (large P Q).idxOf q + 1

/-- Modulus of block `j`. -/
noncomputable def modulus (j : ℕ) : ℕ := ∏ q ∈ blockPrimes P Q j, q ^ (bigM P).factorization q

/-- Exponent group of block `j`: `{x ∈ ZMod M : m_j x = 0}`. -/
noncomputable def Iblk (j : ℕ) : AddSubgroup (ZMod (bigM P)) :=
  (AddMonoidHom.mulLeft ((modulus P Q j : ℕ) : ZMod (bigM P))).ker

variable {P Q}

theorem mem_Iblk {j : ℕ} {x : ZMod (bigM P)} :
    x ∈ Iblk P Q j ↔ ((modulus P Q j : ℕ) : ZMod (bigM P)) * x = 0 := by
  simp [Iblk]

/-- Hypothesis on `P`: odd primes. -/
def OddPrimes (P : Finset ℕ) : Prop := ∀ p ∈ P, p.Prime ∧ p ≠ 2

theorem ordTwo_pos {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 0 < ordTwo p := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [← orderOf_u2 hp2]
  exact orderOf_pos _

theorem bigM_ne_zero (hP : OddPrimes P) : bigM P ≠ 0 := by
  intro h
  rw [bigM, Finset.lcm_eq_zero_iff] at h
  obtain ⟨p, hp, h0⟩ := h
  exact (ordTwo_pos (hP p hp).1 (hP p hp).2).ne' h0

theorem ordTwo_dvd_bigM {p : ℕ} (hp : p ∈ P) : ordTwo p ∣ bigM P := Finset.dvd_lcm hp

theorem large_sorted : (large P Q).SortedLT := Finset.sortedLT_sort _

theorem mem_large {q : ℕ} : q ∈ large P Q ↔ q.Prime ∧ q ∣ bigM P ∧ bigM P ≠ 0 ∧ Q < q := by
  simp [large, Finset.mem_sort, Nat.mem_primeFactors, and_assoc]

theorem qOf_mem {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ nb P Q) : qOf P Q j ∈ large P Q := by
  unfold qOf
  rw [List.getD_eq_getElem _ _ (by unfold nb at h2; omega)]
  exact List.getElem_mem _

theorem qOf_lt_qOf {i j : ℕ} (h1 : 1 ≤ i) (hij : i < j) (h2 : j ≤ nb P Q) : qOf P Q i < qOf P Q j := by
  unfold qOf nb at *
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact large_sorted.getElem_lt_getElem_of_lt (by omega)

theorem blockOf_spec (hP : OddPrimes P) {q : ℕ} (hq : q.Prime) (hqM : q ∣ bigM P) :
    q ∈ blockPrimes P Q (blockOf P Q q) ∧ blockOf P Q q ≤ nb P Q := by
  have hM := bigM_ne_zero hP
  unfold blockOf blockPrimes
  by_cases hQ : q ≤ Q
  · simp only [hQ, if_true]
    refine ⟨?_, Nat.zero_le _⟩
    simp [Nat.mem_primeFactors, hq, hqM, hM, hQ]
  · push_neg at hQ
    have hmem : q ∈ large P Q := mem_large.2 ⟨hq, hqM, hM, hQ⟩
    have hidx : (large P Q).idxOf q < (large P Q).length := List.idxOf_lt_length_iff.2 hmem
    have hle : (large P Q).idxOf q + 1 ≤ nb P Q := by unfold nb; omega
    simp only [not_le.2 hQ, if_false, Nat.add_one_ne_zero, hle, if_true, Finset.mem_singleton]
    refine ⟨?_, trivial⟩
    unfold qOf
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hidx]
    exact (List.getElem_idxOf hidx).symm

theorem mem_blockPrimes_prime (hP : OddPrimes P) {j q : ℕ} (hq : q ∈ blockPrimes P Q j) :
    q.Prime ∧ q ∣ bigM P := by
  unfold blockPrimes at hq
  split_ifs at hq with h1 h2
  · simp only [Finset.mem_filter, Nat.mem_primeFactors] at hq
    exact ⟨hq.1.1, hq.1.2.1⟩
  · rw [Finset.mem_singleton] at hq
    subst hq
    obtain ⟨a, b, -, -⟩ := mem_large.1 (qOf_mem (by omega) h2)
    exact ⟨a, b⟩
  · simp at hq

theorem blockOf_eq (hP : OddPrimes P) {j q : ℕ} (hq : q ∈ blockPrimes P Q j) : blockOf P Q q = j := by
  unfold blockPrimes at hq
  unfold blockOf
  split_ifs at hq with h1 h2
  · subst h1
    simp only [Finset.mem_filter] at hq
    simp [hq.2]
  · rw [Finset.mem_singleton] at hq
    subst hq
    have hmem := qOf_mem (P := P) (Q := Q) (by omega) h2
    have hQ : Q < qOf P Q j := (mem_large.1 hmem).2.2.2
    simp only [not_le.2 hQ, if_false]
    unfold qOf
    rw [List.getD_eq_getElem _ _ (by unfold nb at h2; omega)]
    have hnd : (large P Q).Nodup := Finset.sort_nodup _ _
    rw [List.Nodup.idxOf_getElem hnd]
    omega
  · simp at hq

theorem blockPrimes_le_Q {q : ℕ} (hq : q ∈ blockPrimes P Q 0) : q ≤ Q := by
  simp only [blockPrimes, if_true, Finset.mem_filter] at hq
  exact hq.2

theorem blockPrimes_succ {j q : ℕ} (hq : q ∈ blockPrimes P Q j) (hj : j ≠ 0) :
    q = qOf P Q j ∧ j ≤ nb P Q := by
  unfold blockPrimes at hq
  split_ifs at hq with h1 h2
  · exact absurd h1 hj
  · exact ⟨Finset.mem_singleton.1 hq, h2⟩
  · simp at hq

theorem pow_factorization_dvd_modulus {j q : ℕ} (hq : q ∈ blockPrimes P Q j) :
    q ^ (bigM P).factorization q ∣ modulus P Q j :=
  Finset.dvd_prod_of_mem _ hq

theorem modulus_coprime (hP : OddPrimes P) {j d : ℕ}
    (h : ∀ q ∈ blockPrimes P Q j, ¬ q ∣ d) : Nat.Coprime (modulus P Q j) d := by
  unfold modulus
  apply Nat.Coprime.prod_left
  intro q hq
  apply Nat.Coprime.pow_left
  exact (Nat.Prime.coprime_iff_not_dvd (mem_blockPrimes_prime hP hq).1).2 (h q hq)


section Pow

variable {p : ℕ} [Fact p.Prime]

theorem pow2_val (hp2 : p ≠ 2) {M : ℕ} (a : ZMod M) :
    ((pow2 hp2 a : (ZMod p)ˣ) : ZMod p) = (2 : ZMod p) ^ a.val := by
  simp [pow2, u2, Units.val_pow_eq_pow_val]

theorem pow2_nsmul (hp2 : p ≠ 2) {M : ℕ} [NeZero M] (hM : ordTwo p ∣ M) (n : ℕ) (a : ZMod M) :
    pow2 hp2 (n • a) = pow2 hp2 a ^ n := by
  induction n with
  | zero => simp [pow2_zero]
  | succ n ih => rw [succ_nsmul, pow2_add hp2 hM, ih, pow_succ]

theorem orderOf_pow2_dvd (hp2 : p ≠ 2) {M : ℕ} (a : ZMod M) : orderOf (pow2 hp2 a) ∣ ordTwo p := by
  rw [← orderOf_u2 hp2, pow2]
  exact orderOf_pow_dvd _

/-- (PF1) A block without prime factors of `d(p)` does not move `2^a mod p`. -/
theorem pow2_Iblk_eq_one (hP : OddPrimes P) (hp2 : p ≠ 2) (hpP : p ∈ P) {j : ℕ}
    (hj : ∀ q ∈ blockPrimes P Q j, ¬ q ∣ ordTwo p) {x : ZMod (bigM P)} (hx : x ∈ Iblk P Q j) :
    pow2 hp2 x = 1 := by
  haveI : NeZero (bigM P) := ⟨bigM_ne_zero hP⟩
  have hM := ordTwo_dvd_bigM hpP
  have h1 : pow2 hp2 x ^ modulus P Q j = 1 := by
    rw [← pow2_nsmul hp2 hM, nsmul_eq_mul, mem_Iblk.1 hx, pow2_zero]
  have h2 := orderOf_dvd_of_pow_eq_one h1
  have h3 := orderOf_pow2_dvd hp2 x
  have hcop := modulus_coprime hP hj
  have : orderOf (pow2 hp2 x) ∣ 1 := by
    rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h2 h3
  exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 this)

/-- (PF2) The block of a prime `q ∣ d(p)` contains an exponent whose power of two has order
divisible by `q^{v_q(d(p))}`. -/
theorem exists_pow2_order (hP : OddPrimes P) (hp2 : p ≠ 2) (hpP : p ∈ P) {q : ℕ} (hq : q.Prime)
    (hqd : q ∣ ordTwo p) : ∃ y ∈ Iblk P Q (blockOf P Q q),
      q ^ (ordTwo p).factorization q ∣ orderOf (pow2 hp2 y) := by
  have hM0 := bigM_ne_zero hP
  haveI : NeZero (bigM P) := ⟨hM0⟩
  have hM := ordTwo_dvd_bigM hpP
  have hqM : q ∣ bigM P := hqd.trans hM
  obtain ⟨hqb, -⟩ := blockOf_spec (Q := Q) hP hq hqM
  set v := (bigM P).factorization q
  set y : ZMod (bigM P) := ((bigM P / q ^ v : ℕ) : ZMod (bigM P))
  refine ⟨y, ?_, ?_⟩
  · rw [mem_Iblk]
    obtain ⟨c, hc⟩ := pow_factorization_dvd_modulus hqb
    have e : modulus P Q (blockOf P Q q) * (bigM P / q ^ v) = c * bigM P := by
      rw [hc, mul_comm (q ^ v) c, mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)]
    have : ((modulus P Q (blockOf P Q q) * (bigM P / q ^ v) : ℕ) : ZMod (bigM P)) = 0 := by
      rw [e, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    simpa [y] using this
  · have hd0 := ordTwo_pos (hP p hpP).1 hp2
    rw [show pow2 hp2 y = u2 hp2 ^ (bigM P / q ^ v) from pow2_natCast hp2 hM _]
    have hn0 : bigM P / q ^ v ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) (Nat.ordProj_dvd _ _))
        (pow_pos hq.pos _)).ne'
    rw [orderOf_pow' _ hn0, orderOf_u2]
    set g := Nat.gcd (ordTwo p) (bigM P / q ^ v)
    have hnd : ¬ q ∣ bigM P / q ^ v := Nat.not_dvd_ordCompl hq hM0
    have hcop : Nat.Coprime (q ^ (ordTwo p).factorization q) g := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd hq]
      exact fun h => hnd (h.trans (Nat.gcd_dvd_right _ _))
    have hdvd : q ^ (ordTwo p).factorization q ∣ g * (ordTwo p / g) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      exact Nat.ordProj_dvd _ _
    exact hcop.dvd_of_dvd_mul_left hdvd

/-- (PF3) A subgroup containing `2^{I_j}` for every block meeting `d(p)` has order `≥ d(p)`. -/
theorem le_card_of_contains (hP : OddPrimes P) (hp2 : p ≠ 2) (hpP : p ∈ P) (H : Subgroup (ZMod p)ˣ)
    (hH : ∀ q, q.Prime → q ∣ ordTwo p → ∀ y ∈ Iblk P Q (blockOf P Q q), pow2 hp2 y ∈ H) :
    ordTwo p ≤ Nat.card H := by
  have hd0 := ordTwo_pos (hP p hpP).1 hp2
  have hH0 : Nat.card H ≠ 0 := Nat.card_pos.ne'
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hH0)
  rw [← Nat.factorization_prime_le_iff_dvd hd0.ne' hH0]
  intro q hq
  by_cases hqd : q ∣ ordTwo p
  · obtain ⟨y, hy, hyo⟩ := exists_pow2_order (Q := Q) hP hp2 hpP hq hqd
    have h1 := hyo.trans (Subgroup.orderOf_dvd_natCard H (hH q hq hqd y hy))
    exact (Nat.Prime.pow_dvd_iff_le_factorization hq hH0).1 h1
  · rw [Nat.factorization_eq_zero_of_not_dvd hqd]; exact Nat.zero_le _

theorem card_le_of_le_zpowers (hp2 : p ≠ 2) (H : Subgroup (ZMod p)ˣ)
    (hH : H ≤ Subgroup.zpowers (u2 hp2)) : Nat.card H ≤ ordTwo p := by
  rw [← orderOf_u2 hp2, ← Nat.card_zpowers]
  exact Subgroup.card_le_of_le hH

theorem pow2_mem_zpowers (hp2 : p ≠ 2) {M : ℕ} (a : ZMod M) : pow2 hp2 a ∈ Subgroup.zpowers (u2 hp2) :=
  ⟨(a.val : ℤ), by simp [pow2]⟩

end Pow

end Erdos10.E0.Avoid

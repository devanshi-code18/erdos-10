import ErdosE0.Analytic

/-!
# Theorem 9.4: layers, top blocks, and dependence of the events on blocks
-/

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort

variable {P : Finset ℕ} {Q K : ℕ}

/-- `n` is `Q`-smooth. -/
def Smooth (Q n : ℕ) : Prop := ∀ q, q.Prime → q ∣ n → q ≤ Q

/-- Largest prime factor (`0` if none). -/
def topP (n : ℕ) : ℕ := n.primeFactors.sup id

theorem le_topP {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hqn : q ∣ n) : q ≤ topP n :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hq, hqn, hn⟩)

theorem topP_mem {n : ℕ} (hn : 2 ≤ n) : topP n ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
  obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [topP, hqe]; exact hq

theorem smooth_iff_topP {n : ℕ} (hn : 2 ≤ n) : Smooth Q n ↔ topP n ≤ Q := by
  constructor
  · intro h
    have := topP_mem hn
    exact h _ (Nat.prime_of_mem_primeFactors this) (Nat.dvd_of_mem_primeFactors this)
  · intro h q hq hqn
    exact (le_topP (by omega) hq hqn).trans h

theorem blockOf_mono (hP : OddPrimes P) {q q' : ℕ} (hq : q.Prime) (hq' : q'.Prime) (hqM : q ∣ bigM P)
    (hq'M : q' ∣ bigM P) (hle : q ≤ q') : blockOf P Q q ≤ blockOf P Q q' := by
  unfold blockOf
  by_cases h1 : q ≤ Q
  · simp [h1]
  · have h2 : ¬ q' ≤ Q := fun h => h1 (hle.trans h)
    simp only [h1, h2, if_false]
    have hM := bigM_ne_zero hP
    have hm : q ∈ large P Q := mem_large.2 ⟨hq, hqM, hM, by omega⟩
    have hm' : q' ∈ large P Q := mem_large.2 ⟨hq', hq'M, hM, by omega⟩
    have hi := List.idxOf_lt_length_iff.2 hm
    have hi' := List.idxOf_lt_length_iff.2 hm'
    by_contra hcon
    push_neg at hcon
    have hlt : (large P Q).idxOf q' < (large P Q).idxOf q := by omega
    have := large_sorted.getElem_lt_getElem_of_lt (hi := hi') (hj := hi) hlt
    rw [List.getElem_idxOf hi, List.getElem_idxOf hi'] at this
    omega

/-- The top block of `p`. -/
noncomputable def topBlock (P : Finset ℕ) (Q p : ℕ) : ℕ := blockOf P Q (topP (ordTwo p))

/-- The blocks meeting `d(p)`. -/
noncomputable def meets (P : Finset ℕ) (Q p : ℕ) : Finset ℕ := (ordTwo p).primeFactors.image (blockOf P Q)

section

variable {p : ℕ} (hP : OddPrimes P) (hpP : p ∈ P)
include hP hpP

theorem two_le_ordTwo : 2 ≤ ordTwo p := by
  have hp := (hP p hpP).1
  have hp2 := (hP p hpP).2
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 := ordTwo_pos hp hp2
  by_contra h
  have h1 : ordTwo p = 1 := by omega
  rw [← orderOf_u2 hp2, orderOf_eq_one_iff] at h1
  have : ((u2 hp2 : (ZMod p)ˣ) : ZMod p) = 1 := by rw [h1]; rfl
  have h2 : (2 : ZMod p) = 1 := by simpa [u2] using this
  have h3 : ((2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by exact_mod_cast h2
  rw [ZMod.natCast_eq_natCast_iff'] at h3
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  omega

theorem topP_spec : (topP (ordTwo p)).Prime ∧ topP (ordTwo p) ∣ ordTwo p := by
  have := topP_mem (two_le_ordTwo hP hpP)
  exact ⟨Nat.prime_of_mem_primeFactors this, Nat.dvd_of_mem_primeFactors this⟩

theorem blockOf_le_topBlock {q : ℕ} (hq : q.Prime) (hqd : q ∣ ordTwo p) :
    blockOf P Q q ≤ topBlock P Q p := by
  have hd := two_le_ordTwo hP hpP
  obtain ⟨ht, htd⟩ := topP_spec hP hpP
  have hM := ordTwo_dvd_bigM hpP
  exact blockOf_mono hP hq ht (hqd.trans hM) (htd.trans hM) (le_topP (by omega) hq hqd)

/-- A block not of the form `blockOf q` for a prime `q ∣ d(p)` misses `d(p)`. -/
theorem misses_of_not_mem {j : ℕ} (hj : j ∉ meets P Q p) :
    ∀ q ∈ blockPrimes P Q j, ¬ q ∣ ordTwo p := by
  intro q hq hqd
  apply hj
  have hqp := (mem_blockPrimes_prime hP hq).1
  have hd := two_le_ordTwo hP hpP
  exact Finset.mem_image.2 ⟨q, Nat.mem_primeFactors.2 ⟨hqp, hqd, by omega⟩, blockOf_eq hP hq⟩

theorem meets_le_topBlock {j : ℕ} (hj : j ∈ meets P Q p) : j ≤ topBlock P Q p := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hj
  exact blockOf_le_topBlock hP hpP (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)

theorem topBlock_mem_meets : topBlock P Q p ∈ meets P Q p := by
  have hd := two_le_ordTwo hP hpP
  exact Finset.mem_image.2 ⟨_, topP_mem hd, rfl⟩

theorem topBlock_eq_zero_iff : topBlock P Q p = 0 ↔ Smooth Q (ordTwo p) := by
  have hd := two_le_ordTwo hP hpP
  rw [smooth_iff_topP hd, topBlock, blockOf]
  obtain ⟨ht, htd⟩ := topP_spec hP hpP
  constructor
  · intro h
    by_contra hc
    rw [if_neg hc] at h
    omega
  · intro h; rw [if_pos h]

/-- Blocks above the top block miss `d(p)`. -/
theorem misses_above {j : ℕ} (hj : topBlock P Q p < j) : ∀ q ∈ blockPrimes P Q j, ¬ q ∣ ordTwo p :=
  misses_of_not_mem hP hpP (fun h => absurd (meets_le_topBlock hP hpP h) (by omega))

theorem topBlock_le_nb : topBlock P Q p ≤ nb P Q := by
  obtain ⟨ht, htd⟩ := topP_spec hP hpP
  exact (blockOf_spec hP ht (htd.trans (ordTwo_dvd_bigM hpP))).2

end

section Dep

variable [NeZero (bigM P)] {p : ℕ} [Fact p.Prime] (hP : OddPrimes P) (hp2 : p ≠ 2) (hpP : p ∈ P)
include hP hp2 hpP

theorem two_pow_expo_prod {n : ℕ} (ω : Fin n → Fin K → ZMod (bigM P)) (k : Fin K) :
    (2 : ZMod p) ^ (expo ω k).val = ∏ i : Fin n, (2 : ZMod p) ^ (ω i k).val := by
  have hM := ordTwo_dvd_bigM hpP
  rw [← pow2_val hp2]
  unfold expo
  have : pow2 hp2 (∑ i, ω i k) = ∏ i, pow2 hp2 (ω i k) := by
    have h := map_prod (pow2Hom hp2 hM) (fun i => Multiplicative.ofAdd (ω i k)) Finset.univ
    simp only [pow2Hom_apply] at h
    rw [← h, ← ofAdd_sum, pow2Hom_apply]
  rw [this, Units.coe_prod]
  exact Finset.prod_congr rfl fun i _ => pow2_val hp2 _

/-- `A_p` depends only on the blocks meeting `d(p)`. -/
theorem Ev_depOn (r : ℕ → ℕ) {n : ℕ} {ω ω' : Fin n → Fin K → ZMod (bigM P)}
    (hω : ω ∈ Ω (S P Q K) n) (hω' : ω' ∈ Ω (S P Q K) n)
    (hag : ∀ i : Fin n, (i : ℕ) ∈ meets P Q p → ω i = ω' i) : (Ev r p ω ↔ Ev r p ω') := by
  have key : ∀ (ω : Fin n → Fin K → ZMod (bigM P)), ω ∈ Ω (S P Q K) n → ∀ k,
      (2 : ZMod p) ^ (expo ω k).val =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) ∈ meets P Q p), (2 : ZMod p) ^ (ω i k).val := by
    intro ω hω k
    rw [two_pow_expo_prod hP hp2 hpP, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin n => (i : ℕ) ∈ meets P Q p)]
    rw [Finset.prod_eq_one (s := Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) ∈ meets P Q p)), mul_one]
    intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    have hvk : ω i k ∈ Iblk P Q i := by
      have := Fintype.mem_piFinset.1 ((mem_Ω.1 hω) i) k
      simpa [S, finI] using this
    rw [← pow2_val hp2, pow2_Iblk_eq_one hP hp2 hpP (misses_of_not_mem hP hpP hi') hvk, Units.val_one]
  unfold Ev
  simp only [key ω hω, key ω' hω']
  have : ∀ k, ∏ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) ∈ meets P Q p), (2 : ZMod p) ^ (ω i k).val =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) ∈ meets P Q p), (2 : ZMod p) ^ (ω' i k).val :=
    fun k => Finset.prod_congr rfl fun i hi => by rw [hag i (Finset.mem_filter.1 hi).2]
  simp only [this]

end Dep

end Erdos10.E0.Avoid

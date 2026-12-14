module
public import E1.Arithmetic
@[expose] public section

open Finset Filter Topology
open scoped BigOperators
noncomputable section
namespace Erdos10.E1

/-- Mertens' second theorem, standard bounded-error form for the reciprocal
sum over primes (Mertens, J. Reine Angew. Math. 78 (1874), 46–62). -/
def MertensReciprocal : Prop := ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, 2≤x →
    |(∑ p∈Nat.primesLE ⌊x⌋₊, (1:ℝ)/p)-Real.log (Real.log x)| ≤ C

/-- The classical first Mertens estimate `Σ_{p≤x} log p/p = log x + O(1)`.
It is recorded separately from the reciprocal sum. -/
def MertensLogPrime : Prop := ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, 2≤x →
    |(∑ p∈Nat.primesLE ⌊x⌋₊, Real.log p/(p:ℝ))-Real.log x| ≤ C

/-- G2 input (E2): uniform bound for reciprocal prime factors outside a cutoff. -/
def CumulativePrimeFactors : Prop := ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, 2≤n → ∀ z : ℝ, 2≤z →
  (∑ p∈n.primeFactors.filter (fun p : ℕ => z < (p:ℝ)), (1:ℝ)/p) ≤
    Real.log (Real.log (z+Real.log n)/ Real.log z)+C

/-- G2's cumulative prime-factor bound follows from Mertens; a single split
at `z + log n` avoids needing any bound on the nth prime. -/
theorem cumulative_of_Mertens (hm : MertensReciprocal) : CumulativePrimeFactors := by
  obtain ⟨C,hC,hM⟩ := hm
  refine ⟨2*C+2,by linarith,?_⟩
  intro n hn z hz
  let P := n.primeFactors.filter (fun p : ℕ => z < (p:ℝ))
  let b := z + Real.log n
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  have hnLog : 0≤Real.log n := Real.log_nonneg (by linarith)
  have hb : 2≤b := by dsimp [b]; linarith
  have hbz : z≤b := by dsimp [b]; linarith
  let Q := Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊z⌋₊
  have hQ (p : ℕ) (hP : p∈P) (hpb : (p:ℝ)≤b) : p∈Q := by
    have h := Finset.mem_filter.mp hP
    have hp := Nat.prime_of_mem_primeFactors h.1
    have hnz : 0≤z := by linarith
    have hnb : 0≤b := by linarith
    simp only [Q,Finset.mem_sdiff,Nat.mem_primesLE,hp,and_true]
    rw [Nat.le_floor_iff hnb,Nat.le_floor_iff hnz]
    exact ⟨hpb,not_le_of_gt h.2⟩
  have hSmall : (∑ p∈P.filter (fun p : ℕ => (p:ℝ)≤b), (1:ℝ)/p) ≤ ∑ p∈Q, (1:ℝ)/p :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun p h => let ⟨h₁,h₂⟩ := Finset.mem_filter.mp h; hQ p h₁ h₂)
      (fun _ _ _ => by positivity)
  have hIncl : Nat.primesLE ⌊z⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h₁.trans (Nat.floor_mono hbz),h₂⟩
  have hQeq : (∑ p∈Q, (1:ℝ)/p) = (∑ p∈Nat.primesLE ⌊b⌋₊, (1:ℝ)/p) - ∑ p∈Nat.primesLE ⌊z⌋₊, (1:ℝ)/p := by
    have h := Finset.sum_sdiff hIncl (f := fun p : ℕ => (1:ℝ)/p)
    dsimp [Q]; linarith only [h]
  have hQle : (∑ p∈Q, (1:ℝ)/p) ≤ Real.log (Real.log b/Real.log z)+2*C := by
    rw [hQeq,Real.log_div (Real.log_pos (by linarith)).ne' (Real.log_pos (by linarith)).ne']
    have h₁ := (abs_le.mp (hM b hb)).2
    have h₂ := (abs_le.mp (hM z hz)).1
    linarith only [h₁,h₂]
  let R := P.filter (fun p : ℕ => ¬(p:ℝ)≤b)
  have hRLog : ∑ p∈R, Real.log (p:ℝ) ≤ Real.log n := by
    have hsub : R⊆n.primeFactors := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hd := (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n)
    have hle := Nat.le_of_dvd (by omega) hd
    have hpos : (0:ℝ)<∏ p∈R,(p:ℝ) := by
      apply Finset.prod_pos
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors (hsub hp)).pos
    have hle' : (∏ p∈R,(p:ℝ)) ≤ (n:ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hle
    have hlog := Real.log_le_log hpos hle'
    rw [Real.log_prod (fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (hsub hp)).ne_zero)] at hlog
    exact hlog
  have hb0 : 0<b := by linarith
  have hRle : (∑ p∈R,(1:ℝ)/p) ≤ 2 := by
    have h2log : 1/2≤Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show 0<(1/2:ℝ) by norm_num)
      rw [one_div,Real.log_inv] at h
      linarith
    calc
      _ ≤ ∑ p∈R, (2*Real.log p)/b := by
        apply Finset.sum_le_sum
        intro p hp
        have hpb : b < (p:ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp).2
        have hpp : 0<(p:ℝ) := hb0.trans hpb
        have hg := h2log.trans (Real.log_le_log (by norm_num) (hb.trans hpb.le))
        have hle := mul_le_mul_of_nonneg_right (show 1≤2*Real.log p by linarith) hpp.le
        exact (div_le_div_iff₀ hpp hb0).mpr (by linarith only [hpb,hle])
      _ = 2*(∑ p∈R, Real.log (p:ℝ))/b := by rw [Finset.mul_sum, ← Finset.sum_div]
      _ ≤ _ := (div_le_iff₀ hb0).mpr (by dsimp [b] at *; linarith only [hRLog,hz])
  have hSplit : (∑ p∈P,(1:ℝ)/p) = (∑ p∈P.filter (fun p : ℕ => (p:ℝ)≤b),(1:ℝ)/p) + ∑ p∈R,(1:ℝ)/p := by
    symm
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  change (∑ p∈P,(1:ℝ)/p) ≤ _
  rw [hSplit]
  linarith only [hSmall,hQle,hRle]

end Erdos10.E1

import ErdosE0.SampleSpace

/-!
# Theorem 9.4: uniform probabilities of the events

* `U_Ev`: under the uniform law on `Ω n`, if every prime of `d(p)` lies in a block `< n`, then
  `Pr(A_p) = cnt(H, 1, r_p) / |H|^K` for a subgroup `H` of order `d(p)`.
* `cond_Ev`: given a history `h ∈ Ω j`, the probability over a uniform block `j` is
  `cnt(2^{I_j}, x, r_p) / |2^{I_j}|^K` with `x_k = 2^{a_k(h)}`.
-/

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort

variable {P : Finset ℕ} {Q : ℕ} {K : ℕ} [NeZero (bigM P)]

section

variable {p : ℕ} [Fact p.Prime]

/-- `x ↦ 2^{∑_i x_i}` on `Fin n → ZMod M`. -/
noncomputable def sumPow2 (hp2 : p ≠ 2) {M : ℕ} [NeZero M] (hM : ordTwo p ∣ M) (n : ℕ) :
    Multiplicative (Fin n → ZMod M) →* (ZMod p)ˣ where
  toFun x := pow2 hp2 (∑ i, x.toAdd i)
  map_one' := by simp [pow2_zero]
  map_mul' x y := by
    simp only [toAdd_mul, Pi.add_apply, Finset.sum_add_distrib]
    exact pow2_add hp2 hM _ _

theorem sumPow2_apply (hp2 : p ≠ 2) {M : ℕ} [NeZero M] (hM : ordTwo p ∣ M) (n : ℕ)
    (x : Fin n → ZMod M) : sumPow2 hp2 hM n (Multiplicative.ofAdd x) = pow2 hp2 (∑ i, x i) := rfl

open Classical in
/-- **Uniform probability of `A_p`.** -/
theorem U_Ev (hP : OddPrimes P) (hp2 : p ≠ 2) (hpP : p ∈ P) (r : ℕ → ℕ) (n : ℕ)
    (hcover : ∀ q, q.Prime → q ∣ ordTwo p → blockOf P Q q < n) :
    ∃ H : Subgroup (ZMod p)ˣ, Nat.card H = ordTwo p ∧
      EU (S P Q K) n (fun ω => if Ev r p ω then 1 else 0) =
        (cnt H (fun _ : Fin K => (1 : ZMod p)) (r p) : ℝ) / (Nat.card H : ℝ) ^ K := by
  have hM := ordTwo_dvd_bigM hpP
  set J : AddSubgroup (Fin n → ZMod (bigM P)) := AddSubgroup.pi Set.univ (fun i : Fin n => Iblk P Q i)
  set φ := sumPow2 hp2 hM n
  set H := (AddSubgroup.toSubgroup J).map φ
  refine ⟨H, le_antisymm ?_ ?_, ?_⟩
  · apply card_le_of_le_zpowers hp2
    rintro _ ⟨x, -, rfl⟩
    exact pow2_mem_zpowers hp2 _
  · apply le_card_of_contains (Q := Q) hP hp2 hpP H
    intro q hq hqd y hy
    refine ⟨Multiplicative.ofAdd ((Pi.single (⟨blockOf P Q q, hcover q hq hqd⟩ : Fin n) y : Fin n → ZMod (bigM P))), ?_, ?_⟩
    · show (Pi.single (⟨blockOf P Q q, hcover q hq hqd⟩ : Fin n) y : Fin n → ZMod (bigM P)) ∈ J
      simp only [J, AddSubgroup.mem_pi, Set.mem_univ, forall_const]
      intro i
      by_cases hi : i = ⟨blockOf P Q q, hcover q hq hqd⟩
      · subst hi; simpa using hy
      · rw [Pi.single_eq_of_ne hi]; exact AddSubgroup.zero_mem _
    · show pow2 hp2 (∑ i, (Pi.single (⟨blockOf P Q q, hcover q hq hqd⟩ : Fin n) y : Fin n → ZMod (bigM P)) i) = pow2 hp2 y
      rw [Finset.sum_pi_single']; simp
  · unfold EU
    have hnum := sum_Ω_transpose (K := K) (Iblk P Q) n (fun ω => if Ev r p ω then (1 : ℝ) else 0)
    have hden := sum_Ω_transpose (K := K) (Iblk P Q) n (fun _ => (1 : ℝ))
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one] at hden ⊢
    change (∑ ω ∈ Ω (fun j => Fintype.piFinset fun _ : Fin K => finI (Iblk P Q j)) n, _) /
      (∑ ω ∈ Ω (fun j => Fintype.piFinset fun _ : Fin K => finI (Iblk P Q j)) n, (1 : ℝ)) = _
    rw [hnum, hden, Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hF : ∀ a : Fin K → Fin n → ZMod (bigM P),
        (if Ev r p (fun i k => a k i) then (1 : ℝ) else 0) =
          (fun b : Fin K → (ZMod p)ˣ => if ∑ k, (b k : ZMod p) = (r p : ZMod p) then (1 : ℝ) else 0)
            (fun k => φ (Multiplicative.ofAdd (a k))) := by
      intro a
      simp only [Ev, expo, φ, sumPow2_apply, pow2_val]
    simp only [hF]
    have h := avg_hom_pi φ J K
      (fun b : Fin K → (ZMod p)ˣ => if ∑ k, (b k : ZMod p) = (r p : ZMod p) then (1 : ℝ) else 0)
    push_cast at h ⊢
    rw [h, ← card_subFinset]
    unfold subFinset
    congr 1
    rw [cnt, Finset.card_filter, Nat.cast_sum]
    unfold subFinset
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [one_mul]
    split_ifs <;> simp

/-- **Conditional probability of `A_p` given a history** (one uniform block). -/
theorem cond_Ev (hP : OddPrimes P) (hp2 : p ≠ 2) (hpP : p ∈ P) (r : ℕ → ℕ) (j : ℕ)
    (h : Fin j → Fin K → ZMod (bigM P)) :
    (∑ v ∈ S P Q K j, (if Ev r p (Fin.snoc h v : Fin (j + 1) → Fin K → ZMod (bigM P)) then (1 : ℝ) else 0))
        / (S P Q K j).card =
      (cnt (imgSub hp2 (ordTwo_dvd_bigM hpP) (Iblk P Q j))
          (fun k => ((pow2 hp2 (expo h k) : (ZMod p)ˣ) : ZMod p)) (r p) : ℝ) /
        (Nat.card (imgSub hp2 (ordTwo_dvd_bigM hpP) (Iblk P Q j)) : ℝ) ^ K := by
  have hM := ordTwo_dvd_bigM hpP
  rw [← count_block hp2 hM (Iblk P Q j)]
  have hS : (S P Q K j).card = (finI (Iblk P Q j)).card ^ K := by
    rw [S, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hS, Finset.sum_boole]
  push_cast
  congr 2
  unfold S
  congr 1
  ext v
  simp only [Ev, expo_snoc, two_pow_val_add hP hp2 hpP, pow2_val]

/-- The block subgroup of the top prime `q` of `d(p)` has order `≥ q`. -/
theorem le_card_imgSub (hP : OddPrimes P) (hp2 : p ≠ 2) (hpP : p ∈ P) {q : ℕ} (hq : q.Prime)
    (hqd : q ∣ ordTwo p) :
    q ≤ Nat.card (imgSub hp2 (ordTwo_dvd_bigM hpP) (Iblk P Q (blockOf P Q q))) := by
  obtain ⟨y, hy, hyo⟩ := exists_pow2_order (Q := Q) hP hp2 hpP hq hqd
  have hmem : pow2 hp2 y ∈ imgSub hp2 (ordTwo_dvd_bigM hpP) (Iblk P Q (blockOf P Q q)) :=
    (mem_imgSub hp2 _ _ _).2 ⟨y, hy, rfl⟩
  have h1 := hyo.trans (Subgroup.orderOf_dvd_natCard _ hmem)
  have he : 1 ≤ (ordTwo p).factorization q :=
    (hq.dvd_iff_one_le_factorization (ordTwo_pos (hP p hpP).1 hp2).ne').1 hqd
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ (ordTwo p).factorization q := Nat.pow_le_pow_right hq.pos he
    _ ≤ _ := Nat.le_of_dvd Nat.card_pos h1

end

end Erdos10.E0.Avoid

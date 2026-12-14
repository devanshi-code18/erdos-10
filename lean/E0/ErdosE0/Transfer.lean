import ErdosE0.Survival

/-!
# Survival bound (5): the block sample space is the uniform law on exponent residues

`sum_map_eq_top`: the sum map `∏_j I_j → ZMod M` is onto (CRT for the block decomposition).
`EU_transfer`: the uniform law on blocks pushes forward to the uniform law on `(ZMod L)^K` for every
`L ∣ M`.
-/

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort
open Classical

variable {P : Finset ℕ} {Q K : ℕ}

theorem cofactor_mem (hP : OddPrimes P) [NeZero (bigM P)] {q : ℕ} (hq : q.Prime) (hqM : q ∣ bigM P) :
    (((bigM P / q ^ (bigM P).factorization q : ℕ) : ZMod (bigM P))) ∈ Iblk P Q (blockOf P Q q) := by
  rw [mem_Iblk, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  obtain ⟨hmem, -⟩ := blockOf_spec (Q := Q) hP hq hqM
  obtain ⟨m', hm'⟩ := pow_factorization_dvd_modulus hmem
  have hdvd : q ^ (bigM P).factorization q ∣ bigM P := Nat.ordProj_dvd _ _
  rw [hm']
  refine ⟨m', ?_⟩
  rw [mul_comm (q ^ _) m', mul_assoc, Nat.mul_div_cancel' hdvd, mul_comm]

theorem addOrderOf_cofactor (hP : OddPrimes P) {q : ℕ} :
    addOrderOf (((bigM P / q ^ (bigM P).factorization q : ℕ) : ZMod (bigM P))) =
      q ^ (bigM P).factorization q := by
  have hM := bigM_ne_zero hP
  have hdvd : q ^ (bigM P).factorization q ∣ bigM P := Nat.ordProj_dvd _ _
  rw [ZMod.addOrderOf_coe _ hM, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd), Nat.div_div_self hdvd hM]

/-- The sum of the block coordinates. -/
noncomputable def sumHom (M n : ℕ) : (Fin n → ZMod M) →+ ZMod M where
  toFun x := ∑ i, x i
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

theorem sumHom_apply (M n : ℕ) (x : Fin n → ZMod M) : sumHom M n x = ∑ i, x i := rfl

/-- **CRT for the blocks**: `∑_j I_j = ZMod M`. -/
theorem sum_map_eq_top (hP : OddPrimes P) [NeZero (bigM P)] :
    (AddSubgroup.pi Set.univ (fun i : Fin (nb P Q + 1) => Iblk P Q i)).map (sumHom (bigM P) (nb P Q + 1)) = ⊤ := by
  set J := AddSubgroup.pi Set.univ (fun i : Fin (nb P Q + 1) => Iblk P Q i)
  set H := J.map (sumHom (bigM P) (nb P Q + 1))
  have hM := bigM_ne_zero hP
  have hmem : ∀ q, q.Prime → q ∣ bigM P →
      (((bigM P / q ^ (bigM P).factorization q : ℕ) : ZMod (bigM P))) ∈ H := by
    intro q hq hqM
    obtain ⟨-, hle⟩ := blockOf_spec (Q := Q) hP hq hqM
    set i0 : Fin (nb P Q + 1) := ⟨blockOf P Q q, by omega⟩
    refine ⟨Pi.single i0 (((bigM P / q ^ (bigM P).factorization q : ℕ) : ZMod (bigM P))), ?_, ?_⟩
    · simp only [J, AddSubgroup.mem_pi, Set.mem_univ, forall_const]
      intro i
      by_cases hi : i = i0
      · intro _; rw [hi, Pi.single_eq_same]; exact cofactor_mem (Q := Q) hP hq hqM
      · intro _; rw [Pi.single_eq_of_ne hi]; exact AddSubgroup.zero_mem _
    · rw [sumHom_apply, Finset.sum_pi_single']; simp
  have hcardH : bigM P ∣ Nat.card H := by
    have hH0 : Nat.card H ≠ 0 := Nat.card_pos.ne'
    rw [← Nat.factorization_le_iff_dvd hM hH0]
    intro q
    by_cases hq : q.Prime
    · by_cases hqM : q ∣ bigM P
      · have h1 : q ^ (bigM P).factorization q ∣ Nat.card H := by
          rw [← addOrderOf_cofactor hP]
          exact AddSubgroup.addOrderOf_dvd_natCard H (hmem q hq hqM)
        exact (hq.pow_dvd_iff_le_factorization hH0).1 h1
      · rw [Nat.factorization_eq_zero_of_not_dvd hqM]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq]; exact Nat.zero_le _
  have hle : Nat.card H ≤ bigM P := by
    calc Nat.card H ≤ Nat.card (ZMod (bigM P)) := Nat.card_le_card_of_injective _ Subtype.coe_injective
      _ = bigM P := Nat.card_zmod _
  apply AddSubgroup.eq_top_of_card_eq
  rw [Nat.card_zmod]
  exact le_antisymm hle (Nat.le_of_dvd (Nat.card_pos) hcardH)

/-- **Transfer**: the uniform law on the blocks pushes forward to the uniform law on `(ZMod L)^K`. -/
theorem EU_transfer (hP : OddPrimes P) [NeZero (bigM P)] {L : ℕ} [NeZero L] (hL : L ∣ bigM P)
    (F : (Fin K → ZMod L) → ℝ) :
    EU (S P Q K) (nb P Q + 1) (fun ω => F (fun k => ZMod.castHom hL (ZMod L) (expo ω k))) =
      (∑ b : Fin K → ZMod L, F b) / (L : ℝ) ^ K := by
  set n := nb P Q + 1
  set J := AddSubgroup.pi Set.univ (fun i : Fin n => Iblk P Q i)
  set φ : Multiplicative (Fin n → ZMod (bigM P)) →* Multiplicative (ZMod L) :=
    AddMonoidHom.toMultiplicative ((ZMod.castHom hL (ZMod L)).toAddMonoidHom.comp (sumHom (bigM P) n))
  have hφ : ∀ x : Fin n → ZMod (bigM P), φ (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd (ZMod.castHom hL (ZMod L) (∑ i, x i)) := by
    intro x; simp [φ, sumHom_apply]
  have htop : (AddSubgroup.toSubgroup J).map φ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (ZMod.castHom hL (ZMod L)) y.toAdd
    have hxH : x ∈ J.map (sumHom (bigM P) n) := by rw [sum_map_eq_top hP]; trivial
    obtain ⟨v, hvJ, hv⟩ := hxH
    refine ⟨Multiplicative.ofAdd v, hvJ, ?_⟩
    rw [hφ, ← sumHom_apply, hv, hx]; rfl
  unfold EU
  have hnum := sum_Ω_transpose (K := K) (Iblk P Q) n
    (fun ω => F (fun k => ZMod.castHom hL (ZMod L) (expo ω k)))
  have hden := sum_Ω_transpose (K := K) (Iblk P Q) n (fun _ => (1 : ℝ))
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one] at hden ⊢
  change (∑ ω ∈ Ω (fun j => Fintype.piFinset fun _ : Fin K => finI (Iblk P Q j)) n, _) /
    (∑ ω ∈ Ω (fun j => Fintype.piFinset fun _ : Fin K => finI (Iblk P Q j)) n, (1 : ℝ)) = _
  rw [hnum, hden, Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hF : ∀ a : Fin K → Fin n → ZMod (bigM P),
      F (fun k => ZMod.castHom hL (ZMod L) (expo (fun i k => a k i) k)) =
        (fun b : Fin K → Multiplicative (ZMod L) => F (fun k => (b k).toAdd))
          (fun k => φ (Multiplicative.ofAdd (a k))) := by
    intro a
    simp only [hφ, toAdd_ofAdd, expo]
  simp only [hF]
  have h := avg_hom_pi φ J K (fun b : Fin K → Multiplicative (ZMod L) => F (fun k => (b k).toAdd))
  push_cast at h ⊢
  rw [h, htop]
  have hfu : (Finset.univ.filter (· ∈ (⊤ : Subgroup (Multiplicative (ZMod L))))) = Finset.univ := by
    ext; simp
  rw [hfu, Finset.card_univ]
  have hcard : Fintype.card (Multiplicative (ZMod L)) = L := by
    rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative (ZMod L) ≃ ZMod L), ZMod.card]
  rw [hcard]
  congr 1
  rw [Fintype.piFinset_univ]
  exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => Multiplicative.toAdd) _ _ (fun h => rfl)

end Erdos10.E0.Avoid

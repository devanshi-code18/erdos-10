import ErdosE0.Pairs

/-!
# Theorem 9.4, Step 4: two dense primes of one layer under uniform history

Sampling the history once and two independent copies of block `j`, each position gives a uniform
point of a subgroup `H ≤ (ZMod p × ZMod p')ˣ` whose projections contain `⟨2⟩` modulo `p` and
modulo `p'` (`U_pair`).
-/

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort

variable {P : Finset ℕ} {Q : ℕ} {K : ℕ} [NeZero (bigM P)]

/-- The exponent group of a pair draw. -/
noncomputable def Jpair (P : Finset ℕ) (Q : ℕ) [NeZero (bigM P)] (j : ℕ) :
    AddSubgroup ((Fin j → ZMod (bigM P)) × (ZMod (bigM P) × ZMod (bigM P))) :=
  (AddSubgroup.pi Set.univ (fun i : Fin j => Iblk P Q i)).prod ((Iblk P Q j).prod (Iblk P Q j))

open Classical in
theorem sum_pair_transpose (j : ℕ)
    (F : (Fin j → Fin K → ZMod (bigM P)) → (Fin K → ZMod (bigM P)) → (Fin K → ZMod (bigM P)) → ℝ) :
    ∑ h ∈ Ω (S P Q K) j, ∑ v ∈ S P Q K j, ∑ v' ∈ S P Q K j, F h v v' =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin K => Finset.univ.filter (· ∈ Jpair P Q j)),
        F (fun i k => (a k).1 i) (fun k => (a k).2.1) (fun k => (a k).2.2) := by
  have e1 : ∑ h ∈ Ω (S P Q K) j, ∑ v ∈ S P Q K j, ∑ v' ∈ S P Q K j, F h v v' =
      ∑ x ∈ Ω (S P Q K) j ×ˢ (S P Q K j ×ˢ S P Q K j), F x.1 x.2.1 x.2.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_product]
  rw [e1]
  · refine Finset.sum_nbij' (fun x k => ((fun i => x.1 i k), (x.2.1 k, x.2.2 k)))
      (fun a => ((fun i k => (a k).1 i), ((fun k => (a k).2.1), (fun k => (a k).2.2)))) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_product, Finset.mem_product] at hx
      rw [Fintype.mem_piFinset]
      intro k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Jpair, AddSubgroup.mem_prod,
        AddSubgroup.mem_pi, Set.mem_univ, forall_const]
      refine ⟨fun i => ?_, ?_, ?_⟩
      · have := Fintype.mem_piFinset.1 ((mem_Ω.1 hx.1) i) k
        simpa [S, finI] using this
      · have := Fintype.mem_piFinset.1 hx.2.1 k
        simpa [S, finI] using this
      · have := Fintype.mem_piFinset.1 hx.2.2 k
        simpa [S, finI] using this
    · intro a ha
      rw [Fintype.mem_piFinset] at ha
      have ha' : ∀ k, (∀ i : Fin j, (a k).1 i ∈ Iblk P Q i) ∧ (a k).2.1 ∈ Iblk P Q j ∧
          (a k).2.2 ∈ Iblk P Q j := by
        intro k
        have := ha k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Jpair, AddSubgroup.mem_prod,
          AddSubgroup.mem_pi, Set.mem_univ, forall_const] at this
        exact this
      rw [Finset.mem_product, Finset.mem_product]
      refine ⟨mem_Ω.2 fun i => Fintype.mem_piFinset.2 fun k => ?_, Fintype.mem_piFinset.2 fun k => ?_,
        Fintype.mem_piFinset.2 fun k => ?_⟩
      · simpa [finI] using (ha' k).1 i
      · simpa [finI] using (ha' k).2.1
      · simpa [finI] using (ha' k).2.2
    · intro x _; rfl
    · intro a _; rfl
    · intro x _; rfl

section

variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]

/-- First component of a pair draw. -/
noncomputable def pairHom₁ (hp2 : p ≠ 2) (hM : ordTwo p ∣ bigM P) (j : ℕ) (second : Bool) :
    Multiplicative ((Fin j → ZMod (bigM P)) × (ZMod (bigM P) × ZMod (bigM P))) →* (ZMod p)ˣ where
  toFun a := pow2 hp2 (∑ i, a.toAdd.1 i + if second then a.toAdd.2.2 else a.toAdd.2.1)
  map_one' := by simp [pow2_zero]
  map_mul' a b := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
    rw [← pow2_add hp2 hM]
    congr 1
    split_ifs <;> ring

theorem pairHom₁_apply (hp2 : p ≠ 2) (hM : ordTwo p ∣ bigM P) (j : ℕ) (second : Bool)
    (a : (Fin j → ZMod (bigM P)) × (ZMod (bigM P) × ZMod (bigM P))) :
    pairHom₁ hp2 hM j second (Multiplicative.ofAdd a) =
      pow2 hp2 (∑ i, a.1 i + if second then a.2.2 else a.2.1) := rfl

/-- The pair homomorphism into `(ZMod p × ZMod p')ˣ`. -/
noncomputable def pairHom (hp2 : p ≠ 2) (hp'2 : p' ≠ 2) (hM : ordTwo p ∣ bigM P)
    (hM' : ordTwo p' ∣ bigM P) (j : ℕ) :
    Multiplicative ((Fin j → ZMod (bigM P)) × (ZMod (bigM P) × ZMod (bigM P))) →* (ZMod p × ZMod p')ˣ :=
  (MulEquiv.prodUnits.symm : (ZMod p)ˣ × (ZMod p')ˣ ≃* (ZMod p × ZMod p')ˣ).toMonoidHom.comp
    ((pairHom₁ hp2 hM j false).prod (pairHom₁ hp'2 hM' j true))

theorem pairHom_val (hp2 : p ≠ 2) (hp'2 : p' ≠ 2) (hM : ordTwo p ∣ bigM P)
    (hM' : ordTwo p' ∣ bigM P) (j : ℕ) (a) :
    ((pairHom hp2 hp'2 hM hM' j a : (ZMod p × ZMod p')ˣ) : ZMod p × ZMod p') =
      (((pairHom₁ hp2 hM j false a : (ZMod p)ˣ) : ZMod p),
        ((pairHom₁ hp'2 hM' j true a : (ZMod p')ˣ) : ZMod p')) := rfl

theorem fst_pairHom (hp2 : p ≠ 2) (hp'2 : p' ≠ 2) (hM : ordTwo p ∣ bigM P)
    (hM' : ordTwo p' ∣ bigM P) (j : ℕ) (a) :
    Units.map (RingHom.fst (ZMod p) (ZMod p')).toMonoidHom (pairHom hp2 hp'2 hM hM' j a) =
      pairHom₁ hp2 hM j false a := by
  ext; rfl

theorem snd_pairHom (hp2 : p ≠ 2) (hp'2 : p' ≠ 2) (hM : ordTwo p ∣ bigM P)
    (hM' : ordTwo p' ∣ bigM P) (j : ℕ) (a) :
    Units.map (RingHom.snd (ZMod p) (ZMod p')).toMonoidHom (pairHom hp2 hp'2 hM hM' j a) =
      pairHom₁ hp'2 hM' j true a := by
  ext; rfl

open Classical in
/-- **Pair probability under uniform history** (Step 4). -/
theorem U_pair (hP : OddPrimes P) (hp2 : p ≠ 2) (hp'2 : p' ≠ 2) (hpP : p ∈ P) (hp'P : p' ∈ P)
    (r : ℕ → ℕ) (j : ℕ)
    (hcov : ∀ q, q.Prime → q ∣ ordTwo p → blockOf P Q q ≤ j)
    (hcov' : ∀ q, q.Prime → q ∣ ordTwo p' → blockOf P Q q ≤ j) :
    ∃ H : Subgroup (ZMod p × ZMod p')ˣ, ordTwo p ≤ Nat.card (proj₁ H) ∧
      ordTwo p' ≤ Nat.card (proj₂ H) ∧
      (∑ h ∈ Ω (S P Q K) j, ∑ v ∈ S P Q K j, ∑ v' ∈ S P Q K j,
          (if Ev r p (Fin.snoc h v : Fin (j + 1) → Fin K → ZMod (bigM P)) then (1 : ℝ) else 0) *
          (if Ev r p' (Fin.snoc h v' : Fin (j + 1) → Fin K → ZMod (bigM P)) then (1 : ℝ) else 0)) /
        ((Ω (S P Q K) j).card * (S P Q K j).card * (S P Q K j).card) =
      (cnt2 H K (r p) (r p') : ℝ) / (Nat.card H : ℝ) ^ K := by
  have hM := ordTwo_dvd_bigM hpP
  have hM' := ordTwo_dvd_bigM hp'P
  set ψ := pairHom hp2 hp'2 hM hM' j
  set H := (AddSubgroup.toSubgroup (Jpair P Q j)).map ψ
  have hmemH : ∀ a ∈ Jpair P Q j, ψ (Multiplicative.ofAdd a) ∈ H := fun a ha =>
    ⟨Multiplicative.ofAdd a, ha, rfl⟩
  -- elements of J realising a block value
  have hJ : ∀ q, q.Prime → (q ∣ ordTwo p ∨ q ∣ ordTwo p') → blockOf P Q q ≤ j →
      ∀ y ∈ Iblk P Q (blockOf P Q q), ∃ a ∈ Jpair P Q j,
        (∑ i, a.1 i + a.2.1 = y) ∧ (∑ i, a.1 i + a.2.2 = y) := by
    intro q hq _ hb y hy
    rcases Nat.lt_or_ge (blockOf P Q q) j with hlt | hge
    · refine ⟨((Pi.single (⟨blockOf P Q q, hlt⟩ : Fin j) y : Fin j → ZMod (bigM P)), (0, 0)), ?_, ?_, ?_⟩
      · simp only [Jpair, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]
        refine ⟨fun i => ?_, AddSubgroup.zero_mem _, AddSubgroup.zero_mem _⟩
        by_cases hi : i = ⟨blockOf P Q q, hlt⟩
        · subst hi; simpa using hy
        · rw [Pi.single_eq_of_ne hi]; exact AddSubgroup.zero_mem _
      · simp [Finset.sum_pi_single']
      · simp [Finset.sum_pi_single']
    · have heq : blockOf P Q q = j := le_antisymm hb hge
      rw [heq] at hy
      refine ⟨(0, (y, y)), ?_, by simp, by simp⟩
      simp only [Jpair, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]
      exact ⟨fun i => AddSubgroup.zero_mem _, hy, hy⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · apply le_card_of_contains (Q := Q) hP hp2 hpP
    intro q hq hqd y hy
    obtain ⟨a, ha, h1, -⟩ := hJ q hq (Or.inl hqd) (hcov q hq hqd) y hy
    refine ⟨ψ (Multiplicative.ofAdd a), hmemH a ha, ?_⟩
    rw [fst_pairHom, pairHom₁_apply]
    simp only [Bool.false_eq_true, if_false]
    rw [h1]
  · apply le_card_of_contains (Q := Q) hP hp'2 hp'P
    intro q hq hqd y hy
    obtain ⟨a, ha, -, h2⟩ := hJ q hq (Or.inr hqd) (hcov' q hq hqd) y hy
    refine ⟨ψ (Multiplicative.ofAdd a), hmemH a ha, ?_⟩
    rw [snd_pairHom, pairHom₁_apply]
    simp only [if_true]
    rw [h2]
  · have hnum := sum_pair_transpose (P := P) (Q := Q) (K := K) j (fun h v v' =>
      (if Ev r p (Fin.snoc h v : Fin (j + 1) → Fin K → ZMod (bigM P)) then (1 : ℝ) else 0) *
      (if Ev r p' (Fin.snoc h v' : Fin (j + 1) → Fin K → ZMod (bigM P)) then (1 : ℝ) else 0))
    have hden := sum_pair_transpose (P := P) (Q := Q) (K := K) j (fun _ _ _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hden
    have hden' : ((Ω (S P Q K) j).card * (S P Q K j).card * (S P Q K j).card : ℝ) =
        ((Finset.univ.filter (· ∈ Jpair P Q j)).card : ℝ) ^ K := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hden
      push_cast at hden
      rw [← hden]; ring
    rw [hnum, hden']
    have hF : ∀ a : Fin K → (Fin j → ZMod (bigM P)) × (ZMod (bigM P) × ZMod (bigM P)),
        (if Ev r p (Fin.snoc (fun i k => (a k).1 i) (fun k => (a k).2.1) :
            Fin (j + 1) → Fin K → ZMod (bigM P)) then (1 : ℝ) else 0) *
        (if Ev r p' (Fin.snoc (fun i k => (a k).1 i) (fun k => (a k).2.2) :
            Fin (j + 1) → Fin K → ZMod (bigM P)) then (1 : ℝ) else 0) =
          (fun b : Fin K → (ZMod p × ZMod p')ˣ =>
            if ∑ k, ((b k : (ZMod p × ZMod p')ˣ) : ZMod p × ZMod p').1 = (r p : ZMod p) ∧
              ∑ k, ((b k : (ZMod p × ZMod p')ˣ) : ZMod p × ZMod p').2 = (r p' : ZMod p')
            then (1 : ℝ) else 0) (fun k => ψ (Multiplicative.ofAdd (a k))) := by
      intro a
      simp only [Ev, expo_snoc]
      simp only [ψ, pairHom_val, pairHom₁_apply, Bool.false_eq_true, if_false, if_true, pow2_val, expo]
      split_ifs <;> simp_all
    simp only [hF]
    have havg := avg_hom_pi ψ (Jpair P Q j) K (fun b : Fin K → (ZMod p × ZMod p')ˣ =>
            if ∑ k, ((b k : (ZMod p × ZMod p')ˣ) : ZMod p × ZMod p').1 = (r p : ZMod p) ∧
              ∑ k, ((b k : (ZMod p × ZMod p')ˣ) : ZMod p × ZMod p').2 = (r p' : ZMod p')
            then (1 : ℝ) else 0)
    rw [havg]
    have hnum2 : (∑ b ∈ Fintype.piFinset (fun _ : Fin K => Finset.univ.filter (· ∈ H)),
        (if ∑ k, ((b k : (ZMod p × ZMod p')ˣ) : ZMod p × ZMod p').1 = (r p : ZMod p) ∧
              ∑ k, ((b k : (ZMod p × ZMod p')ˣ) : ZMod p × ZMod p').2 = (r p' : ZMod p')
            then (1 : ℝ) else 0)) = (cnt2 H K (r p) (r p') : ℝ) := by
      rw [cnt2, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl (fun b _ => by split_ifs <;> simp)
    rw [hnum2, card_filter_mem]

end

end Erdos10.E0.Avoid

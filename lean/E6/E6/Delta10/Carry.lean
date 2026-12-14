import E6.Delta10.BinBound
import D10Core

/-!
# The equal-sum count `D_K(b)` by the carry recursion

`G b A A' c = #{(x, y) ∈ [0,b)^A × [0,b)^{A'} : ∑ 2^{x_i} + c = ∑ 2^{y_j}}` satisfies
`G 0 A A' c = [A = 0 ∧ A' = 0 ∧ c = 0]` and, splitting off the coordinates equal to `0`,
`G (b+1) A A' c = ∑_{s ≤ A, s' ≤ A'} C(A,s) C(A',s') [2 ∣ s - s' + c] G b (A-s) (A'-s') ((s - s' + c)/2)`.
`D_K(b) = G b K K 0`.
-/

open Finset

namespace Erdos10.Delta10

/-- The count for arbitrary finite index types. -/
def Fc (b : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (c : ℤ) : ℕ :=
  (univ.filter (fun p : (ι → Fin b) × (ι' → Fin b) =>
    (∑ i, (2 : ℤ) ^ (p.1 i : ℕ)) + c = ∑ j, (2 : ℤ) ^ (p.2 j : ℕ))).card

/-- Invariance under reindexing. -/
lemma Fc_congr (b : ℕ) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ] [DecidableEq κ']
    (e : ι ≃ κ) (e' : ι' ≃ κ') (c : ℤ) : Fc b ι ι' c = Fc b κ κ' c := by
  unfold Fc
  refine Finset.card_nbij' (fun p => (p.1 ∘ e.symm, p.2 ∘ e'.symm)) (fun p => (p.1 ∘ e, p.2 ∘ e'))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Function.comp_apply] at hp ⊢
    rw [Equiv.sum_comp e.symm (fun i => (2 : ℤ) ^ (p.1 i : ℕ)),
      Equiv.sum_comp e'.symm (fun i => (2 : ℤ) ^ (p.2 i : ℕ))]
    exact hp
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Function.comp_apply] at hp ⊢
    rw [Equiv.sum_comp e (fun i => (2 : ℤ) ^ (p.1 i : ℕ)),
      Equiv.sum_comp e' (fun i => (2 : ℤ) ^ (p.2 i : ℕ))]
    exact hp
  · intro p _; ext <;> simp
  · intro p _; ext <;> simp

/-- `G b A A' c` on `Fin A`, `Fin A'`. -/
def G (b A A' : ℕ) (c : ℤ) : ℕ := Fc b (Fin A) (Fin A') c

lemma Fc_eq_G (b : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (c : ℤ) :
    Fc b ι ι' c = G b (Fintype.card ι) (Fintype.card ι') c :=
  Fc_congr b (Fintype.equivFin ι) (Fintype.equivFin ι') c

lemma G_zero (A A' : ℕ) (c : ℤ) : G 0 A A' c = if A = 0 ∧ A' = 0 ∧ c = 0 then 1 else 0 := by
  unfold G Fc
  rcases Nat.eq_zero_or_pos A with hA | hA
  · rcases Nat.eq_zero_or_pos A' with hA' | hA'
    · subst hA hA'
      by_cases hc : c = 0
      · subst hc; simp
      · simp [hc]
    · have : IsEmpty (Fin A' → Fin 0) := by
        refine ⟨fun f => ?_⟩; exact (f ⟨0, hA'⟩).elim0
      simp [hA'.ne']
  · have : IsEmpty (Fin A → Fin 0) := by
      refine ⟨fun f => ?_⟩; exact (f ⟨0, hA⟩).elim0
    simp [hA.ne']


/-! ## Splitting off the zero coordinates -/

section Split

variable {b : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coordinates where `x` vanishes. -/
def zs (x : ι → Fin (b + 2)) : Finset ι := univ.filter (fun i => x i = 0)

/-- The shifted values on the complement of a set `Z` (meaningful when `Z` is the zero set). -/
def shiftDown (Z : Finset ι) (x : ι → Fin (b + 2)) : {i // i ∉ Z} → Fin (b + 1) :=
  fun i => ⟨(x i : ℕ) - 1, by have := (x i).isLt; omega⟩

/-- The inverse: `0` on `Z`, `u + 1` off `Z`. -/
def shiftUp (Z : Finset ι) (u : {i // i ∉ Z} → Fin (b + 1)) : ι → Fin (b + 2) :=
  fun i => if h : i ∈ Z then 0 else (u ⟨i, h⟩).succ

lemma zs_shiftUp (Z : Finset ι) (u : {i // i ∉ Z} → Fin (b + 1)) : zs (shiftUp Z u) = Z := by
  ext i
  unfold zs shiftUp
  rw [Finset.mem_filter]
  by_cases h : i ∈ Z
  · simp [h]
  · simp only [h, dite_false, iff_false, mem_univ, true_and]
    exact Fin.succ_ne_zero _

lemma sum_split (Z : Finset ι) (x : ι → Fin (b + 2)) (hx : zs x = Z) :
    ∑ i, (2 : ℤ) ^ (x i : ℕ) = Z.card + 2 * ∑ i : {i // i ∉ Z}, (2 : ℤ) ^ (shiftDown Z x i : ℕ) := by
  rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ Z)]
  congr 1
  · have : ∀ i ∈ univ.filter (fun i => i ∈ Z), (2 : ℤ) ^ (x i : ℕ) = 1 := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      have : x i = 0 := by rw [← hx] at hi; simpa [zs] using hi
      simp [this]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one]
    congr 1; congr 1; ext i; simp
  · rw [mul_sum]
    rw [Finset.sum_subtype (univ.filter (fun i => i ∉ Z)) (p := fun i => i ∉ Z) (by simp)
      (fun i => (2 : ℤ) ^ (x i : ℕ))]
    refine Fintype.sum_congr _ _ (fun i => ?_)
    simp only [shiftDown]
    have hne : x i ≠ 0 := fun h => i.2 (hx ▸ (by simp [zs, h] : (i : ι) ∈ zs x))
    have hpos : 0 < (x i : ℕ) := by
      rcases Nat.eq_zero_or_pos (x i : ℕ) with h | h
      · exact absurd (Fin.ext h) hne
      · exact h
    have h1 : ((x i : ℕ)) = ((x i : ℕ) - 1) + 1 := by omega
    rw [h1, pow_succ, Nat.add_sub_cancel]; ring

lemma shiftUp_shiftDown (Z : Finset ι) (x : ι → Fin (b + 2)) (hx : zs x = Z) :
    shiftUp Z (shiftDown Z x) = x := by
  funext i
  unfold shiftUp shiftDown
  by_cases h : i ∈ Z
  · rw [dite_cond_eq_true (eq_true h)]
    have : i ∈ zs x := hx ▸ h
    simp only [zs, mem_filter, mem_univ, true_and] at this
    exact this.symm
  · rw [dite_cond_eq_false (eq_false h)]
    have hne : x i ≠ 0 := fun h' => h (hx ▸ (by simp [zs, h'] : i ∈ zs x))
    have hpos : 0 < (x i : ℕ) := by
      rcases Nat.eq_zero_or_pos (x i : ℕ) with h0 | h0
      · exact absurd (Fin.ext h0) hne
      · exact h0
    ext; simp only [Fin.val_succ]; omega

lemma shiftDown_shiftUp (Z : Finset ι) (u : {i // i ∉ Z} → Fin (b + 1)) :
    shiftDown Z (shiftUp Z u) = u := by
  funext i
  unfold shiftUp shiftDown
  ext
  simp only [dite_cond_eq_false (eq_false i.2), Fin.val_succ, Nat.add_sub_cancel]

end Split

/-! ## The recursion -/

lemma card_fiber (b : ℕ) {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (Z : Finset ι) (Z' : Finset ι') (c : ℤ) :
    ((univ.filter (fun p : (ι → Fin (b + 2)) × (ι' → Fin (b + 2)) =>
        (∑ i, (2 : ℤ) ^ (p.1 i : ℕ)) + c = ∑ j, (2 : ℤ) ^ (p.2 j : ℕ))).filter
        (fun p => (zs p.1, zs p.2) = (Z, Z'))).card
      = (univ.filter (fun q : ({i // i ∉ Z} → Fin (b + 1)) × ({j // j ∉ Z'} → Fin (b + 1)) =>
          (Z.card : ℤ) + 2 * (∑ i, (2 : ℤ) ^ (q.1 i : ℕ)) + c
            = Z'.card + 2 * ∑ j, (2 : ℤ) ^ (q.2 j : ℕ))).card := by
  refine Finset.card_nbij' (fun p => (shiftDown Z p.1, shiftDown Z' p.2))
    (fun q => (shiftUp Z q.1, shiftUp Z' q.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, Prod.mk.injEq] at hp ⊢
    obtain ⟨hsum, h1, h2⟩ := hp
    rw [sum_split Z p.1 h1, sum_split Z' p.2 h2] at hsum
    linarith
  · intro q hq
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, Prod.mk.injEq] at hq ⊢
    refine ⟨?_, zs_shiftUp Z q.1, zs_shiftUp Z' q.2⟩
    rw [sum_split Z _ (zs_shiftUp Z q.1), sum_split Z' _ (zs_shiftUp Z' q.2),
      shiftDown_shiftUp, shiftDown_shiftUp]
    linarith
  · intro p hp
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, Prod.mk.injEq] at hp
    obtain ⟨_, h1, h2⟩ := hp
    ext1
    · exact shiftUp_shiftDown Z p.1 h1
    · exact shiftUp_shiftDown Z' p.2 h2
  · intro q _
    ext1
    · exact shiftDown_shiftUp Z q.1
    · exact shiftDown_shiftUp Z' q.2

lemma card_parity {α β : Type} [Fintype α] [Fintype β] (S S' : ℕ) (c : ℤ) (U : α → ℤ) (V : β → ℤ) :
    (univ.filter (fun q : α × β => (S : ℤ) + 2 * U q.1 + c = S' + 2 * V q.2)).card
      = if (2 : ℤ) ∣ (S - S' + c) then
          (univ.filter (fun q : α × β => U q.1 + (S - S' + c) / 2 = V q.2)).card else 0 := by
  split_ifs with h
  · obtain ⟨d, hd⟩ := h
    congr 1
    apply filter_congr
    intro q _
    rw [hd, Int.mul_ediv_cancel_left _ two_ne_zero]
    constructor <;> intro h' <;> linarith
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro q _ hq
    exact h ⟨V q.2 - U q.1, by linarith⟩

lemma card_parity' (b : ℕ) {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (S S' : ℕ) (c : ℤ) :
    (univ.filter (fun q : (α → Fin (b + 1)) × (β → Fin (b + 1)) =>
        (S : ℤ) + 2 * (∑ i, (2 : ℤ) ^ (q.1 i : ℕ)) + c = S' + 2 * ∑ j, (2 : ℤ) ^ (q.2 j : ℕ))).card
      = if (2 : ℤ) ∣ ((S : ℤ) - S' + c) then
          (univ.filter (fun p : (α → Fin (b + 1)) × (β → Fin (b + 1)) =>
            (∑ i, (2 : ℤ) ^ (p.1 i : ℕ)) + ((S : ℤ) - S' + c) / 2 = ∑ j, (2 : ℤ) ^ (p.2 j : ℕ))).card
        else 0 := by
  split_ifs with h
  · obtain ⟨d, hd⟩ := h
    congr 1
    apply filter_congr
    intro q _
    rw [hd, Int.mul_ediv_cancel_left _ two_ne_zero]
    constructor <;> intro h' <;> linarith
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro q _ hq
    exact h ⟨(∑ j, (2 : ℤ) ^ (q.2 j : ℕ)) - ∑ i, (2 : ℤ) ^ (q.1 i : ℕ), by linarith⟩

theorem Fc_succ (b : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (c : ℤ) :
    Fc (b + 2) ι ι' c = ∑ Z ∈ (univ : Finset ι).powerset, ∑ Z' ∈ (univ : Finset ι').powerset,
      if (2 : ℤ) ∣ ((Z.card : ℤ) - Z'.card + c) then
        Fc (b + 1) {i // i ∉ Z} {j // j ∉ Z'} (((Z.card : ℤ) - Z'.card + c) / 2) else 0 := by
  unfold Fc
  rw [card_eq_sum_card_fiberwise (f := fun p : (ι → Fin (b + 2)) × (ι' → Fin (b + 2)) => (zs p.1, zs p.2))
    (t := (univ : Finset ι).powerset ×ˢ (univ : Finset ι').powerset)
    (fun p _ => mem_product.mpr ⟨mem_powerset.mpr (subset_univ _), mem_powerset.mpr (subset_univ _)⟩)]
  rw [sum_product]
  refine sum_congr rfl (fun Z _ => sum_congr rfl (fun Z' _ => ?_))
  rw [card_fiber, card_parity']


/-! ## The recursion for `G` -/

lemma card_compl_subtype (A : ℕ) (Z : Finset (Fin A)) :
    Fintype.card {i // i ∉ Z} = A - Z.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

theorem G_succ (b A A' : ℕ) (c : ℤ) :
    G (b + 2) A A' c = ∑ s ∈ range (A + 1), ∑ s' ∈ range (A' + 1),
      A.choose s * A'.choose s' *
        (if (2 : ℤ) ∣ ((s : ℤ) - s' + c) then G (b + 1) (A - s) (A' - s') (((s : ℤ) - s' + c) / 2)
          else 0) := by
  unfold G
  rw [Fc_succ]
  simp only [Fc_eq_G, card_compl_subtype]
  have h1 := Finset.sum_powerset_apply_card (x := (univ : Finset (Fin A)))
    (f := fun s => ∑ Z' ∈ (univ : Finset (Fin A')).powerset,
      if (2 : ℤ) ∣ ((s : ℤ) - Z'.card + c) then
        G (b + 1) (A - s) (A' - Z'.card) (((s : ℤ) - Z'.card + c) / 2) else 0)
  rw [card_univ, Fintype.card_fin] at h1
  rw [h1]
  refine sum_congr rfl (fun s _ => ?_)
  have h2 := Finset.sum_powerset_apply_card (x := (univ : Finset (Fin A')))
    (f := fun s' => if (2 : ℤ) ∣ ((s : ℤ) - s' + c) then
        G (b + 1) (A - s) (A' - s') (((s : ℤ) - s' + c) / 2) else 0)
  rw [card_univ, Fintype.card_fin] at h2
  rw [h2, smul_eq_mul, mul_sum]
  refine sum_congr rfl (fun s' _ => ?_)
  simp only [smul_eq_mul, Fintype.card_fin]; ring

theorem G_one (A A' : ℕ) (c : ℤ) : G 1 A A' c = if (A : ℤ) + c = A' then 1 else 0 := by
  unfold G Fc
  have hx : ∀ p : (Fin A → Fin 1) × (Fin A' → Fin 1),
      ((∑ i, (2 : ℤ) ^ (p.1 i : ℕ)) + c = ∑ j, (2 : ℤ) ^ (p.2 j : ℕ)) ↔ ((A : ℤ) + c = A') := by
    intro p
    have e1 : ∀ i, (p.1 i : ℕ) = 0 := fun i => Fin.val_eq_zero _
    have e2 : ∀ j, (p.2 j : ℕ) = 0 := fun j => Fin.val_eq_zero _
    simp [e1, e2]
  rw [filter_congr (fun p _ => hx p)]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `D_K(b) = G b K K 0`. -/
theorem DK_eq_G (K b : ℕ) : DK K b = G b K K 0 := by
  unfold DK G Fc
  congr 1
  apply filter_congr
  intro p _
  rw [add_zero]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-! ## Evaluation by a table (definitions in `D10Core`) -/

lemma sumRange_eq (n : ℕ) (f : ℕ → ℕ) : sumRange n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange, ih, sum_range_succ]

lemma factC_eq (n : ℕ) : factC n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [factC, ih, Nat.factorial_succ]

lemma chooseC_eq (n k : ℕ) : chooseC n k = n.choose k := by
  unfold chooseC
  split_ifs with h
  · rw [factC_eq, factC_eq, factC_eq, Nat.choose_eq_factorial_div_factorial h]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]

lemma emod_two_iff (x : ℤ) : x % 2 = 0 ↔ (2 : ℤ) ∣ x := Int.dvd_iff_emod_eq_zero.symm

lemma stepF_eq (f : ℕ → ℕ → ℤ → ℕ) (A A' : ℕ) (c : ℤ) :
    stepF f A A' c = ∑ s ∈ range (A + 1), ∑ s' ∈ range (A' + 1),
      A.choose s * A'.choose s' *
        (if (2 : ℤ) ∣ ((s : ℤ) - s' + c) then f (A - s) (A' - s') (((s : ℤ) - s' + c) / 2) else 0) := by
  unfold stepF
  rw [sumRange_eq]
  refine sum_congr rfl (fun s _ => ?_)
  rw [sumRange_eq]
  refine sum_congr rfl (fun s' _ => ?_)
  rw [chooseC_eq, chooseC_eq]
  simp only [emod_two_iff]

/-- The domain as a proposition. -/
def inDom (K A A' : ℕ) (c : ℤ) : Prop := A ≤ K ∧ A' ≤ K ∧ -(K : ℤ) ≤ c ∧ c ≤ K

lemma inDomB_eq_true {K A A' : ℕ} {c : ℤ} (h : inDom K A A' c) : inDomB K A A' c = true := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [inDomB, h1, h2, h3, h4]

lemma idx_lt {K A A' : ℕ} {c : ℤ} (h : inDom K A A' c) : idx K A A' c < tabSize K := by
  obtain ⟨hA, hA', hc1, hc2⟩ := h
  unfold idx tabSize
  have : (c + K).toNat < 2 * K + 1 := by omega
  have h1 : A * (K + 1) + A' < (K + 1) * (K + 1) := by nlinarith
  nlinarith

lemma dec_idx {K A A' : ℕ} {c : ℤ} (h : inDom K A A' c) :
    decA K (idx K A A' c) = A ∧ decA' K (idx K A A' c) = A' ∧ decC K (idx K A A' c) = c := by
  obtain ⟨hA, hA', hc1, hc2⟩ := h
  have hr : (c + K).toNat < 2 * K + 1 := by omega
  have hpos : 0 < 2 * K + 1 := by omega
  unfold decA decA' decC idx
  have q1 : ((A * (K + 1) + A') * (2 * K + 1) + (c + K).toNat) / (2 * K + 1) = A * (K + 1) + A' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr, zero_add]
  have q2 : ((A * (K + 1) + A') * (2 * K + 1) + (c + K).toNat) % (2 * K + 1) = (c + K).toNat := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [q1, q2]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · omega

lemma look_ofFn (K : ℕ) (g : Fin (tabSize K) → ℕ) {A A' : ℕ} {c : ℤ} (h : inDom K A A' c) :
    look K (Array.ofFn g) A A' c = g ⟨idx K A A' c, idx_lt h⟩ := by
  unfold look
  rw [if_pos (inDomB_eq_true h), Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [idx_lt h]

lemma stepF_congr (K : ℕ) {f g : ℕ → ℕ → ℤ → ℕ}
    (hfg : ∀ A A' c, inDom K A A' c → f A A' c = g A A' c) {A A' : ℕ} {c : ℤ} (h : inDom K A A' c) :
    stepF f A A' c = stepF g A A' c := by
  obtain ⟨hA, hA', hc1, hc2⟩ := h
  rw [stepF_eq, stepF_eq]
  refine sum_congr rfl (fun s hs => sum_congr rfl (fun s' hs' => ?_))
  have hs1 := Nat.lt_succ_iff.mp (mem_range.mp hs)
  have hs1' := Nat.lt_succ_iff.mp (mem_range.mp hs')
  split_ifs with hd
  · rw [hfg]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have : -(2 * (K : ℤ)) ≤ (s : ℤ) - s' + c := by omega
      omega
    · have : (s : ℤ) - s' + c ≤ 2 * K := by omega
      omega
  · rfl

theorem look_tab (K n : ℕ) : ∀ A A' c, inDom K A A' c → look K (tab K n) A A' c = G (n + 1) A A' c := by
  induction n with
  | zero =>
    intro A A' c h
    rw [tab, look_ofFn K _ h, G_one]
    obtain ⟨h1, h2, h3⟩ := dec_idx h
    simp only [h1, h2, h3]
  | succ n ih =>
    intro A A' c h
    rw [tab, look_ofFn K _ h]
    obtain ⟨h1, h2, h3⟩ := dec_idx h
    simp only [h1, h2, h3]
    rw [stepF_congr K ih h, G_succ, stepF_eq]

/-- `D_K(b) = DKv K b` for `b ≥ 1`. -/
theorem DK_eq_DKv (K b : ℕ) (hb : 1 ≤ b) : DK K b = DKv K b := by
  unfold DKv
  rw [DK_eq_G, look_tab K (b - 1) K K 0 ⟨le_rfl, le_rfl, by omega, by omega⟩]
  congr 1; omega

lemma DKlist_go (K : ℕ) : ∀ n m (acc : List ℕ), DKlist.go K n (tab K m) acc
    = ((List.range n).map (fun i => look K (tab K (m + i)) K K 0)).reverse ++ acc := by
  intro n
  induction n with
  | zero => intro m acc; simp [DKlist.go]
  | succ n ih =>
    intro m acc
    rw [DKlist.go]
    have : Array.ofFn (n := tabSize K) (fun i => stepF (look K (tab K m)) (decA K i) (decA' K i) (decC K i))
        = tab K (m + 1) := rfl
    rw [this, ih (m + 1)]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, add_zero]
    congr 2
    refine List.map_congr_left (fun i _ => ?_)
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    congr 2; omega

theorem DKlist_get (K B b : ℕ) (hb : 1 ≤ b) (hbB : b ≤ B) : (DKlist K B).getD (b - 1) 0 = DKv K b := by
  unfold DKlist
  rw [DKlist_go K B 0 [], List.append_nil, List.reverse_reverse, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range (by omega)]
  simp [DKv]

end Erdos10.Delta10

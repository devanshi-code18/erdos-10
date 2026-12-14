import Mathlib

/-!
# Theorem R, tail sieve: truncated sieve trees

A family `T` of finite sets of primes closed under removing the smallest element (a tree of
decreasing prime sequences, `PrefixClosed`) has boundary `bdry P T`: the sets `d ⊆ P` outside `T`
whose smallest element removed lies in `T`. For every finite `H ⊆ P` (the primes hit):

`∑_{S ∈ T, S ⊆ H} (−1)^{|S|} + ∑_{d ∈ ∂T, d ⊆ H, no element of H below min d} (−1)^{|d|} = [H = ∅]`

(`tree_identity`). Hence `[H = ∅] ≥ ∑_T (−1)^{|S|}[S ⊆ H] − #{d ∈ ∂T odd, d ⊆ H}` and
`[H = ∅] ≤ ∑_T (−1)^{|S|}[S ⊆ H] + #{d ∈ ∂T even, d ⊆ H}` (truncated Buchstab: stops of one sign are
dropped, stops of the other sign cost their hit probability). Averaged versions: `avg_lower`,
`avg_upper`.
-/

namespace E3.RT

open Finset

/-- Closed under removing the smallest element, and containing `∅`. -/
structure PrefixClosed (T : Finset (Finset ℕ)) : Prop where
  empty : ∅ ∈ T
  erase_min : ∀ S ∈ T, ∀ a ∈ S, (∀ x ∈ S, a ≤ x) → S.erase a ∈ T

open Classical in
/-- Boundary of `T` inside `P`. -/
noncomputable def bdry (P : Finset ℕ) (T : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  P.powerset.filter (fun d => d ∉ T ∧ ∃ a ∈ d, (∀ x ∈ d, a ≤ x) ∧ d.erase a ∈ T)

open Classical in
noncomputable def fT (T : Finset (Finset ℕ)) (H : Finset ℕ) : ℝ :=
  ∑ S ∈ T.filter (· ⊆ H), (-1 : ℝ) ^ S.card

open Classical in
noncomputable def bT (P : Finset ℕ) (T : Finset (Finset ℕ)) (H : Finset ℕ) : ℝ :=
  ∑ d ∈ (bdry P T).filter (fun d => d ⊆ H ∧ ∀ h ∈ H, ∃ x ∈ d, x ≤ h), (-1 : ℝ) ^ d.card

lemma insert_erase_min {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) : insert a (S.erase a) = S := insert_erase ha

/-- **The tree identity.** -/
theorem tree_identity (P : Finset ℕ) (T : Finset (Finset ℕ)) (hpc : PrefixClosed T) :
    ∀ H : Finset ℕ, H ⊆ P → fT T H + bT P T H = if H = ∅ then 1 else 0 := by
  classical
  intro H
  induction H using Finset.induction_on_min with
  | empty =>
    intro _
    have h1 : T.filter (· ⊆ (∅ : Finset ℕ)) = {∅} := by
      ext S; simp only [mem_filter, subset_empty, mem_singleton]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro rfl; exact ⟨hpc.empty, rfl⟩
    have h2 : (bdry P T).filter (fun d => d ⊆ (∅ : Finset ℕ) ∧ ∀ h ∈ (∅ : Finset ℕ), ∃ x ∈ d, x ≤ h) = ∅ := by
      apply filter_false_of_mem
      intro d hd hc
      rw [bdry, mem_filter] at hd
      obtain ⟨a, ha, _⟩ := hd.2.2
      exact absurd (hc.1 ha) (Finset.notMem_empty a)
    unfold fT bT
    rw [h1, h2]
    simp
  | insert a H ha ih =>
    intro hP
    have haH : a ∉ H := fun h => lt_irrefl a (ha a h)
    have hHP : H ⊆ P := (subset_insert a H).trans hP
    have haP : a ∈ P := hP (mem_insert_self a H)
    have ih' := ih hHP
    have hne : insert a H ≠ ∅ := insert_ne_empty a H
    rw [if_neg hne]
    -- split `fT`
    set A := (T.filter (· ⊆ H)).filter (fun S => insert a S ∈ T) with hA
    set B := (T.filter (· ⊆ H)).filter (fun S => insert a S ∉ T) with hB
    have hmin : ∀ S ⊆ H, ∀ x ∈ insert a S, a ≤ x := by
      intro S hS x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact le_refl _
      · exact (ha x (hS hx)).le
    have haS : ∀ S ⊆ H, a ∉ S := fun S hS h => haH (hS h)
    have hf : fT T (insert a H) = fT T H - ∑ S ∈ A, (-1 : ℝ) ^ S.card := by
      unfold fT
      have hsplit : T.filter (· ⊆ insert a H) = T.filter (· ⊆ H) ∪ A.image (insert a) := by
        ext S
        simp only [mem_union, mem_filter, mem_image, hA]
        constructor
        · rintro ⟨hST, hSH⟩
          by_cases haS' : a ∈ S
          · right
            refine ⟨S.erase a, ⟨⟨?_, ?_⟩, ?_⟩, insert_erase haS'⟩
            · exact hpc.erase_min S hST a haS' (by
                intro x hx
                rcases mem_insert.1 (hSH hx) with rfl | hx'
                · exact le_refl _
                · exact (ha x hx').le)
            · intro x hx
              rcases mem_insert.1 (hSH (mem_of_mem_erase hx)) with rfl | hx'
              · exact absurd hx (notMem_erase x S)
              · exact hx'
            · rw [insert_erase haS']; exact hST
          · left
            refine ⟨hST, fun x hx => ?_⟩
            rcases mem_insert.1 (hSH hx) with rfl | hx'
            · exact absurd hx haS'
            · exact hx'
        · rintro (⟨hST, hSH⟩ | ⟨S', ⟨⟨_, hS'H⟩, hS'T⟩, rfl⟩)
          · exact ⟨hST, hSH.trans (subset_insert a H)⟩
          · exact ⟨hS'T, insert_subset_insert a hS'H⟩
      have hdisj : Disjoint (T.filter (· ⊆ H)) (A.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro S hS hS'
        rw [mem_filter] at hS
        obtain ⟨S', _, rfl⟩ := mem_image.1 hS'
        exact haH (hS.2 (mem_insert_self a S'))
      rw [hsplit, sum_union hdisj, sum_image (fun x hx y hy hxy => by
        have hx' := (mem_filter.1 (mem_filter.1 hx).1).2
        have hy' := (mem_filter.1 (mem_filter.1 hy).1).2
        have := congrArg (fun s => s.erase a) hxy
        simp only [erase_insert (haS x hx'), erase_insert (haS y hy')] at this
        exact this)]
      have : ∑ x ∈ A, (-1 : ℝ) ^ (insert a x).card = - ∑ S ∈ A, (-1 : ℝ) ^ S.card := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl (fun S hS => ?_)
        have hSH := (mem_filter.1 (mem_filter.1 hS).1).2
        rw [card_insert_of_notMem (haS S hSH), pow_succ]; ring
      rw [this]; ring
    have hb : bT P T (insert a H) = - ∑ S ∈ B, (-1 : ℝ) ^ S.card := by
      unfold bT
      have hset : (bdry P T).filter (fun d => d ⊆ insert a H ∧ ∀ h ∈ insert a H, ∃ x ∈ d, x ≤ h)
          = B.image (insert a) := by
        ext d
        simp only [mem_filter, mem_image, hB, bdry, mem_powerset]
        constructor
        · rintro ⟨⟨hdP, hdT, a', ha'd, ha'min, ha'T⟩, hdH, hcond⟩
          obtain ⟨x, hxd, hxa⟩ := hcond a (mem_insert_self a H)
          have hxa' : x = a := by
            rcases mem_insert.1 (hdH hxd) with h | h
            · exact h
            · exact absurd (ha x h) (not_lt.2 hxa)
          subst hxa'
          have hada : a' = x := le_antisymm (ha'min x hxd) (by
            rcases mem_insert.1 (hdH ha'd) with h | h
            · exact h.symm ▸ le_refl _
            · exact (ha a' h).le)
          subst hada
          refine ⟨d.erase a', ⟨⟨ha'T, ?_⟩, ?_⟩, insert_erase ha'd⟩
          · intro y hy
            rcases mem_insert.1 (hdH (mem_of_mem_erase hy)) with rfl | hy'
            · exact absurd hy (notMem_erase y d)
            · exact hy'
          · rw [insert_erase ha'd]; exact hdT
        · rintro ⟨S, ⟨⟨hST, hSH⟩, hST'⟩, rfl⟩
          refine ⟨⟨insert_subset haP (hSH.trans hHP), hST', a, mem_insert_self a S, hmin S hSH, ?_⟩,
            insert_subset_insert a hSH, ?_⟩
          · rw [erase_insert (haS S hSH)]; exact hST
          · intro h _; exact ⟨a, mem_insert_self a S, by
              rcases mem_insert.1 ‹h ∈ insert a H› with rfl | h'
              · exact le_refl _
              · exact (ha h h').le⟩
      rw [hset, sum_image (fun x hx y hy hxy => by
        have hx' := (mem_filter.1 (mem_filter.1 hx).1).2
        have hy' := (mem_filter.1 (mem_filter.1 hy).1).2
        have := congrArg (fun s => s.erase a) hxy
        simp only [erase_insert (haS x hx'), erase_insert (haS y hy')] at this
        exact this)]
      rw [← sum_neg_distrib]
      refine sum_congr rfl (fun S hS => ?_)
      have hSH := (mem_filter.1 (mem_filter.1 hS).1).2
      rw [card_insert_of_notMem (haS S hSH), pow_succ]; ring
    have hAB : ∑ S ∈ A, (-1 : ℝ) ^ S.card + ∑ S ∈ B, (-1 : ℝ) ^ S.card = fT T H := by
      unfold fT
      rw [hA, hB, sum_filter_add_sum_filter_not]
    rw [hf, hb]
    linarith

open Classical in
lemma bT_ge (P : Finset ℕ) (T : Finset (Finset ℕ)) (H : Finset ℕ) :
    -(((bdry P T).filter (fun d => Odd d.card ∧ d ⊆ H)).card : ℝ) ≤ bT P T H := by
  unfold bT
  have h1 : ∑ d ∈ (bdry P T).filter (fun d => d ⊆ H ∧ ∀ h ∈ H, ∃ x ∈ d, x ≤ h), (-1 : ℝ) ^ d.card
      ≥ ∑ d ∈ (bdry P T).filter (fun d => d ⊆ H ∧ ∀ h ∈ H, ∃ x ∈ d, x ≤ h),
          (if Odd d.card then (-1 : ℝ) else 0) := by
    apply sum_le_sum; intro d _
    rcases Nat.even_or_odd d.card with he | ho
    · rw [he.neg_one_pow, if_neg (Nat.not_odd_iff_even.2 he)]; norm_num
    · rw [ho.neg_one_pow, if_pos ho]
  have h2 : ∑ d ∈ (bdry P T).filter (fun d => d ⊆ H ∧ ∀ h ∈ H, ∃ x ∈ d, x ≤ h),
      (if Odd d.card then (-1 : ℝ) else 0)
      = -(((bdry P T).filter (fun d => d ⊆ H ∧ ∀ h ∈ H, ∃ x ∈ d, x ≤ h)).filter (fun d => Odd d.card)).card := by
    rw [← sum_filter]; simp
  have h3 : (((bdry P T).filter (fun d => d ⊆ H ∧ ∀ h ∈ H, ∃ x ∈ d, x ≤ h)).filter (fun d => Odd d.card)).card
      ≤ ((bdry P T).filter (fun d => Odd d.card ∧ d ⊆ H)).card := by
    apply card_le_card
    intro d hd
    simp only [mem_filter] at hd ⊢
    exact ⟨hd.1.1, hd.2, hd.1.2.1⟩
  have h3' : ((((bdry P T).filter (fun d => d ⊆ H ∧ ∀ h ∈ H, ∃ x ∈ d, x ≤ h)).filter (fun d => Odd d.card)).card : ℝ)
      ≤ ((bdry P T).filter (fun d => Odd d.card ∧ d ⊆ H)).card := by exact_mod_cast h3
  linarith

open Classical in
lemma bT_le (P : Finset ℕ) (T : Finset (Finset ℕ)) (H : Finset ℕ) :
    bT P T H ≤ (((bdry P T).filter (fun d => Even d.card ∧ d ⊆ H)).card : ℝ) := by
  unfold bT
  have h1 : ∑ d ∈ (bdry P T).filter (fun d => d ⊆ H ∧ ∀ h ∈ H, ∃ x ∈ d, x ≤ h), (-1 : ℝ) ^ d.card
      ≤ ∑ d ∈ (bdry P T).filter (fun d => d ⊆ H ∧ ∀ h ∈ H, ∃ x ∈ d, x ≤ h),
          (if Even d.card then (1 : ℝ) else 0) := by
    apply sum_le_sum; intro d _
    rcases Nat.even_or_odd d.card with he | ho
    · rw [he.neg_one_pow, if_pos he]
    · rw [ho.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 ho)]; norm_num
  have h2 : ∑ d ∈ (bdry P T).filter (fun d => d ⊆ H ∧ ∀ h ∈ H, ∃ x ∈ d, x ≤ h),
      (if Even d.card then (1 : ℝ) else 0)
      = (((bdry P T).filter (fun d => d ⊆ H ∧ ∀ h ∈ H, ∃ x ∈ d, x ≤ h)).filter (fun d => Even d.card)).card := by
    rw [← sum_filter]; simp
  have h3 : (((bdry P T).filter (fun d => d ⊆ H ∧ ∀ h ∈ H, ∃ x ∈ d, x ≤ h)).filter (fun d => Even d.card)).card
      ≤ ((bdry P T).filter (fun d => Even d.card ∧ d ⊆ H)).card := by
    apply card_le_card
    intro d hd
    simp only [mem_filter] at hd ⊢
    exact ⟨hd.1.1, hd.2, hd.1.2.1⟩
  have h3' : ((((bdry P T).filter (fun d => d ⊆ H ∧ ∀ h ∈ H, ∃ x ∈ d, x ≤ h)).filter (fun d => Even d.card)).card : ℝ)
      ≤ ((bdry P T).filter (fun d => Even d.card ∧ d ⊆ H)).card := by exact_mod_cast h3
  linarith

open Classical in
/-- **Averaged lower bound.** -/
theorem avg_lower {α : Type*} (P : Finset ℕ) (T : Finset (Finset ℕ)) (hpc : PrefixClosed T)
    (Ω : Finset α) (μ : α → ℝ) (hμ : ∀ ω ∈ Ω, 0 ≤ μ ω) (Hs : α → Finset ℕ) (hHs : ∀ ω ∈ Ω, Hs ω ⊆ P) :
    ∑ S ∈ T, (-1 : ℝ) ^ S.card * ∑ ω ∈ Ω, (if S ⊆ Hs ω then μ ω else 0)
      - ∑ d ∈ (bdry P T).filter (fun d => Odd d.card), ∑ ω ∈ Ω, (if d ⊆ Hs ω then μ ω else 0)
      ≤ ∑ ω ∈ Ω, (if Hs ω = ∅ then μ ω else 0) := by
  have hpt : ∀ ω ∈ Ω, (∑ S ∈ T, (-1 : ℝ) ^ S.card * (if S ⊆ Hs ω then μ ω else 0)
      - ∑ d ∈ (bdry P T).filter (fun d => Odd d.card), (if d ⊆ Hs ω then μ ω else 0))
      ≤ (if Hs ω = ∅ then μ ω else 0) := by
    intro ω hω
    have hid := tree_identity P T hpc (Hs ω) (hHs ω hω)
    have hb := bT_ge P T (Hs ω)
    have e1 : ∑ S ∈ T, (-1 : ℝ) ^ S.card * (if S ⊆ Hs ω then μ ω else 0) = μ ω * fT T (Hs ω) := by
      unfold fT; rw [sum_filter, mul_sum]
      refine sum_congr rfl (fun S _ => ?_); split_ifs <;> ring
    have e2 : ∑ d ∈ (bdry P T).filter (fun d => Odd d.card), (if d ⊆ Hs ω then μ ω else 0)
        = μ ω * (((bdry P T).filter (fun d => Odd d.card ∧ d ⊆ Hs ω)).card : ℝ) := by
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]; ring
    have e3 : (if Hs ω = ∅ then μ ω else 0) = μ ω * (if Hs ω = ∅ then 1 else 0) := by
      split_ifs <;> ring
    rw [e1, e2, e3, ← hid]
    have := mul_le_mul_of_nonneg_left hb (hμ ω hω)
    nlinarith
  calc _ = ∑ ω ∈ Ω, (∑ S ∈ T, (-1 : ℝ) ^ S.card * (if S ⊆ Hs ω then μ ω else 0)
      - ∑ d ∈ (bdry P T).filter (fun d => Odd d.card), (if d ⊆ Hs ω then μ ω else 0)) := by
        rw [sum_sub_distrib]
        congr 1
        · simp only [mul_sum]; exact sum_comm
        · exact sum_comm
    _ ≤ _ := sum_le_sum hpt

open Classical in
/-- **Averaged upper bound.** -/
theorem avg_upper {α : Type*} (P : Finset ℕ) (T : Finset (Finset ℕ)) (hpc : PrefixClosed T)
    (Ω : Finset α) (μ : α → ℝ) (hμ : ∀ ω ∈ Ω, 0 ≤ μ ω) (Hs : α → Finset ℕ) (hHs : ∀ ω ∈ Ω, Hs ω ⊆ P) :
    ∑ ω ∈ Ω, (if Hs ω = ∅ then μ ω else 0)
      ≤ ∑ S ∈ T, (-1 : ℝ) ^ S.card * ∑ ω ∈ Ω, (if S ⊆ Hs ω then μ ω else 0)
        + ∑ d ∈ (bdry P T).filter (fun d => Even d.card), ∑ ω ∈ Ω, (if d ⊆ Hs ω then μ ω else 0) := by
  have hpt : ∀ ω ∈ Ω, (if Hs ω = ∅ then μ ω else 0) ≤
      (∑ S ∈ T, (-1 : ℝ) ^ S.card * (if S ⊆ Hs ω then μ ω else 0)
      + ∑ d ∈ (bdry P T).filter (fun d => Even d.card), (if d ⊆ Hs ω then μ ω else 0)) := by
    intro ω hω
    have hid := tree_identity P T hpc (Hs ω) (hHs ω hω)
    have hb := bT_le P T (Hs ω)
    have e1 : ∑ S ∈ T, (-1 : ℝ) ^ S.card * (if S ⊆ Hs ω then μ ω else 0) = μ ω * fT T (Hs ω) := by
      unfold fT; rw [sum_filter, mul_sum]
      refine sum_congr rfl (fun S _ => ?_); split_ifs <;> ring
    have e2 : ∑ d ∈ (bdry P T).filter (fun d => Even d.card), (if d ⊆ Hs ω then μ ω else 0)
        = μ ω * (((bdry P T).filter (fun d => Even d.card ∧ d ⊆ Hs ω)).card : ℝ) := by
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]; ring
    have e3 : (if Hs ω = ∅ then μ ω else 0) = μ ω * (if Hs ω = ∅ then 1 else 0) := by
      split_ifs <;> ring
    rw [e1, e2, e3, ← hid]
    have := mul_le_mul_of_nonneg_left hb (hμ ω hω)
    nlinarith
  calc _ ≤ ∑ ω ∈ Ω, (∑ S ∈ T, (-1 : ℝ) ^ S.card * (if S ⊆ Hs ω then μ ω else 0)
      + ∑ d ∈ (bdry P T).filter (fun d => Even d.card), (if d ⊆ Hs ω then μ ω else 0)) := sum_le_sum hpt
    _ = _ := by
        rw [sum_add_distrib]
        congr 1
        · simp only [mul_sum]; exact sum_comm
        · exact sum_comm

end E3.RT

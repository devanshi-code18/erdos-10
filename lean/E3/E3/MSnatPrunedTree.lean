import E3.MSnatPieces
import E3.MSnatPb

/-!
# Theorem 10.31 (MS♮): the weights (`PrunedTree`)

Proof of E3's `E3.MS.PrunedTree` from the graph-pruned least-hit identity and the gated expansion tree
(`E3/MSnatPb.lean`).
-/

namespace E3.MS.PT

open Finset Erdos10.MSnat

/-! ### The tree unrolled into a sum over sets -/

section Unroll

variable (admS : ℕ → Finset ℕ → ℕ → Bool) (adj : ℕ → ℕ → Bool) (x : ℕ → ℝ)

/-- List-based admissibility from a (depth, prefix set) rule. -/
def admL (pre : List ℕ) (q : ℕ) : Bool := admS pre.length pre.toFinset q

/-- Available set after choosing `S` from `W`: smaller than all of `S`, no edge to `S`. -/
def avail (W S : Finset ℕ) : Finset ℕ :=
  W.filter (fun r => (∀ s ∈ S, r < s) ∧ ∀ s ∈ S, adj r s = false)

/-- Independence for the oriented edge relation used by `child`. -/
def IndepA (S : Finset ℕ) : Prop := ∀ p ∈ S, ∀ q ∈ S, p < q → adj p q = false

/-- Chain condition relative to a prefix. -/
def ChainA (pre : List ℕ) (S : Finset ℕ) : Prop :=
  ∀ q ∈ S, admS (pre.length + (S.filter (q < ·)).card) (pre.toFinset ∪ S.filter (q < ·)) q = true

open Classical in
/-- Retained sets relative to a prefix. -/
noncomputable def ret (pre : List ℕ) (W : Finset ℕ) : Finset (Finset ℕ) :=
  W.powerset.filter (fun S => IndepA adj S ∧ ChainA admS pre S)

/-- Generic tree recursion with node value `g depth available`. -/
def trec (g : ℕ → Finset ℕ → ℝ) : ℕ → List ℕ → Finset ℕ → ℝ
  | 0, pre, W => g pre.length W
  | n + 1, pre, W => g pre.length W +
      ∑ q ∈ W.filter (fun q => admL admS pre q), x q * trec g n (pre ++ [q]) (child adj W q)

theorem avail_empty (W : Finset ℕ) : avail adj W ∅ = W := by
  ext r; simp [avail]

theorem avail_insert (W S' : Finset ℕ) (q : ℕ) (hS' : S' ⊆ child adj W q) :
    avail adj W (insert q S') = avail adj (child adj W q) S' := by
  ext r
  simp only [avail, child, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
  constructor
  · rintro ⟨hrW, ⟨hrq, hrS⟩, ⟨hadj, hadjS⟩⟩
    exact ⟨⟨⟨hrW, hrq⟩, by simpa using hadj⟩, hrS, hadjS⟩
  · rintro ⟨⟨⟨hrW, hrq⟩, hadj⟩, hrS, hadjS⟩
    exact ⟨hrW, ⟨hrq, hrS⟩, ⟨by simpa using hadj, hadjS⟩⟩

theorem mem_child {W : Finset ℕ} {q r : ℕ} : r ∈ child adj W q ↔ r ∈ W ∧ r < q ∧ adj r q = false := by
  simp [child, and_assoc]

/-- Splitting retained sets by their maximum. -/
theorem sum_ret_split (pre : List ℕ) (W : Finset ℕ) (f : Finset ℕ → ℝ) :
    ∑ S ∈ ret admS adj pre W, f S = f ∅ +
      ∑ q ∈ W.filter (fun q => admL admS pre q),
        ∑ S' ∈ ret admS adj (pre ++ [q]) (child adj W q), f (insert q S') := by
  classical
  have hempty : ∅ ∈ ret admS adj pre W := by
    refine Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, ?_, ?_⟩ <;> simp [IndepA, ChainA]
  rw [← Finset.add_sum_erase _ _ hempty]
  congr 1
  -- fibre the nonempty retained sets by their maximum
  set R := (ret admS adj pre W).erase ∅
  have hne : ∀ S ∈ R, S.Nonempty := fun S hS =>
    Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 hS).1
  let key : Finset ℕ → ℕ := fun S => S.sup id
  have hkey_mem : ∀ S ∈ R, key S ∈ S := fun S hS => by
    obtain ⟨m, hm⟩ := Finset.exists_max_image S id (hne S hS)
    have : key S = m := le_antisymm (Finset.sup_le fun b hb => hm.2 b hb) (Finset.le_sup (f := id) hm.1)
    rw [this]; exact hm.1
  have hkey_max : ∀ S ∈ R, ∀ r ∈ S, r ≤ key S := fun S _ r hr => Finset.le_sup (f := id) hr
  have hRW : ∀ S ∈ R, S ⊆ W := fun S hS =>
    Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_erase.1 hS).2).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := W.filter (fun q => admL admS pre q))]
  · refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hqW, hadm⟩ := Finset.mem_filter.1 hq
    symm
    refine Finset.sum_bij' (fun S' _ => insert q S') (fun S _ => S.erase q) ?_ ?_ ?_ ?_ ?_
    · intro S' hS'
      obtain ⟨hS'sub, hind, hch⟩ := by simpa [ret] using hS'
      have hlt : ∀ r ∈ S', r < q := fun r hr => ((mem_child adj).1 (hS'sub hr)).2.1
      have hqS' : q ∉ S' := fun h => lt_irrefl q (hlt q h)
      refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨Finset.insert_ne_empty _ _, ?_⟩, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_, ?_⟩
        · intro r hr
          rcases Finset.mem_insert.1 hr with rfl | hr
          · exact hqW
          · exact ((mem_child adj).1 (hS'sub hr)).1
        · intro p hp r hr hpr
          rw [Finset.mem_insert] at hp hr
          rcases hr with hrq | hr
          · subst hrq
            rcases hp with hpq | hp
            · exact absurd (hpq ▸ hpr) (lt_irrefl _)
            · exact ((mem_child adj).1 (hS'sub hp)).2.2
          · rcases hp with hpq | hp
            · subst hpq; exact absurd (hlt r hr) (not_lt.2 hpr.le)
            · exact hind p hp r hr hpr
        · intro r hr
          rcases Finset.mem_insert.1 hr with rfl | hr
          · have : (insert r S').filter (r < ·) = ∅ := by
              ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false]
              rintro ⟨rfl | hs, hlt'⟩
              · exact lt_irrefl _ hlt'
              · exact lt_asymm hlt' (hlt s hs)
            rw [this]; simpa [admL] using hadm
          · have hfil : (insert q S').filter (r < ·) = insert q (S'.filter (r < ·)) := by
              rw [Finset.filter_insert, if_pos (hlt r hr)]
            have hcard : (insert q (S'.filter (r < ·))).card = (S'.filter (r < ·)).card + 1 :=
              Finset.card_insert_of_notMem (fun h => hqS' (Finset.mem_filter.1 h).1)
            have h := hch r hr
            rw [hfil, hcard]
            simp only [List.length_append, List.length_singleton, List.toFinset_append,
              List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at h
            convert h using 2
            · omega
            · ext s; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      · show (insert q S').sup id = q
        apply le_antisymm
        · exact Finset.sup_le fun b hb => by
            rcases Finset.mem_insert.1 hb with rfl | hb
            · exact le_rfl
            · exact (hlt b hb).le
        · exact Finset.le_sup (f := id) (Finset.mem_insert_self _ _)
    · intro S hS
      obtain ⟨hSR, hkS⟩ := Finset.mem_filter.1 hS
      obtain ⟨hSne, hSret⟩ := Finset.mem_erase.1 hSR
      obtain ⟨hSsub, hind, hch⟩ := by simpa [ret] using hSret
      have hqS : q ∈ S := hkS ▸ hkey_mem S hSR
      have hle : ∀ r ∈ S, r ≤ q := fun r hr => hkS ▸ hkey_max S hSR r hr
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun r hr => ?_, ?_, ?_⟩
      · obtain ⟨hrq, hrS⟩ := Finset.mem_erase.1 hr
        exact (mem_child adj).2 ⟨hSsub hrS, lt_of_le_of_ne (hle r hrS) hrq,
          hind r hrS q hqS (lt_of_le_of_ne (hle r hrS) hrq)⟩
      · exact fun p hp r hr hpr => hind p (Finset.mem_of_mem_erase hp) r (Finset.mem_of_mem_erase hr) hpr
      · intro r hr
        obtain ⟨hrq, hrS⟩ := Finset.mem_erase.1 hr
        have hrlt : r < q := lt_of_le_of_ne (hle r hrS) hrq
        have h := hch r hrS
        have hfil : S.filter (r < ·) = insert q ((S.erase q).filter (r < ·)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hs, hrs⟩; by_cases hsq : s = q
            · exact Or.inl hsq
            · exact Or.inr ⟨⟨hsq, hs⟩, hrs⟩
          · rintro (rfl | ⟨⟨_, hs⟩, hrs⟩)
            · exact ⟨hqS, hrlt⟩
            · exact ⟨hs, hrs⟩
        have hcard : (insert q ((S.erase q).filter (r < ·))).card = ((S.erase q).filter (r < ·)).card + 1 :=
          Finset.card_insert_of_notMem (fun h => by simp at h)
        rw [hfil, hcard] at h
        simp only [List.length_append, List.length_singleton, List.toFinset_append,
          List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
        convert h using 2
        · omega
        · ext s; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    · intro S' hS'
      obtain ⟨hS'sub, -, -⟩ := by simpa [ret] using hS'
      have hqS' : q ∉ S' := fun h => lt_irrefl q ((mem_child adj).1 (hS'sub h)).2.1
      exact Finset.erase_insert hqS'
    · intro S hS
      obtain ⟨hSR, hkS⟩ := Finset.mem_filter.1 hS
      exact Finset.insert_erase (hkS ▸ hkey_mem S hSR)
    · intro S' _; rfl
  · intro S hS
    have hm := hkey_mem S hS
    refine Finset.mem_filter.2 ⟨hRW S hS hm, ?_⟩
    obtain ⟨-, -, hch⟩ := by simpa [ret] using (Finset.mem_erase.1 hS).2
    have h := hch (key S) hm
    have : S.filter (key S < ·) = ∅ := by
      ext s; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      exact fun hs => hkey_max S hS s hs
    rw [this] at h
    simpa [admL] using h

theorem mem_ret {pre : List ℕ} {W S : Finset ℕ} :
    S ∈ ret admS adj pre W ↔ S ⊆ W ∧ IndepA adj S ∧ ChainA admS pre S := by
  simp [ret]

/-- **Unrolling the tree**: the recursion is the sum over retained sets. -/
theorem unroll (g : ℕ → Finset ℕ → ℝ) :
    ∀ (n : ℕ) (pre : List ℕ) (W : Finset ℕ), W.card ≤ n →
      trec admS adj x g n pre W =
        ∑ S ∈ ret admS adj pre W, (∏ s ∈ S, x s) * g (pre.length + S.card) (avail adj W S) := by
  intro n
  induction n with
  | zero =>
    intro pre W hW
    have hW0 : W = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hW0
    rw [sum_ret_split]
    simp [trec, avail_empty]
  | succ n ih =>
    intro pre W hW
    rw [sum_ret_split]
    simp only [trec, Finset.prod_empty, one_mul, Finset.card_empty, add_zero, avail_empty]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqW := (Finset.mem_filter.1 hq).1
    rw [ih (pre ++ [q]) (child adj W q) (by have := card_child_lt (adj := adj) W hqW; omega),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' hS' => ?_
    obtain ⟨hsub, -, -⟩ := (mem_ret admS adj).1 hS'
    have hqS' : q ∉ S' := fun h => lt_irrefl q ((mem_child adj).1 (hsub h)).2.1
    rw [Finset.prod_insert hqS', Finset.card_insert_of_notMem hqS', avail_insert adj W S' q hsub]
    simp only [List.length_append, List.length_singleton]
    ring_nf

theorem wsum_eq_trec :
    ∀ (n : ℕ) (pre : List ℕ) (W : Finset ℕ),
      wsum x (admL admS) adj n pre W = trec admS adj x (fun k _ => (-1 : ℝ) ^ k) n pre W := by
  intro n
  induction n with
  | zero => intro pre W; rfl
  | succ n ih =>
    intro pre W
    simp only [wsum, trec]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by rw [ih]

theorem esum_eq_trec (par : ℕ) :
    ∀ (n : ℕ) (pre : List ℕ) (W : Finset ℕ), W.card ≤ n →
      esum x (admL admS) adj par n pre W =
        trec admS adj x (fun k W => if k % 2 = par then edgeSum x adj W else 0) n pre W := by
  intro n
  induction n with
  | zero =>
    intro pre W hW
    have hW0 : W = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hW0
    simp [esum, trec, edgeSum]
  | succ n ih =>
    intro pre W hW
    simp only [esum, trec]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [ih _ _ (by have := card_child_lt (adj := adj) W (Finset.mem_filter.1 hq).1; omega)]

end Unroll

/-! ### The gates: list form `GateOK` versus set form -/

section Gates

/-- The gate condition at a tested child `q` with prefix set `P`. -/
def gateP (β D₀ Ds xc : ℝ) (P : Finset ℕ) (q : ℕ) : Prop :=
  (∏ p ∈ P, (p : ℝ)) * (q : ℝ) ^ (β + 1) ≤ D₀ ∧
    ((q : ℝ) ≤ xc → (∏ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ xc), (p : ℝ)) * (q : ℝ) ^ (β + 1) ≤ Ds)

open Classical in
/-- Admissibility rule: untested depth, or the gate holds. -/
noncomputable def admG (β D₀ Ds xc : ℝ) (par : ℕ) (k : ℕ) (P : Finset ℕ) (q : ℕ) : Bool :=
  decide (k % 2 ≠ par ∨ gateP β D₀ Ds xc P q)

theorem sortDesc_pairwise_lt (S : Finset ℕ) : (sortDesc S).Pairwise (fun a b => b < a) := by
  have h1 : (sortDesc S).Pairwise (fun a b => b ≤ a) := Finset.pairwise_sort _ _
  have h2 : (sortDesc S).Nodup := Finset.sort_nodup _ _
  exact (h1.and h2).imp fun ⟨h, h'⟩ => lt_of_le_of_ne h (Ne.symm h')

theorem sortDesc_toFinset (S : Finset ℕ) : (sortDesc S).toFinset = S := Finset.sort_toFinset _ _

theorem mem_sortDesc {S : Finset ℕ} {a : ℕ} : a ∈ sortDesc S ↔ a ∈ S := Finset.mem_sort _

theorem sortDesc_length (S : Finset ℕ) : (sortDesc S).length = S.card := Finset.length_sort _

theorem sortDesc_get_lt (S : Finset ℕ) {i j : ℕ} (hi : i < (sortDesc S).length) (hj : j < (sortDesc S).length)
    (hij : i < j) : (sortDesc S)[j] < (sortDesc S)[i] :=
  List.pairwise_iff_getElem.1 (sortDesc_pairwise_lt S) i j hi hj hij

theorem take_toFinset (S : Finset ℕ) {m : ℕ} (hm : m < (sortDesc S).length) :
    ((sortDesc S).take m).toFinset = S.filter ((sortDesc S)[m] < ·) := by
  ext p
  simp only [List.mem_toFinset, Finset.mem_filter]
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi' : i < m := by simp [List.length_take] at hi; omega
    rw [List.getElem_take]
    exact ⟨mem_sortDesc.1 (List.getElem_mem _), sortDesc_get_lt S (by omega) hm hi'⟩
  · rintro ⟨hpS, hlt⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_sortDesc.2 hpS)
    have him : i < m := by
      by_contra h
      push_neg at h
      rcases h.lt_or_eq with h | h
      · exact lt_asymm hlt (sortDesc_get_lt S hm hi h)
      · subst h; exact lt_irrefl _ hlt
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [List.length_take]; omega, by rw [List.getElem_take]⟩

theorem take_nodup (S : Finset ℕ) (m : ℕ) : ((sortDesc S).take m).Nodup :=
  (Finset.sort_nodup _ _).sublist (List.take_sublist _ _)

theorem cast_prod_take (S : Finset ℕ) {m : ℕ} (hm : m < (sortDesc S).length) :
    ((((sortDesc S).take m).prod : ℕ) : ℝ) = ∏ p ∈ S.filter ((sortDesc S)[m] < ·), (p : ℝ) := by
  rw [← take_toFinset S hm, List.prod_toFinset _ (take_nodup S m), Nat.cast_list_prod]

theorem cast_prod_take_filter (S : Finset ℕ) {m : ℕ} (hm : m < (sortDesc S).length) (xc : ℝ) :
    (((((sortDesc S).take m).filter (fun y : ℕ => decide ((y : ℝ) ≤ xc))).prod : ℕ) : ℝ) =
      ∏ p ∈ (S.filter ((sortDesc S)[m] < ·)).filter (fun p : ℕ => (p : ℝ) ≤ xc), (p : ℝ) := by
  have hnd : (((sortDesc S).take m).filter (fun y : ℕ => decide ((y : ℝ) ≤ xc))).Nodup :=
    (take_nodup S m).filter _
  have hfs : (((sortDesc S).take m).filter (fun y : ℕ => decide ((y : ℝ) ≤ xc))).toFinset =
      (S.filter ((sortDesc S)[m] < ·)).filter (fun p : ℕ => (p : ℝ) ≤ xc) := by
    rw [List.toFinset_filter, take_toFinset S hm]
    ext p; simp
  rw [← hfs, List.prod_toFinset _ hnd, Nat.cast_list_prod]

theorem card_filter_get (S : Finset ℕ) {m : ℕ} (hm : m < (sortDesc S).length) :
    (S.filter ((sortDesc S)[m] < ·)).card = m := by
  rw [← take_toFinset S hm, List.toFinset_card_of_nodup (take_nodup S m), List.length_take]
  omega

/-- `GateOK` in set form. -/
theorem gateOK_iff (β D₀ Ds xc : ℝ) (par : ℕ) (S : Finset ℕ) :
    GateOK β D₀ Ds xc par S ↔
      ∀ q ∈ S, (S.filter (q < ·)).card % 2 = par → gateP β D₀ Ds xc (S.filter (q < ·)) q := by
  unfold GateOK
  constructor
  · intro h q hq hpar
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (mem_sortDesc.2 hq)
    have hc := card_filter_get S hm
    have hmS : m < S.card := by rw [← sortDesc_length]; exact hm
    obtain ⟨h1, h2⟩ := h m hmS (hc ▸ hpar)
    have hget : (sortDesc S).getD m 0 = (sortDesc S)[m] := by
      rw [List.getD_eq_getElem]
    rw [hget, cast_prod_take S hm] at h1
    refine ⟨h1, fun hx => ?_⟩
    have := h2 (by rw [hget]; exact hx)
    rw [hget, cast_prod_take_filter S hm] at this
    exact this
  · intro h m hmS hpar
    have hm : m < (sortDesc S).length := by rw [sortDesc_length]; exact hmS
    have hget : (sortDesc S).getD m 0 = (sortDesc S)[m] := by
      rw [List.getD_eq_getElem]
    have hqS : (sortDesc S)[m] ∈ S := mem_sortDesc.1 (List.getElem_mem _)
    obtain ⟨h1, h2⟩ := h _ hqS (by rw [card_filter_get S hm]; exact hpar)
    rw [hget, cast_prod_take S hm]
    refine ⟨h1, fun hx => ?_⟩
    rw [cast_prod_take_filter S hm]
    exact h2 hx

end Gates

/-! ### Level bounds from the gates -/

section Level

theorem filter_gt_min (S : Finset ℕ) (h : S.Nonempty) : S.filter (S.min' h < ·) = S.erase (S.min' h) := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hq, hlt⟩; exact ⟨ne_of_gt hlt, hq⟩
  · rintro ⟨hne, hq⟩; exact ⟨hq, lt_of_le_of_ne (Finset.min'_le S q hq) (Ne.symm hne)⟩

theorem filter_gt_min2 (S : Finset ℕ) (h : S.Nonempty) (h2 : (S.erase (S.min' h)).Nonempty) :
    S.filter ((S.erase (S.min' h)).min' h2 < ·) = (S.erase (S.min' h)).erase ((S.erase (S.min' h)).min' h2) := by
  set m := S.min' h
  set P := S.erase m
  set m2 := P.min' h2
  have hm2P : m2 ∈ P := Finset.min'_mem P h2
  have hmm2 : m < m2 := lt_of_le_of_ne (Finset.min'_le S m2 (Finset.mem_of_mem_erase hm2P))
    (Ne.symm (Finset.ne_of_mem_erase hm2P))
  ext q
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hq, hlt⟩
    exact ⟨ne_of_gt hlt, ne_of_gt (lt_trans hmm2 hlt), hq⟩
  · rintro ⟨hne2, hne, hq⟩
    exact ⟨hq, lt_of_le_of_ne (Finset.min'_le P q (Finset.mem_erase.2 ⟨hne, hq⟩)) (Ne.symm hne2)⟩

theorem rpow_eleven_ge {q : ℝ} (hq : 1 ≤ q) : q * q ≤ q ^ ((10 : ℝ) + 1) := by
  have h2 : q ^ (2 : ℝ) ≤ q ^ ((10 : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
  rw [show q * q = q ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
  exact h2

theorem self_le_rpow_eleven {q : ℝ} (hq : 1 ≤ q) : q ≤ q ^ ((10 : ℝ) + 1) := by
  have := rpow_eleven_ge hq
  nlinarith

/-- Total product of a gated set. -/
theorem prod_le_of_gates (par : ℕ) (hpar : par < 2) (D₀ X : ℝ) (hXD : X ≤ D₀) (hD : 1 ≤ D₀)
    (S : Finset ℕ) (h1 : ∀ q ∈ S, 1 ≤ (q : ℝ)) (hX : ∀ q ∈ S, (q : ℝ) ≤ X)
    (hch : ∀ q ∈ S, (S.filter (q < ·)).card % 2 = par →
      (∏ p ∈ S.filter (q < ·), (p : ℝ)) * (q : ℝ) ^ ((10 : ℝ) + 1) ≤ D₀) :
    ∏ q ∈ S, (q : ℝ) ≤ D₀ := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS; simpa using hD
  set m := S.min' hS
  have hmS : m ∈ S := Finset.min'_mem S hS
  have hsplit : ∏ q ∈ S, (q : ℝ) = (m : ℝ) * ∏ q ∈ S.erase m, (q : ℝ) := (Finset.mul_prod_erase S _ hmS).symm
  have hP0 : 0 ≤ ∏ q ∈ S.erase m, (q : ℝ) := Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
  by_cases ht : (S.filter (m < ·)).card % 2 = par
  · have h := hch m hmS ht
    rw [filter_gt_min S hS] at h
    rw [hsplit]
    have := self_le_rpow_eleven (h1 m hmS)
    nlinarith
  · rcases (S.erase m).eq_empty_or_nonempty with hP | hP
    · rw [hsplit, hP, Finset.prod_empty, mul_one]
      exact (hX m hmS).trans hXD
    · set m2 := (S.erase m).min' hP
      have hm2P : m2 ∈ S.erase m := Finset.min'_mem _ hP
      have hm2S : m2 ∈ S := Finset.mem_of_mem_erase hm2P
      have hmm2 : (m : ℝ) ≤ m2 := by exact_mod_cast Finset.min'_le S m2 hm2S
      have hcard : ((S.erase m).erase m2).card + 1 = (S.erase m).card := Finset.card_erase_add_one hm2P
      have ht2 : (S.filter (m2 < ·)).card % 2 = par := by
        rw [filter_gt_min2 S hS hP]
        rw [filter_gt_min S hS] at ht
        have hc : ((S.erase (S.min' hS)).erase ((S.erase (S.min' hS)).min' hP)).card + 1 =
            (S.erase (S.min' hS)).card := hcard
        omega
      have h := hch m2 hm2S ht2
      rw [filter_gt_min2 S hS hP] at h
      have hsplit2 : ∏ q ∈ S.erase m, (q : ℝ) = (m2 : ℝ) * ∏ q ∈ (S.erase m).erase m2, (q : ℝ) :=
        (Finset.mul_prod_erase _ _ hm2P).symm
      have hP20 : 0 ≤ ∏ q ∈ (S.erase m).erase m2, (q : ℝ) := Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
      have h11 := rpow_eleven_ge (h1 m2 hm2S)
      have hm1 := h1 m hmS
      rw [hsplit, hsplit2]
      calc (m : ℝ) * ((m2 : ℝ) * ∏ q ∈ (S.erase m).erase m2, (q : ℝ))
          ≤ (m2 : ℝ) * ((m2 : ℝ) * ∏ q ∈ (S.erase m).erase m2, (q : ℝ)) := by
            apply mul_le_mul_of_nonneg_right hmm2; positivity
        _ = ((m2 : ℝ) * m2) * ∏ q ∈ (S.erase m).erase m2, (q : ℝ) := by ring
        _ ≤ (m2 : ℝ) ^ ((10 : ℝ) + 1) * ∏ q ∈ (S.erase m).erase m2, (q : ℝ) :=
            mul_le_mul_of_nonneg_right h11 hP20
        _ ≤ D₀ := by linarith

/-- Small-prime product of a gated set. -/
theorem prod_small_le_of_gates (par : ℕ) (hpar : par < 2) (Ds xc : ℝ) (hxD : xc ≤ Ds) (hD : 1 ≤ Ds)
    (S : Finset ℕ) (h1 : ∀ q ∈ S, 1 ≤ (q : ℝ))
    (hch : ∀ q ∈ S, (S.filter (q < ·)).card % 2 = par → (q : ℝ) ≤ xc →
      (∏ p ∈ (S.filter (q < ·)).filter (fun p : ℕ => (p : ℝ) ≤ xc), (p : ℝ)) * (q : ℝ) ^ ((10 : ℝ) + 1) ≤ Ds) :
    ∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) ≤ xc), (q : ℝ) ≤ Ds := by
  rcases (S.filter (fun q : ℕ => (q : ℝ) ≤ xc)).eq_empty_or_nonempty with hT | hT
  · rw [hT, Finset.prod_empty]; exact hD
  have hS : S.Nonempty := hT.mono (Finset.filter_subset _ _)
  set m := S.min' hS
  have hmS : m ∈ S := Finset.min'_mem S hS
  obtain ⟨t, ht⟩ := hT
  have hm_small : (m : ℝ) ≤ xc :=
    le_trans (by exact_mod_cast Finset.min'_le S t (Finset.mem_filter.1 ht).1) (Finset.mem_filter.1 ht).2
  have hTsplit : S.filter (fun q : ℕ => (q : ℝ) ≤ xc) = insert m ((S.erase m).filter (fun q : ℕ => (q : ℝ) ≤ xc)) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hq, hqx⟩; by_cases hqm : q = m
      · exact Or.inl hqm
      · exact Or.inr ⟨⟨hqm, hq⟩, hqx⟩
    · rintro (rfl | ⟨⟨_, hq⟩, hqx⟩)
      · exact ⟨hmS, hm_small⟩
      · exact ⟨hq, hqx⟩
  have hmnot : m ∉ (S.erase m).filter (fun q : ℕ => (q : ℝ) ≤ xc) := by simp
  have hprod : ∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) ≤ xc), (q : ℝ) =
      (m : ℝ) * ∏ q ∈ (S.erase m).filter (fun q : ℕ => (q : ℝ) ≤ xc), (q : ℝ) := by
    rw [hTsplit, Finset.prod_insert hmnot]
  have hP0 : 0 ≤ ∏ q ∈ (S.erase m).filter (fun q : ℕ => (q : ℝ) ≤ xc), (q : ℝ) :=
    Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
  by_cases ht : (S.filter (m < ·)).card % 2 = par
  · have h := hch m hmS ht hm_small
    rw [filter_gt_min S hS] at h
    rw [hprod]
    have := self_le_rpow_eleven (h1 m hmS)
    nlinarith
  · rcases ((S.erase m).filter (fun q : ℕ => (q : ℝ) ≤ xc)).eq_empty_or_nonempty with hP | hP
    · rw [hprod, hP, Finset.prod_empty, mul_one]; exact hm_small.trans hxD
    · have hPne : (S.erase m).Nonempty := hP.mono (Finset.filter_subset _ _)
      set m2 := (S.erase m).min' hPne
      have hm2P : m2 ∈ S.erase m := Finset.min'_mem _ hPne
      have hm2S : m2 ∈ S := Finset.mem_of_mem_erase hm2P
      have hmm2 : (m : ℝ) ≤ m2 := by exact_mod_cast Finset.min'_le S m2 hm2S
      obtain ⟨u, hu⟩ := hP
      have hm2_small : (m2 : ℝ) ≤ xc :=
        le_trans (by exact_mod_cast Finset.min'_le (S.erase m) u (Finset.mem_filter.1 hu).1) (Finset.mem_filter.1 hu).2
      have hcard : ((S.erase m).erase m2).card + 1 = (S.erase m).card := Finset.card_erase_add_one hm2P
      have ht2 : (S.filter (m2 < ·)).card % 2 = par := by
        rw [filter_gt_min2 S hS hPne]
        rw [filter_gt_min S hS] at ht
        have hc : ((S.erase (S.min' hS)).erase ((S.erase (S.min' hS)).min' hPne)).card + 1 =
            (S.erase (S.min' hS)).card := hcard
        omega
      have h := hch m2 hm2S ht2 hm2_small
      rw [filter_gt_min2 S hS hPne] at h
      have hP2split : (S.erase m).filter (fun q : ℕ => (q : ℝ) ≤ xc) =
          insert m2 (((S.erase m).erase m2).filter (fun q : ℕ => (q : ℝ) ≤ xc)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hqm, hq⟩, hqx⟩; by_cases hq2 : q = m2
          · exact Or.inl hq2
          · exact Or.inr ⟨⟨hq2, hqm, hq⟩, hqx⟩
        · rintro (rfl | ⟨⟨_, hqm, hq⟩, hqx⟩)
          · exact ⟨Finset.mem_erase.1 hm2P, hm2_small⟩
          · exact ⟨⟨hqm, hq⟩, hqx⟩
      have hm2not : m2 ∉ ((S.erase m).erase m2).filter (fun q : ℕ => (q : ℝ) ≤ xc) := by simp
      have hP20 : 0 ≤ ∏ q ∈ ((S.erase m).erase m2).filter (fun q : ℕ => (q : ℝ) ≤ xc), (q : ℝ) :=
        Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
      have h11 := rpow_eleven_ge (h1 m2 hm2S)
      rw [hprod, hP2split, Finset.prod_insert hm2not]
      calc (m : ℝ) * ((m2 : ℝ) * ∏ q ∈ ((S.erase m).erase m2).filter (fun q : ℕ => (q : ℝ) ≤ xc), (q : ℝ))
          ≤ (m2 : ℝ) * ((m2 : ℝ) * ∏ q ∈ ((S.erase m).erase m2).filter (fun q : ℕ => (q : ℝ) ≤ xc), (q : ℝ)) := by
            apply mul_le_mul_of_nonneg_right hmm2; positivity
        _ = ((m2 : ℝ) * m2) * ∏ q ∈ ((S.erase m).erase m2).filter (fun q : ℕ => (q : ℝ) ≤ xc), (q : ℝ) := by ring
        _ ≤ (m2 : ℝ) ^ ((10 : ℝ) + 1) * ∏ q ∈ ((S.erase m).erase m2).filter (fun q : ℕ => (q : ℝ) ≤ xc), (q : ℝ) :=
            mul_le_mul_of_nonneg_right h11 hP20
        _ ≤ Ds := by linarith

end Level

/-! ### The weights -/

section Main

open Classical

/-- The graph as a Boolean relation. -/
noncomputable def adjE (H : ℕ) : ℕ → ℕ → Bool := fun p q => decide (Edge H p q)

/-- Good middle primes. -/
noncomputable def Qg (H : ℕ) (Q : Finset ℕ) : Finset ℕ := Q.filter (IsGood H)

/-- The admissibility rule with the paper's gates. -/
noncomputable def admP (a η ω : ℝ) (H : ℕ) (par : ℕ) : ℕ → Finset ℕ → ℕ → Bool :=
  admG 10 ((H : ℝ) ^ (a / 2)) ((H : ℝ) ^ (η / 8)) ((H : ℝ) ^ ω) par

/-- Independent supports at parity `par`. -/
noncomputable def Ind (a η ω : ℝ) (H : ℕ) (Q : Finset ℕ) (par : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => IndSupp H Q S ∧ Gates a η ω H par S)

/-- Correction triples `(S, (q, p))`: `S` independent at the correcting parity, `p < q` an available edge. -/
noncomputable def triples (a η ω : ℝ) (H : ℕ) (Q : Finset ℕ) (par : ℕ) : Finset (Σ _ : Finset ℕ, ℕ × ℕ) :=
  ((Ind a η ω H Q par).filter (fun S => S.card % 2 = par)).sigma
    (fun S => ((avail (adjE H) (Qg H Q) S) ×ˢ (avail (adjE H) (Qg H Q) S)).filter
      (fun qp => qp.2 < qp.1 ∧ adjE H qp.2 qp.1 = true))

/-- The support of a correction triple. -/
def corrMap (t : Σ _ : Finset ℕ, ℕ × ℕ) : Finset ℕ := insert t.2.2 (insert t.2.1 t.1)

/-- Correction supports. -/
noncomputable def Corr (a η ω : ℝ) (H : ℕ) (Q : Finset ℕ) (par : ℕ) : Finset (Finset ℕ) :=
  (triples a η ω H Q par).image corrMap

/-- Bad singletons. -/
noncomputable def Bad (H : ℕ) (Q : Finset ℕ) : Finset (Finset ℕ) :=
  (Q.filter (fun q => ¬ IsGood H q)).image (fun q => ({q} : Finset ℕ))

theorem edge_symm {H p q : ℕ} (h : Edge H p q) : Edge H q p :=
  ⟨Ne.symm h.1, fun hd => h.2 hd.symm⟩

theorem indepA_iff (H : ℕ) (S : Finset ℕ) : IndepA (adjE H) S ↔ Indep H S := by
  constructor
  · intro h p hp q hq he
    rcases lt_trichotomy p q with hpq | hpq | hpq
    · have := h p hp q hq hpq; simp [adjE, he] at this
    · exact he.1 hpq
    · have := h q hq p hp hpq; simp [adjE, edge_symm he] at this
  · intro h p hp q hq _
    simp [adjE, h p hp q hq]

theorem ret_eq (a η ω : ℝ) (H : ℕ) (Q : Finset ℕ) (par : ℕ) :
    ret (admP a η ω H par) (adjE H) [] (Qg H Q) = Ind a η ω H Q par := by
  ext S
  rw [mem_ret, Ind, Finset.mem_filter, Finset.mem_powerset]
  unfold IndSupp Gates Qg
  rw [indepA_iff, gateOK_iff]
  simp only [ChainA, admP, admG, List.length_nil, zero_add, List.toFinset_nil, Finset.empty_union,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hsub, hind, hch⟩
    have hQ : S ⊆ Q := fun q hq => (Finset.mem_filter.1 (hsub hq)).1
    refine ⟨hQ, ⟨hQ, fun q hq => (Finset.mem_filter.1 (hsub hq)).2, hind⟩, fun q hq hpar => ?_⟩
    rcases hch q hq with h | h
    · exact absurd hpar h
    · exact h
  · rintro ⟨hQ, ⟨-, hgood, hind⟩, hg⟩
    refine ⟨fun q hq => Finset.mem_filter.2 ⟨hQ hq, hgood q hq⟩, hind, fun q hq => ?_⟩
    by_cases hpar : (S.filter (q < ·)).card % 2 = par
    · exact Or.inr (hg q hq hpar)
    · exact Or.inl hpar

theorem mem_avail {H : ℕ} {W S : Finset ℕ} {r : ℕ} :
    r ∈ avail (adjE H) W S ↔ r ∈ W ∧ (∀ s ∈ S, r < s) ∧ ∀ s ∈ S, ¬ Edge H r s := by
  simp [avail, adjE]

theorem mem_triples {a η ω : ℝ} {H : ℕ} {Q : Finset ℕ} {par : ℕ} {t : Σ _ : Finset ℕ, ℕ × ℕ} :
    t ∈ triples a η ω H Q par ↔ (t.1 ∈ Ind a η ω H Q par ∧ t.1.card % 2 = par) ∧
      (t.2.1 ∈ avail (adjE H) (Qg H Q) t.1 ∧ t.2.2 ∈ avail (adjE H) (Qg H Q) t.1) ∧
      t.2.2 < t.2.1 ∧ Edge H t.2.2 t.2.1 := by
  simp [triples, Finset.mem_sigma, adjE]

theorem corrMap_inj (a η ω : ℝ) (H : ℕ) (Q : Finset ℕ) (par : ℕ) :
    Set.InjOn corrMap (triples a η ω H Q par : Set (Σ _ : Finset ℕ, ℕ × ℕ)) := by
  -- the two smallest elements and the rest are determined by the support
  have key : ∀ t ∈ triples a η ω H Q par,
      ∀ r ∈ corrMap t, t.2.2 ≤ r ∧ (r ≠ t.2.2 → t.2.1 ≤ r) := by
    intro t ht r hr
    obtain ⟨-, ⟨hq, hp⟩, hpq, -⟩ := mem_triples.1 ht
    have hqS := (mem_avail.1 hq).2.1
    have hpS := (mem_avail.1 hp).2.1
    simp only [corrMap, Finset.mem_insert] at hr
    rcases hr with rfl | rfl | hr
    · exact ⟨le_rfl, fun h => absurd rfl h⟩
    · exact ⟨hpq.le, fun _ => le_rfl⟩
    · exact ⟨(hpS r hr).le, fun _ => (hqS r hr).le⟩
  intro t ht t' ht' heq
  rcases t with ⟨S, q, p⟩
  rcases t' with ⟨S', q', p'⟩
  simp only [Finset.mem_coe] at ht ht'
  have k := key _ ht
  have k' := key _ ht'
  simp only [corrMap] at heq k k'
  obtain ⟨-, ⟨hq, hp⟩, hpq, -⟩ := mem_triples.1 ht
  obtain ⟨-, ⟨hq', hp'⟩, hpq', -⟩ := mem_triples.1 ht'
  simp only at hq hp hpq hq' hp' hpq'
  have hpT' : p ∈ insert p' (insert q' S') := heq ▸ Finset.mem_insert_self _ _
  have hp'T : p' ∈ insert p (insert q S) := heq.symm ▸ Finset.mem_insert_self _ _
  have hpp : p = p' := le_antisymm (k p' hp'T).1 (k' p hpT').1
  subst hpp
  have hqT' : q ∈ insert p (insert q' S') := heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hq'T : q' ∈ insert p (insert q S) := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hqq : q = q' := le_antisymm ((k q' hq'T).2 (ne_of_gt hpq')) ((k' q hqT').2 (ne_of_gt hpq))
  subst hqq
  have hpS : p ∉ S := fun h => lt_irrefl p ((mem_avail.1 hp).2.1 p h)
  have hqS : q ∉ S := fun h => lt_irrefl q ((mem_avail.1 hq).2.1 q h)
  have hpS' : p ∉ S' := fun h => lt_irrefl p ((mem_avail.1 hp').2.1 p h)
  have hqS' : q ∉ S' := fun h => lt_irrefl q ((mem_avail.1 hq').2.1 q h)
  have hSS : S = S' := by
    have h1 : ((insert p (insert q S)).erase p).erase q = ((insert p (insert q S')).erase p).erase q := by
      rw [heq]
    rwa [Finset.erase_insert (by simp [hpS, ne_of_lt hpq]), Finset.erase_insert hqS,
      Finset.erase_insert (by simp [hpS', ne_of_lt hpq]), Finset.erase_insert hqS'] at h1
  subst hSS
  rfl

theorem sum_corr (x : ℕ → ℝ) (a η ω : ℝ) (H : ℕ) (Q : Finset ℕ) (par : ℕ) :
    ∑ T ∈ Corr a η ω H Q par, ∏ s ∈ T, x s =
      ∑ S ∈ Ind a η ω H Q par, (∏ s ∈ S, x s) *
        (if S.card % 2 = par then edgeSum x (adjE H) (avail (adjE H) (Qg H Q) S) else 0) := by
  rw [Corr, Finset.sum_image (fun t ht t' ht' h => corrMap_inj a η ω H Q par ht ht' h), triples,
    Finset.sum_sigma]
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [edgeSum, Finset.mul_sum, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.filter_filter, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  dsimp only
  by_cases hc : p < q ∧ adjE H p q = true
  · rw [if_pos hc, if_pos hc]
    have hqS : q ∉ S := fun h => lt_irrefl q ((mem_avail.1 hq).2.1 q h)
    have hpS : p ∉ insert q S := by
      rw [Finset.mem_insert, not_or]
      exact ⟨ne_of_lt hc.1, fun h => lt_irrefl p ((mem_avail.1 hp).2.1 p h)⟩
    simp only [corrMap]
    rw [Finset.prod_insert hpS, Finset.prod_insert hqS]
    ring
  · rw [if_neg hc, if_neg hc]

theorem not_indep_of_corr {a η ω : ℝ} {H : ℕ} {Q : Finset ℕ} {par : ℕ} {T : Finset ℕ}
    (hT : T ∈ Corr a η ω H Q par) : ¬ Indep H T := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hT
  obtain ⟨-, -, -, he⟩ := mem_triples.1 ht
  intro hind
  exact hind t.2.2 (Finset.mem_insert_self _ _) t.2.1
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) he

theorem indep_of_ind {a η ω : ℝ} {H : ℕ} {Q : Finset ℕ} {par : ℕ} {S : Finset ℕ}
    (hS : S ∈ Ind a η ω H Q par) : IndSupp H Q S ∧ Gates a η ω H par S :=
  (Finset.mem_filter.1 hS).2

theorem indep_singleton (H q : ℕ) : Indep H {q} := by
  intro p hp r hr he
  rw [Finset.mem_singleton] at hp hr
  exact he.1 (hp.trans hr.symm)

/-- The upper weight. -/
noncomputable def wP (a η ω : ℝ) (H : ℕ) (Q : Finset ℕ) : SieveWeight :=
  ⟨Ind a η ω H Q 0 ∪ Corr a η ω H Q 0, fun S => if Indep H S then (-1) ^ S.card else 1⟩

/-- The lower weight. -/
noncomputable def wM (a η ω : ℝ) (H : ℕ) (Q : Finset ℕ) : SieveWeight :=
  ⟨Ind a η ω H Q 1 ∪ Corr a η ω H Q 1 ∪ Bad H Q, fun S => if Indep H S then (-1) ^ S.card else -1⟩

theorem disj_ind_corr (a η ω : ℝ) (H : ℕ) (Q : Finset ℕ) (par : ℕ) :
    Disjoint (Ind a η ω H Q par) (Corr a η ω H Q par) := by
  rw [Finset.disjoint_left]
  intro S hS hS'
  exact not_indep_of_corr hS' (indep_of_ind hS).1.2.2

theorem eval_wP {K : ℕ} (a η ω : ℝ) (H : ℕ) (Q : Finset ℕ) (t : ℕ → ℕ) (y : Fin K → ℕ) :
    (wP a η ω H Q).eval t y = ∑ S ∈ Ind a η ω H Q 0, (-1) ^ S.card * xS S t y +
      ∑ T ∈ Corr a η ω H Q 0, xS T t y := by
  unfold SieveWeight.eval wP
  simp only
  rw [Finset.sum_union (disj_ind_corr a η ω H Q 0)]
  congr 1
  · exact Finset.sum_congr rfl fun S hS => by rw [if_pos (indep_of_ind hS).1.2.2]
  · exact Finset.sum_congr rfl fun T hT => by rw [if_neg (not_indep_of_corr hT), one_mul]

theorem eval_wM {K : ℕ} (a η ω : ℝ) (H : ℕ) (Q : Finset ℕ) (t : ℕ → ℕ) (y : Fin K → ℕ) :
    (wM a η ω H Q).eval t y = ∑ S ∈ Ind a η ω H Q 1, (-1) ^ S.card * xS S t y -
      ∑ T ∈ Corr a η ω H Q 1, xS T t y - ∑ q ∈ Q.filter (fun q => ¬ IsGood H q), hitI q t y := by
  unfold SieveWeight.eval wM
  simp only
  have hdisj : Disjoint (Ind a η ω H Q 1 ∪ Corr a η ω H Q 1) (Bad H Q) := by
    rw [Finset.disjoint_left]
    intro S hS hB
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hB
    rcases Finset.mem_union.1 hS with h | h
    · exact (Finset.mem_filter.1 hq).2 ((indep_of_ind h).1.2.1 q (Finset.mem_singleton_self q))
    · obtain ⟨t, ht, heq⟩ := Finset.mem_image.1 h
      obtain ⟨-, -, hlt, -⟩ := mem_triples.1 ht
      have h2 : (corrMap t).card = 1 := by rw [heq]; rfl
      have h3 : t.2.2 ∈ corrMap t := Finset.mem_insert_self _ _
      have h4 : t.2.1 ∈ corrMap t := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h2
      rw [hu, Finset.mem_singleton] at h3 h4
      exact absurd (h3.trans h4.symm) (ne_of_lt hlt)
  rw [Finset.sum_union hdisj, Finset.sum_union (disj_ind_corr a η ω H Q 1)]
  have hbad : ∑ S ∈ Bad H Q, (if Indep H S then (-1 : ℝ) ^ S.card else -1) * xS S t y =
      -∑ q ∈ Q.filter (fun q => ¬ IsGood H q), hitI q t y := by
    rw [Bad, Finset.sum_image (fun q _ q' _ h => Finset.singleton_injective h), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [if_pos (indep_singleton H q)]
    simp [xS]
  rw [hbad]
  have h1 : ∑ S ∈ Ind a η ω H Q 1, (if Indep H S then (-1 : ℝ) ^ S.card else -1) * xS S t y =
      ∑ S ∈ Ind a η ω H Q 1, (-1) ^ S.card * xS S t y :=
    Finset.sum_congr rfl fun S hS => by rw [if_pos (indep_of_ind hS).1.2.2]
  have h2 : ∑ T ∈ Corr a η ω H Q 1, (if Indep H T then (-1 : ℝ) ^ T.card else -1) * xS T t y =
      -∑ T ∈ Corr a η ω H Q 1, xS T t y := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun T hT => by rw [if_neg (not_indep_of_corr hT)]; ring
  rw [h1, h2]; ring

theorem hit01 {K : ℕ} (q : ℕ) (t : ℕ → ℕ) (y : Fin K → ℕ) : 0 ≤ hitI q t y ∧ hitI q t y ≤ 1 := by
  unfold hitI; split_ifs <;> norm_num

theorem wsum_root (x : ℕ → ℝ) (a η ω : ℝ) (H : ℕ) (Q : Finset ℕ) (par : ℕ) :
    wsum x (admL (admP a η ω H par)) (adjE H) (Qg H Q).card [] (Qg H Q) =
      ∑ S ∈ Ind a η ω H Q par, (-1) ^ S.card * ∏ s ∈ S, x s := by
  rw [wsum_eq_trec, unroll _ _ _ _ _ _ _ le_rfl, ret_eq]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [List.length_nil, zero_add]; ring

theorem esum_root (x : ℕ → ℝ) (a η ω : ℝ) (H : ℕ) (Q : Finset ℕ) (par : ℕ) :
    esum x (admL (admP a η ω H par)) (adjE H) par (Qg H Q).card [] (Qg H Q) =
      ∑ T ∈ Corr a η ω H Q par, ∏ s ∈ T, x s := by
  rw [esum_eq_trec _ _ _ par _ _ _ le_rfl, unroll _ _ _ _ _ _ _ le_rfl, ret_eq, sum_corr]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [List.length_nil, zero_add]

theorem F_split (x : ℕ → ℝ) (H : ℕ) (Q : Finset ℕ) :
    F x Q = F x (Qg H Q) * F x (Q.filter (fun q => ¬ IsGood H q)) := by
  unfold F Qg
  rw [Finset.prod_filter_mul_prod_filter_not]

theorem avoid_le_wP {K : ℕ} (a η ω : ℝ) (H : ℕ) (Q : Finset ℕ) (t : ℕ → ℕ) (y : Fin K → ℕ) :
    avoidI Q t y ≤ (wP a η ω H Q).eval t y := by
  set x : ℕ → ℝ := fun q => hitI q t y
  have hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1 := fun q => hit01 q t y
  have h1 : avoidI Q t y ≤ F x (Qg H Q) := by
    have e : avoidI Q t y = F x Q := rfl
    rw [e, F_split x H Q]
    have := F_nonneg hx (Qg H Q)
    have := F_le_one hx (Q.filter (fun q => ¬ IsGood H q))
    have := F_nonneg hx (Q.filter (fun q => ¬ IsGood H q))
    nlinarith
  have hodd : ∀ pre q, admL (admP a η ω H 0) pre q = false → Odd (pre.length + 1) := by
    intro pre q h
    simp only [admL, admP, admG, decide_eq_false_iff_not, not_or, not_not] at h
    exact Nat.odd_iff.2 (by omega)
  have h2 := upper_bracket (adm := admL (admP a η ω H 0)) (adj := adjE H) hx hodd (Qg H Q)
  rw [wsum_root, esum_root] at h2
  rw [eval_wP]
  exact h1.trans h2

theorem wM_le_avoid {K : ℕ} (a η ω : ℝ) (H : ℕ) (Q : Finset ℕ) (t : ℕ → ℕ) (y : Fin K → ℕ) :
    (wM a η ω H Q).eval t y ≤ avoidI Q t y := by
  set x : ℕ → ℝ := fun q => hitI q t y
  have hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1 := fun q => hit01 q t y
  have heven : ∀ pre q, admL (admP a η ω H 1) pre q = false → Even (pre.length + 1) := by
    intro pre q h
    simp only [admL, admP, admG, decide_eq_false_iff_not, not_or, not_not] at h
    exact Nat.even_iff.2 (by omega)
  have h2 := lower_bracket (adm := admL (admP a η ω H 1)) (adj := adjE H) hx heven (Qg H Q)
  rw [wsum_root, esum_root] at h2
  rw [eval_wM]
  have e : avoidI Q t y = F x Q := rfl
  rw [e, F_split x H Q]
  have hb := one_sub_F_le hx (Q.filter (fun q => ¬ IsGood H q))
  have hg0 := F_nonneg hx (Qg H Q)
  have hg1 := F_le_one hx (Qg H Q)
  have hs0 : 0 ≤ ∑ q ∈ Q.filter (fun q => ¬ IsGood H q), x q := Finset.sum_nonneg fun q _ => (hx q).1
  have hS : ∑ S ∈ Ind a η ω H Q 1, (-1) ^ S.card * xS S t y - ∑ T ∈ Corr a η ω H Q 1, xS T t y ≤
      F x (Qg H Q) := h2
  have hb' : F x (Qg H Q) - ∑ q ∈ Q.filter (fun q => ¬ IsGood H q), x q ≤
      F x (Qg H Q) * F x (Q.filter (fun q => ¬ IsGood H q)) := by nlinarith
  calc ∑ S ∈ Ind a η ω H Q 1, (-1) ^ S.card * xS S t y - ∑ T ∈ Corr a η ω H Q 1, xS T t y -
        ∑ q ∈ Q.filter (fun q => ¬ IsGood H q), hitI q t y
      ≤ F x (Qg H Q) - ∑ q ∈ Q.filter (fun q => ¬ IsGood H q), x q := by
        have : ∑ q ∈ Q.filter (fun q => ¬ IsGood H q), hitI q t y =
            ∑ q ∈ Q.filter (fun q => ¬ IsGood H q), x q := rfl
        linarith
    _ ≤ _ := hb'

end Main

/-! ### Supports: level and type -/

section Supports

open Classical

variable {c' a b η ω : ℝ} {H : ℕ} {Q : Finset ℕ}

theorem mid_le_X (hb : 0 < b) (hH : 1 ≤ (H : ℝ)) {q : ℕ} (hq : IsMid c' η b H q) :
    (q : ℝ) ≤ (H : ℝ) ^ (η * b) := by
  obtain ⟨-, -, -, hlt, hqb⟩ := hq
  calc (q : ℝ) ≤ (ord2 q : ℝ) ^ b := hqb.le
    _ ≤ ((H : ℝ) ^ η) ^ b := Real.rpow_le_rpow (Nat.cast_nonneg _) hlt.le hb.le
    _ = (H : ℝ) ^ (η * b) := by rw [← Real.rpow_mul (by linarith)]

theorem one_le_mid {q : ℕ} (hq : IsMid c' η b H q) : 1 ≤ (q : ℝ) := by
  exact_mod_cast hq.1.one_lt.le

/-- Numerical facts about the scales. -/
structure Scales (a b η ω : ℝ) (H : ℕ) : Prop where
  hH : 1 ≤ (H : ℝ)
  hb : 0 < b
  hXD : (H : ℝ) ^ (η * b) ≤ (H : ℝ) ^ (a / 2)
  hD0 : 1 ≤ (H : ℝ) ^ (a / 2)
  hxD : (H : ℝ) ^ ω ≤ (H : ℝ) ^ (η / 8)
  hDs : 1 ≤ (H : ℝ) ^ (η / 8)
  hx1 : 1 ≤ (H : ℝ) ^ ω
  hDa : (H : ℝ) ^ (a / 2) ≤ (H : ℝ) ^ a
  hDsη : (H : ℝ) ^ (η / 8) ≤ (H : ℝ) ^ (η / 4)
  hcorr : (H : ℝ) ^ (η * b) * ((H : ℝ) ^ (η * b) * (H : ℝ) ^ (a / 2)) ≤ (H : ℝ) ^ a
  hcorrs : (H : ℝ) ^ ω * ((H : ℝ) ^ ω * (H : ℝ) ^ (η / 8)) ≤ (H : ℝ) ^ (η / 4)

theorem scales (ha : 0 < a) (hb : 2 < b) (hη : 0 < η) (hηab : η < a / (4 * b)) (hω : 0 < ω)
    (hωη : ω < η / 32) (hH : 1 ≤ (H : ℝ)) : Scales a b η ω H := by
  have hb0 : 0 < b := by linarith
  have hH0 : 0 < (H : ℝ) := by linarith
  have hηb : η * b < a / 4 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * b)).1 hηab
    linarith
  refine ⟨hH, hb0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  · exact Real.one_le_rpow hH (by positivity)
  · exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  · exact Real.one_le_rpow hH (by positivity)
  · exact Real.one_le_rpow hH hω.le
  · exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  · rw [← Real.rpow_add hH0, ← Real.rpow_add hH0]
    exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  · rw [← Real.rpow_add hH0, ← Real.rpow_add hH0]
    exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)

theorem ind_bounds (sc : Scales a b η ω H) (hQ : ∀ q ∈ Q, IsMid c' η b H q) {par : ℕ} (hpar : par < 2)
    {S : Finset ℕ} (hS : S ∈ Ind a η ω H Q par) :
    (∏ q ∈ S, (q : ℝ)) ≤ (H : ℝ) ^ (a / 2) ∧
      (∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) ≤ (H : ℝ) ^ ω), (q : ℝ)) ≤ (H : ℝ) ^ (η / 8) := by
  obtain ⟨⟨hSQ, -, -⟩, hg⟩ := indep_of_ind hS
  unfold Gates at hg
  rw [gateOK_iff] at hg
  have h1 : ∀ q ∈ S, 1 ≤ (q : ℝ) := fun q hq => one_le_mid (hQ q (hSQ hq))
  constructor
  · exact prod_le_of_gates par hpar _ _ sc.hXD sc.hD0 S h1
      (fun q hq => mid_le_X sc.hb sc.hH (hQ q (hSQ hq))) (fun q hq hp => (hg q hq hp).1)
  · exact prod_small_le_of_gates par hpar _ _ sc.hxD sc.hDs S h1 (fun q hq hp hx => (hg q hq hp).2 hx)

theorem level_ind (sc : Scales a b η ω H) (hQ : ∀ q ∈ Q, IsMid c' η b H q) {par : ℕ} (hpar : par < 2)
    {S : Finset ℕ} (hS : S ∈ Ind a η ω H Q par) : LevelOK a η ω H S := by
  obtain ⟨h1, h2⟩ := ind_bounds sc hQ hpar hS
  exact ⟨h1.trans sc.hDa, h2.trans sc.hDsη⟩

theorem prod_filter_insert_le {P : ℕ → Prop} [DecidablePred P] {S : Finset ℕ} {p : ℕ} (hp : p ∉ S)
    {B : ℝ} (hB : 1 ≤ B) (hpB : P p → (p : ℝ) ≤ B) :
    ∏ q ∈ (insert p S).filter P, (q : ℝ) ≤ B * ∏ q ∈ S.filter P, (q : ℝ) := by
  have h0 : 0 ≤ ∏ q ∈ S.filter P, (q : ℝ) := Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert (fun hm => hp (Finset.mem_filter.1 hm).1)]
    exact mul_le_mul_of_nonneg_right (hpB h) h0
  · nlinarith

theorem level_corr (sc : Scales a b η ω H) (hQ : ∀ q ∈ Q, IsMid c' η b H q) {par : ℕ} (hpar : par < 2)
    {T : Finset ℕ} (hT : T ∈ Corr a η ω H Q par) : LevelOK a η ω H T ∧ T ⊆ Q ∧ CorrSupp H Q T := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hT
  obtain ⟨⟨hS, -⟩, ⟨hq, hp⟩, hlt, he⟩ := mem_triples.1 ht
  obtain ⟨hqW, hqS, hqE⟩ := mem_avail.1 hq
  obtain ⟨hpW, hpS, hpE⟩ := mem_avail.1 hp
  have hqQ : t.2.1 ∈ Q := (Finset.mem_filter.1 hqW).1
  have hpQ : t.2.2 ∈ Q := (Finset.mem_filter.1 hpW).1
  have hqnS : t.2.1 ∉ t.1 := fun h => lt_irrefl _ (hqS _ h)
  have hpnS : t.2.2 ∉ insert t.2.1 t.1 := by
    rw [Finset.mem_insert, not_or]; exact ⟨ne_of_lt hlt, fun h => lt_irrefl _ (hpS _ h)⟩
  obtain ⟨⟨hSQ, hSgood, hSind⟩, -⟩ := indep_of_ind hS
  obtain ⟨b1, b2⟩ := ind_bounds sc hQ hpar hS
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [corrMap]
    rw [Finset.prod_insert hpnS, Finset.prod_insert hqnS]
    have hp' := mid_le_X sc.hb sc.hH (hQ _ hpQ)
    have hq' := mid_le_X sc.hb sc.hH (hQ _ hqQ)
    have h0 : 0 ≤ ∏ q ∈ t.1, (q : ℝ) := Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
    calc (t.2.2 : ℝ) * ((t.2.1 : ℝ) * ∏ q ∈ t.1, (q : ℝ))
        ≤ (H : ℝ) ^ (η * b) * ((H : ℝ) ^ (η * b) * (H : ℝ) ^ (a / 2)) := by
          apply mul_le_mul hp' _ (by positivity) (by positivity)
          exact mul_le_mul hq' b1 h0 (by positivity)
      _ ≤ _ := sc.hcorr
  · simp only [corrMap]
    have h1 := prod_filter_insert_le (P := fun q : ℕ => (q : ℝ) ≤ (H : ℝ) ^ ω) hpnS sc.hx1 id
    have h2 := prod_filter_insert_le (P := fun q : ℕ => (q : ℝ) ≤ (H : ℝ) ^ ω) hqnS sc.hx1 id
    have h0 : 0 ≤ ∏ q ∈ t.1.filter (fun q : ℕ => (q : ℝ) ≤ (H : ℝ) ^ ω), (q : ℝ) :=
      Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
    have hx0 : 0 ≤ (H : ℝ) ^ ω := by linarith [sc.hx1]
    calc _ ≤ (H : ℝ) ^ ω * ∏ q ∈ (insert t.2.1 t.1).filter (fun q : ℕ => (q : ℝ) ≤ (H : ℝ) ^ ω), (q : ℝ) := h1
      _ ≤ (H : ℝ) ^ ω * ((H : ℝ) ^ ω * ∏ q ∈ t.1.filter (fun q : ℕ => (q : ℝ) ≤ (H : ℝ) ^ ω), (q : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hx0
      _ ≤ (H : ℝ) ^ ω * ((H : ℝ) ^ ω * (H : ℝ) ^ (η / 8)) := by
          apply mul_le_mul_of_nonneg_left _ hx0
          exact mul_le_mul_of_nonneg_left b2 hx0
      _ ≤ _ := sc.hcorrs
  · intro r hr
    simp only [corrMap, Finset.mem_insert] at hr
    rcases hr with rfl | rfl | hr
    · exact hpQ
    · exact hqQ
    · exact hSQ hr
  · exact ⟨t.1, t.2.2, t.2.1, ⟨hSQ, hSgood, hSind⟩, hpQ, hqQ, (Finset.mem_filter.1 hpW).2,
      (Finset.mem_filter.1 hqW).2, fun h => lt_irrefl _ (hpS _ h), hqnS, he,
      fun r hr => ⟨hpE r hr, hqE r hr⟩, rfl⟩

theorem level_bad (sc : Scales a b η ω H) (hQ : ∀ q ∈ Q, IsMid c' η b H q) {T : Finset ℕ}
    (hT : T ∈ Bad H Q) : LevelOK a η ω H T ∧ T ⊆ Q ∧ BadSupp H Q T := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hT
  obtain ⟨hqQ, hqg⟩ := Finset.mem_filter.1 hq
  refine ⟨⟨?_, ?_⟩, Finset.singleton_subset_iff.2 hqQ, ⟨q, hqQ, hqg, rfl⟩⟩
  · rw [Finset.prod_singleton]
    exact (mid_le_X sc.hb sc.hH (hQ q hqQ)).trans (sc.hXD.trans sc.hDa)
  · rw [Finset.filter_singleton]
    split_ifs with h
    · rw [Finset.prod_singleton]; exact h.trans (sc.hxD.trans sc.hDsη)
    · rw [Finset.prod_empty]; exact sc.hDs.trans sc.hDsη

end Supports

open Classical in
/-- **`PrunedTree`** (E3's statement, verbatim). -/
theorem prunedTree : PrunedTree := by
  intro c' a b η ω _ _ ha _ hb hη hηab hω hωη
  refine ⟨1, fun H hH Q hQ => ⟨wM a η ω H Q, wP a η ω H Q, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have sc := scales ha hb hη hηab hω hωη (H := H) (by exact_mod_cast hH)
    intro w hw S hS
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
    have hcoef : ∀ (c : ℝ), |c| ≤ 1 → |(if Indep H S then (-1 : ℝ) ^ S.card else c)| ≤ 1 := by
      intro c hc; split_ifs
      · rw [abs_pow, abs_neg, abs_one, one_pow]
      · exact hc
    rcases hw with rfl | rfl
    · simp only [wM, Finset.mem_union] at hS ⊢
      refine ?_
      rcases hS with (hI | hC) | hB
      · exact ⟨(Finset.mem_powerset.1 (Finset.mem_filter.1 hI).1), level_ind sc hQ (by norm_num) hI,
          hcoef _ (by norm_num), Or.inl (indep_of_ind hI).1⟩
      · obtain ⟨hl, hsub, hc⟩ := level_corr sc hQ (by norm_num) hC
        exact ⟨hsub, hl, hcoef _ (by norm_num), Or.inr (Or.inl hc)⟩
      · obtain ⟨hl, hsub, hc⟩ := level_bad sc hQ hB
        exact ⟨hsub, hl, hcoef _ (by norm_num), Or.inr (Or.inr hc)⟩
    · simp only [wP, Finset.mem_union] at hS ⊢
      rcases hS with hI | hC
      · exact ⟨(Finset.mem_powerset.1 (Finset.mem_filter.1 hI).1), level_ind sc hQ (by norm_num) hI,
          hcoef _ (by norm_num), Or.inl (indep_of_ind hI).1⟩
      · obtain ⟨hl, hsub, hc⟩ := level_corr sc hQ (by norm_num) hC
        exact ⟨hsub, hl, hcoef _ (by norm_num), Or.inr (Or.inl hc)⟩
  · intro K t y
    exact ⟨wM_le_avoid a η ω H Q t y, avoid_le_wP a η ω H Q t y⟩
  · intro S
    simp only [wP, Finset.mem_union]
    constructor
    · rintro ⟨hI | hC, hind⟩
      · exact ⟨hind, (indep_of_ind hI).2⟩
      · exact absurd hind.2.2 (not_indep_of_corr hC)
    · rintro ⟨hind, hg⟩
      exact ⟨Or.inl (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hind.1, hind, hg⟩), hind⟩
  · intro S
    simp only [wM, Finset.mem_union]
    constructor
    · rintro ⟨(hI | hC) | hB, hind⟩
      · exact ⟨hind, (indep_of_ind hI).2⟩
      · exact absurd hind.2.2 (not_indep_of_corr hC)
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hB
        exact absurd (hind.2.1 q (Finset.mem_singleton_self q)) (Finset.mem_filter.1 hq).2
    · rintro ⟨hind, hg⟩
      exact ⟨Or.inl (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hind.1, hind, hg⟩)), hind⟩
  · intro w hw S _ hind
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simp only [wM]; rw [if_pos hind.2.2]
    · simp only [wP]; rw [if_pos hind.2.2]

end E3.MS.PT

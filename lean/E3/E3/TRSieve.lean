import E3.TRLevel
import E3.TRTree
import E3.MSnatPrunedTree

/-!
# Theorem R, tail sieve: the truncated β-sieve tree

`treeR P D par M ε sm`: sets `S ⊆ P` such that at every `q ∈ S` (prefix `Pre = {p ∈ S : p > q}`):
the β-sieve gate of parity `par` (`E3.MS.PT.gateP 10 D D 0`, tested when `|Pre| ≡ par mod 2`), the
spreadness of `Pre ∪ {q}`, and `|Pre| + 1 < sm`.
-/

namespace E3

namespace R

open Finset Real

/-- Gate at an element `q` with prefix `Pre`. -/
def gateQ (D : ℝ) (par : ℕ) (Pre : Finset ℕ) (q : ℕ) : Prop :=
  Pre.card % 2 = par → E3.MS.PT.gateP 10 D D 0 Pre q

/-- Node condition at `q` with prefix `Pre`. -/
def nodeQ (D : ℝ) (par M : ℕ) (ε : ℝ) (sm : ℕ) (Pre : Finset ℕ) (q : ℕ) : Prop :=
  gateQ D par Pre q ∧ spreadR M ε (insert q Pre) ∧ Pre.card + 1 < sm

/-- Chain condition. -/
def chainR (D : ℝ) (par M : ℕ) (ε : ℝ) (sm : ℕ) (S : Finset ℕ) : Prop :=
  ∀ q ∈ S, nodeQ D par M ε sm (S.filter (q < ·)) q

open Classical in
/-- The truncated sieve tree. -/
noncomputable def treeR (P : Finset ℕ) (D : ℝ) (par M : ℕ) (ε : ℝ) (sm : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter (chainR D par M ε sm)

lemma filter_erase_min {S : Finset ℕ} {a q : ℕ} (ha : a ∈ S) (hmin : ∀ x ∈ S, a ≤ x) (hq : q ∈ S.erase a) :
    (S.erase a).filter (q < ·) = S.filter (q < ·) := by
  have hqa : a < q := lt_of_le_of_ne (hmin q (mem_of_mem_erase hq)) (Ne.symm (ne_of_mem_erase hq))
  ext x; simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hqx⟩; exact ⟨hx, hqx⟩
  · rintro ⟨hx, hqx⟩; exact ⟨⟨by omega, hx⟩, hqx⟩

lemma treeR_prefixClosed (P : Finset ℕ) (D : ℝ) (par M : ℕ) (ε : ℝ) (sm : ℕ) :
    E3.RT.PrefixClosed (treeR P D par M ε sm) := by
  classical
  constructor
  · simp [treeR, chainR]
  · intro S hS a ha hmin
    simp only [treeR, mem_filter, mem_powerset] at hS ⊢
    refine ⟨(erase_subset a S).trans hS.1, fun q hq => ?_⟩
    rw [filter_erase_min ha hmin hq]
    exact hS.2 q (mem_of_mem_erase hq)

open Classical in
lemma treeR_sub_gate (P : Finset ℕ) (D : ℝ) (par M : ℕ) (ε : ℝ) (sm : ℕ) :
    treeR P D par M ε sm ⊆ P.powerset.filter (MS.GateOK 10 D D 0 par) := by
  classical
  intro S hS
  simp only [treeR, mem_filter] at hS ⊢
  refine ⟨hS.1, (E3.MS.PT.gateOK_iff 10 D D 0 par S).2 (fun q hq hpar => (hS.2 q hq).1 hpar)⟩

lemma min_insert_filter {S : Finset ℕ} (hne : S.Nonempty) : insert (S.min' hne) (S.filter (S.min' hne < ·)) = S := by
  ext x; simp only [mem_insert, mem_filter]
  constructor
  · rintro (rfl | ⟨hx, _⟩)
    · exact min'_mem S hne
    · exact hx
  · intro hx
    rcases eq_or_lt_of_le (min'_le S x hx) with h | h
    · left; exact h.symm
    · right; exact ⟨hx, h⟩

lemma treeR_spread {P : Finset ℕ} {D : ℝ} {par M : ℕ} {ε : ℝ} {sm : ℕ} {S : Finset ℕ} (hsm : 0 < sm)
    (hS : S ∈ treeR P D par M ε sm) : spreadR M ε S ∧ S.card < sm := by
  classical
  simp only [treeR, mem_filter] at hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun A hA hAne => ?_, ?_⟩
    · rw [subset_empty] at hA; subst hA; exact absurd hAne (by simp)
    · simpa using hsm
  · obtain ⟨_, hsp, hcs⟩ := hS.2 (S.min' hne) (min'_mem S hne)
    rw [min_insert_filter hne] at hsp
    refine ⟨hsp, ?_⟩
    have := hcs
    have hc : (S.filter (S.min' hne < ·)).card + 1 = S.card := by
      rw [← card_insert_of_notMem (s := S.filter (S.min' hne < ·)) (a := S.min' hne)
        (by simp only [mem_filter, lt_irrefl, and_false, not_false_eq_true]), min_insert_filter hne]
    omega

lemma filter_insert_lt {S : Finset ℕ} {a q : ℕ} (ha : ∀ x ∈ S, a < x) (hq : q ∈ S) :
    (insert a S).filter (q < ·) = S.filter (q < ·) := by
  ext x; simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | hx, hqx⟩
    · exact absurd (ha q hq) (not_lt.2 hqx.le)
    · exact ⟨hx, hqx⟩
  · rintro ⟨hx, hqx⟩; exact ⟨Or.inr hx, hqx⟩

lemma filter_insert_self {S : Finset ℕ} {a : ℕ} (ha : ∀ x ∈ S, a < x) :
    (insert a S).filter (a < ·) = S := by
  ext x; simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | hx, hax⟩
    · exact absurd hax (lt_irrefl _)
    · exact hx
  · intro hx; exact ⟨Or.inr hx, ha x hx⟩

/-- Gated chains have product at most `D`. -/
lemma prod_le_D (D z : ℝ) (par : ℕ) (hpar2 : par < 2) (hz : z ≤ D) :
    ∀ S : Finset ℕ, (∀ p ∈ S, 1 ≤ p ∧ (p : ℝ) ≤ z) → (∀ q ∈ S, gateQ D par (S.filter (q < ·)) q) →
      (S.Nonempty → (∏ p ∈ S, (p : ℝ)) ≤ D) ∧
      (S.Nonempty → (S.card + par) % 2 = 1 → ∀ a : ℕ, (∀ x ∈ S, a < x) → (∏ p ∈ S, (p : ℝ)) * a ≤ D) := by
  intro S
  induction S using Finset.induction_on_min with
  | empty => intro _ _; simp
  | insert a S ha ih =>
    intro hel hgate
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    have hel' : ∀ p ∈ S, 1 ≤ p ∧ (p : ℝ) ≤ z := fun p hp => hel p (mem_insert_of_mem hp)
    have hgate' : ∀ q ∈ S, gateQ D par (S.filter (q < ·)) q := by
      intro q hq
      have := hgate q (mem_insert_of_mem hq)
      rwa [filter_insert_lt ha hq] at this
    obtain ⟨ih1, ih2⟩ := ih hel' hgate'
    have hga := hgate a (mem_insert_self a S)
    rw [filter_insert_self ha] at hga
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (hel a (mem_insert_self a S)).1
    have haz : (a : ℝ) ≤ z := (hel a (mem_insert_self a S)).2
    have hprod : ∏ p ∈ insert a S, (p : ℝ) = a * ∏ p ∈ S, (p : ℝ) := prod_insert haS
    have hP0 : 0 ≤ ∏ p ∈ S, (p : ℝ) := prod_nonneg (fun p _ => Nat.cast_nonneg _)
    have hP1 : 1 ≤ ∏ p ∈ S, (p : ℝ) := by
      calc (1 : ℝ) = ∏ p ∈ S, (1 : ℝ) := by simp
        _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) (fun p hp => by exact_mod_cast (hel' p hp).1)
    have hcard : (insert a S).card = S.card + 1 := card_insert_of_notMem haS
    by_cases hpar : S.card % 2 = par
    · obtain ⟨hg1, _⟩ := hga hpar
      have h11 : (a : ℝ) ^ ((10 : ℝ) + 1) = (a : ℝ) ^ (11 : ℕ) := by
        rw [show ((10 : ℝ) + 1) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h11] at hg1
      have ha2 : (a : ℝ) * a ≤ (a : ℝ) ^ 11 := by
        have : (a : ℝ) ^ 2 ≤ (a : ℝ) ^ 11 := pow_le_pow_right₀ ha1 (by norm_num)
        nlinarith
      have ha1' : (a : ℝ) ≤ (a : ℝ) ^ 11 := by nlinarith
      refine ⟨fun _ => ?_, fun _ _ b hb => ?_⟩
      · rw [hprod]; nlinarith
      · rw [hprod]
        have hba : (b : ℝ) ≤ a := by exact_mod_cast (hb a (mem_insert_self a S)).le
        have : (a : ℝ) * (∏ p ∈ S, (p : ℝ)) * b ≤ (∏ p ∈ S, (p : ℝ)) * (a * a) := by
          have := mul_le_mul_of_nonneg_left hba (mul_nonneg (by linarith : (0:ℝ) ≤ a) hP0)
          nlinarith
        nlinarith
    · refine ⟨fun _ => ?_, fun _ h2 => ?_⟩
      · rw [hprod]
        rcases S.eq_empty_or_nonempty with hS0 | hSne
        · subst hS0; simp only [prod_empty, mul_one]; linarith
        · have h3 : (S.card + par) % 2 = 1 := by omega
          have := ih2 hSne h3 a ha
          linarith [mul_comm (a : ℝ) (∏ p ∈ S, (p : ℝ))]
      · exfalso; rw [hcard] at h2; omega

lemma filter_min_eq_erase {d : Finset ℕ} {a : ℕ} (ha : a ∈ d) (hmin : ∀ x ∈ d, a ≤ x) :
    d.filter (a < ·) = d.erase a := by
  ext x; simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨hx, hax⟩; exact ⟨ne_of_gt hax, hx⟩
  · rintro ⟨hxa, hx⟩; exact ⟨hx, lt_of_le_of_ne (hmin x hx) (Ne.symm hxa)⟩

/-- A boundary set fails the node condition at its smallest element. -/
lemma bdry_fail {P : Finset ℕ} {D : ℝ} {par M : ℕ} {ε : ℝ} {sm : ℕ} {d : Finset ℕ}
    (hd : d ∈ E3.RT.bdry P (treeR P D par M ε sm)) :
    d ⊆ P ∧ ∃ a ∈ d, (∀ x ∈ d, a ≤ x) ∧ d.erase a ∈ treeR P D par M ε sm ∧
      ¬ nodeQ D par M ε sm (d.erase a) a := by
  classical
  simp only [E3.RT.bdry, mem_filter, mem_powerset] at hd
  obtain ⟨hdP, hdT, a, ha, hmin, haT⟩ := hd
  refine ⟨hdP, a, ha, hmin, haT, fun hnode => hdT ?_⟩
  simp only [treeR, mem_filter, mem_powerset]
  refine ⟨hdP, fun q hq => ?_⟩
  by_cases hqa : q = a
  · subst hqa; rw [filter_min_eq_erase hq hmin]; exact hnode
  · have hq' : q ∈ d.erase a := mem_erase.2 ⟨hqa, hq⟩
    rw [← filter_erase_min ha hmin hq']
    simp only [treeR, mem_filter] at haT
    exact haT.2 q hq'

open Classical in
/-- A gated set outside the tree has a first failing element. -/
lemma gate_not_tree {P : Finset ℕ} {D : ℝ} {par M : ℕ} {ε : ℝ} {sm : ℕ} {S : Finset ℕ}
    (hSG : S ∈ P.powerset.filter (MS.GateOK 10 D D 0 par)) (hST : S ∉ treeR P D par M ε sm) :
    ∃ a ∈ S, S.filter (a < ·) ∈ treeR P D par M ε sm ∧
      ¬ (spreadR M ε (insert a (S.filter (a < ·))) ∧ (S.filter (a < ·)).card + 1 < sm) := by
  simp only [mem_filter, mem_powerset] at hSG
  have hgate := (E3.MS.PT.gateOK_iff 10 D D 0 par S).1 hSG.2
  set B := S.filter (fun q => ¬ (spreadR M ε (insert q (S.filter (q < ·))) ∧ (S.filter (q < ·)).card + 1 < sm)) with hB
  have hBne : B.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hne
    apply hST
    simp only [treeR, mem_filter, mem_powerset]
    refine ⟨hSG.1, fun q hq => ⟨fun hpar => hgate q hq hpar, ?_⟩⟩
    have := hne hq; push_neg at this; tauto
  set a := B.max' hBne with ha
  have haB : a ∈ B := max'_mem B hBne
  have haS : a ∈ S := (mem_filter.1 haB).1
  refine ⟨a, haS, ?_, (mem_filter.1 haB).2⟩
  simp only [treeR, mem_filter, mem_powerset]
  refine ⟨(filter_subset _ _).trans hSG.1, fun q hq => ?_⟩
  rw [mem_filter] at hq
  have hfil : (S.filter (a < ·)).filter (q < ·) = S.filter (q < ·) := by
    ext x; simp only [mem_filter]
    constructor
    · rintro ⟨⟨hx, _⟩, hqx⟩; exact ⟨hx, hqx⟩
    · rintro ⟨hx, hqx⟩; exact ⟨⟨hx, lt_trans hq.2 hqx⟩, hqx⟩
  rw [hfil]
  refine ⟨fun hpar => hgate q hq.1 hpar, ?_⟩
  by_contra hcon
  have hqB : q ∈ B := mem_filter.2 ⟨hq.1, hcon⟩
  exact absurd (le_max' B q hqB) (not_le.2 hq.2)

open Classical in
/-- Failing pairs: a tree prefix and a smaller prime at which spreadness or the size cap fails. -/
noncomputable def failPairs (P : Finset ℕ) (D : ℝ) (par M : ℕ) (ε : ℝ) (sm : ℕ) : Finset (Finset ℕ × ℕ) :=
  ((treeR P D par M ε sm) ×ˢ P).filter (fun x => (∀ s ∈ x.1, x.2 < s) ∧
    ¬ (spreadR M ε (insert x.2 x.1) ∧ x.1.card + 1 < sm))

lemma prod_split_at (S : Finset ℕ) (a : ℕ) (ha : a ∈ S) (f : ℕ → ℝ) :
    ∏ q ∈ S, f q = (∏ q ∈ S.filter (a < ·), f q) * f a * ∏ q ∈ S.filter (· < a), f q := by
  classical
  rw [← prod_filter_mul_prod_filter_not S (a < ·)]
  have h : S.filter (fun q => ¬ a < q) = insert a (S.filter (· < a)) := by
    ext x; simp only [mem_filter, mem_insert, not_lt]
    constructor
    · rintro ⟨hx, hxa⟩
      rcases eq_or_lt_of_le hxa with h | h
      · left; exact h
      · right; exact ⟨hx, h⟩
    · rintro (rfl | ⟨hx, hxa⟩)
      · exact ⟨ha, le_refl _⟩
      · exact ⟨hx, hxa.le⟩
  rw [h, prod_insert (by simp)]
  ring

open Classical in
/-- **Pruning mass.** -/
theorem gate_minus_tree_le (P : Finset ℕ) (D : ℝ) (par M : ℕ) (ε : ℝ) (sm : ℕ) :
    ∑ S ∈ (P.powerset.filter (MS.GateOK 10 D D 0 par)) \ treeR P D par M ε sm, ∏ q ∈ S, (1 / (q : ℝ))
      ≤ (∑ x ∈ failPairs P D par M ε sm, (∏ q ∈ x.1, (1 / (q : ℝ))) * (1 / (x.2 : ℝ))) *
          ∏ p ∈ P, (1 + 1 / (p : ℝ)) := by
  set G := P.powerset.filter (MS.GateOK 10 D D 0 par) with hG
  set T := treeR P D par M ε sm with hT
  have hex : ∀ S ∈ G \ T, ∃ a ∈ S, S.filter (a < ·) ∈ T ∧
      ¬ (spreadR M ε (insert a (S.filter (a < ·))) ∧ (S.filter (a < ·)).card + 1 < sm) := by
    intro S hS
    rw [mem_sdiff] at hS
    exact gate_not_tree hS.1 hS.2
  let aF : Finset ℕ → ℕ := fun S => if h : S ∈ G \ T then Classical.choose (hex S h) else 0
  have haF : ∀ S ∈ G \ T, aF S ∈ S ∧ S.filter (aF S < ·) ∈ T ∧
      ¬ (spreadR M ε (insert (aF S) (S.filter (aF S < ·))) ∧ (S.filter (aF S < ·)).card + 1 < sm) := by
    intro S hS
    simp only [aF, dif_pos hS]
    exact Classical.choose_spec (hex S hS)
  let Φ : Finset ℕ → (Finset ℕ × ℕ) × Finset ℕ := fun S => ((S.filter (aF S < ·), aF S), S.filter (· < aF S))
  let w : (Finset ℕ × ℕ) × Finset ℕ → ℝ := fun x => (∏ q ∈ x.1.1, (1 / (q : ℝ))) * (1 / (x.1.2 : ℝ)) * ∏ q ∈ x.2, (1 / (q : ℝ))
  have hw0 : ∀ x, 0 ≤ w x := fun x => by simp only [w]; positivity
  have hval : ∀ S ∈ G \ T, ∏ q ∈ S, (1 / (q : ℝ)) = w (Φ S) := by
    intro S hS
    exact prod_split_at S (aF S) (haF S hS).1 _
  have hinj : Set.InjOn Φ ↑(G \ T) := by
    intro S₁ h₁ S₂ h₂ h
    rw [mem_coe] at h₁ h₂
    simp only [Φ, Prod.mk.injEq] at h
    obtain ⟨⟨hpre, ha⟩, hR⟩ := h
    have e : ∀ S ∈ G \ T, S = insert (aF S) (S.filter (aF S < ·) ∪ S.filter (· < aF S)) := by
      intro S hS
      ext x; simp only [mem_insert, mem_union, mem_filter]
      constructor
      · intro hx
        rcases lt_trichotomy x (aF S) with hlt | heq | hgt
        · right; right; exact ⟨hx, hlt⟩
        · left; exact heq
        · right; left; exact ⟨hx, hgt⟩
      · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩)
        · exact (haF S hS).1
        · exact hx
        · exact hx
    rw [e S₁ h₁, e S₂ h₂, hpre, hR, ha]
  have hsub : (G \ T).image Φ ⊆ failPairs P D par M ε sm ×ˢ P.powerset := by
    intro x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hx
    have hSP : S ⊆ P := mem_powerset.1 (mem_filter.1 (mem_sdiff.1 hS).1).1
    obtain ⟨haS, hpreT, hfail⟩ := haF S hS
    simp only [Φ, mem_product, failPairs, mem_filter, mem_powerset]
    refine ⟨⟨⟨hpreT, hSP haS⟩, fun s hs => by first | exact hs.2 | exact (mem_filter.1 hs).2, hfail⟩,
      (filter_subset _ _).trans hSP⟩
  calc ∑ S ∈ G \ T, ∏ q ∈ S, (1 / (q : ℝ)) = ∑ S ∈ G \ T, w (Φ S) := sum_congr rfl hval
    _ = ∑ x ∈ (G \ T).image Φ, w x := (sum_image hinj).symm
    _ ≤ ∑ x ∈ failPairs P D par M ε sm ×ˢ P.powerset, w x :=
        sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw0 x)
    _ = (∑ x ∈ failPairs P D par M ε sm, (∏ q ∈ x.1, (1 / (q : ℝ))) * (1 / (x.2 : ℝ))) *
          ∑ R ∈ P.powerset, ∏ q ∈ R, (1 / (q : ℝ)) := by
        rw [sum_product, sum_mul]
        refine sum_congr rfl (fun x _ => ?_)
        rw [mul_sum]
    _ = _ := by rw [prod_one_add]

lemma prod_inv_eq (S : Finset ℕ) : ∏ q ∈ S, (1 / (q : ℝ)) = 1 / ∏ q ∈ S, (q : ℝ) := by
  rw [prod_div_distrib, prod_const_one]

open Classical in
/-- Failing pairs split into non-spread stops and full-size sets. -/
theorem failPairs_le (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (D : ℝ) (par M : ℕ) (ε : ℝ) (sm : ℕ) (hsm : 0 < sm) :
    ∑ x ∈ failPairs P D par M ε sm, (∏ q ∈ x.1, (1 / (q : ℝ))) * (1 / (x.2 : ℝ))
      ≤ (∑ S ∈ P.powerset.filter (fun S => spreadR M ε S ∧ S.card < sm),
          ∑ q ∈ P.filter (fun q => (∀ s ∈ S, q < s) ∧ ¬ spreadR M ε (insert q S)),
            (1 : ℝ) / ∏ s ∈ S, (s : ℝ))
        + ∑ d ∈ P.powerset.filter (fun d => d.card = sm), (1 : ℝ) / ∏ s ∈ d, (s : ℝ) := by
  set F := failPairs P D par M ε sm
  set A1 := F.filter (fun x => ¬ spreadR M ε (insert x.2 x.1))
  set A2 := F.filter (fun x => spreadR M ε (insert x.2 x.1))
  have hsplit := sum_filter_add_sum_filter_not F (fun x => ¬ spreadR M ε (insert x.2 x.1))
    (fun x => (∏ q ∈ x.1, (1 / (q : ℝ))) * (1 / (x.2 : ℝ)))
  rw [← hsplit]
  have hmem : ∀ x ∈ F, x.1 ∈ treeR P D par M ε sm ∧ x.2 ∈ P ∧ (∀ s ∈ x.1, x.2 < s) ∧
      ¬ (spreadR M ε (insert x.2 x.1) ∧ x.1.card + 1 < sm) := by
    intro x hx
    simp only [F, failPairs, mem_filter, mem_product] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩
  apply add_le_add
  · -- non-spread stops
    have hle : ∀ x ∈ A1, (∏ q ∈ x.1, (1 / (q : ℝ))) * (1 / (x.2 : ℝ)) ≤ (1 : ℝ) / ∏ s ∈ x.1, (s : ℝ) := by
      intro x hx
      have hx1 := hP x.2 (hmem x (mem_filter.1 hx).1).2.1
      rw [prod_inv_eq]
      have h1 : (1 : ℝ) / (x.2 : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (show 0 < x.2 by omega))]; exact_mod_cast hx1
      have h0 : 0 ≤ (1 : ℝ) / ∏ s ∈ x.1, (s : ℝ) := by
        apply div_nonneg zero_le_one; exact prod_nonneg (fun _ _ => Nat.cast_nonneg _)
      nlinarith
    refine (sum_le_sum hle).trans ?_
    have hrhs : ∑ S ∈ P.powerset.filter (fun S => spreadR M ε S ∧ S.card < sm),
        ∑ q ∈ P.filter (fun q => (∀ s ∈ S, q < s) ∧ ¬ spreadR M ε (insert q S)), (1 : ℝ) / ∏ s ∈ S, (s : ℝ)
        = ∑ x ∈ ((P.powerset.filter (fun S => spreadR M ε S ∧ S.card < sm)) ×ˢ P).filter
            (fun x => (∀ s ∈ x.1, x.2 < s) ∧ ¬ spreadR M ε (insert x.2 x.1)), (1 : ℝ) / ∏ s ∈ x.1, (s : ℝ) := by
      conv_rhs => rw [sum_filter, sum_product]
      refine sum_congr rfl (fun S _ => ?_)
      rw [sum_filter]
    rw [hrhs]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      have hxF := (mem_filter.1 hx).1
      obtain ⟨hT, hP2, hlt, _⟩ := hmem x hxF
      obtain ⟨hsp, hcard⟩ := treeR_spread hsm hT
      simp only [mem_filter, mem_product, mem_powerset]
      exact ⟨⟨⟨(mem_powerset.1 (mem_filter.1 hT).1), hsp, hcard⟩, hP2⟩, hlt, (mem_filter.1 hx).2⟩
    · intro x _ _
      apply div_nonneg zero_le_one; exact prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  · -- full-size sets
    have hval : ∀ x ∈ F.filter (fun x => ¬ ¬ spreadR M ε (insert x.2 x.1)),
        (∏ q ∈ x.1, (1 / (q : ℝ))) * (1 / (x.2 : ℝ)) = (1 : ℝ) / ∏ s ∈ insert x.2 x.1, (s : ℝ) := by
      intro x hx
      obtain ⟨_, _, hlt, _⟩ := hmem x (mem_filter.1 hx).1
      have hna : x.2 ∉ x.1 := fun h => lt_irrefl _ (hlt _ h)
      rw [prod_insert hna, prod_inv_eq]
      field_simp
    rw [sum_congr rfl hval]
    have hinj : Set.InjOn (fun x : Finset ℕ × ℕ => insert x.2 x.1)
        (F.filter (fun x => ¬ ¬ spreadR M ε (insert x.2 x.1)) : Set (Finset ℕ × ℕ)) := by
      intro x hx y hy h
      have hx' := hmem x (mem_filter.1 hx).1
      have hy' := hmem y (mem_filter.1 hy).1
      have h : insert x.2 x.1 = insert y.2 y.1 := h
      have hmin : ∀ (z : Finset ℕ × ℕ), (∀ s ∈ z.1, z.2 < s) →
          ∀ t ∈ insert z.2 z.1, z.2 ≤ t := by
        intro z hz t ht
        rcases mem_insert.1 ht with rfl | ht
        · exact le_refl _
        · exact (hz t ht).le
      have h2 : x.2 = y.2 := by
        apply le_antisymm
        · exact hmin x hx'.2.2.1 y.2 (h ▸ mem_insert_self y.2 y.1)
        · exact hmin y hy'.2.2.1 x.2 (h.symm ▸ mem_insert_self x.2 x.1)
      have h1 : x.1 = y.1 := by
        have hna : x.2 ∉ x.1 := fun hh => lt_irrefl _ (hx'.2.2.1 _ hh)
        have hnb : y.2 ∉ y.1 := fun hh => lt_irrefl _ (hy'.2.2.1 _ hh)
        have this : (insert x.2 x.1).erase x.2 = (insert y.2 y.1).erase x.2 := by rw [h]
        rw [erase_insert hna, h2, erase_insert hnb] at this
        exact this
      exact Prod.ext h1 h2
    have himg := sum_image (f := fun d : Finset ℕ => (1 : ℝ) / ∏ s ∈ d, (s : ℝ)) hinj
    rw [← himg]
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
      obtain ⟨hT, hP2, hlt, hfail⟩ := hmem x (mem_filter.1 hx).1
      have hsp : spreadR M ε (insert x.2 x.1) := by
        have := (mem_filter.1 hx).2; push_neg at this; exact this
      have hcard := (treeR_spread hsm hT).2
      have hna : x.2 ∉ x.1 := fun hh => lt_irrefl _ (hlt _ hh)
      have hge : ¬ x.1.card + 1 < sm := fun h => hfail ⟨hsp, h⟩
      simp only [mem_filter, mem_powerset]
      refine ⟨insert_subset hP2 (mem_powerset.1 (mem_filter.1 hT).1), ?_⟩
      rw [card_insert_of_notMem hna]; omega
    · intro x _ _
      apply div_nonneg zero_le_one; exact prod_nonneg (fun _ _ => Nat.cast_nonneg _)

end R

end E3

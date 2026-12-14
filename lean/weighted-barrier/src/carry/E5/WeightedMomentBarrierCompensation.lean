import E5.WeightedMomentBarrierCells

/-!
# Finite dyadic compensation and the global reweighting

`exists_compensation`: from the ordinary pointwise prime estimate, for every `0 < c < cRH` there are
finite cell families `S L` (one per band) and one common weight `w` with `Compensation c S w`.

Construction, in band `L` (`[2^{L-1}, 2^L)`) whose root cell is good:
* a cell is `Bad` when its forbidden log-mass exceeds half its log-mass; every forbidden prime is a
  bad singleton;
* `ActiveC`: a good cell all of whose strict ancestors are good and which has a bad child (the parent
  of a maximal bad cell); `SelC`: an active cell without active strict ancestor;
* `S L = sel c L` (the selected cells), pairwise disjoint by laminarity;
* `w p = 0` on forbidden primes of a selected cell `J`, `w p = M(J)/(M(J) - F(J)) ∈ [1, 2]` on its other
  primes, `w p = 1` elsewhere; bands with a bad root keep `w = 1` and `S L = ∅`.
`root_good`: the band root is eventually good, from the pointwise estimate (band mass `≥ 2^L/4`) and the
count `#{n < 2^L : 4 (L - wt n) ≤ L} ≤ 2^{L/4} 3^L / 2^L` (`c < cRH < 1/4`).
-/

namespace Erdos10.WeightedBarrier

open Filter Finset
open scoped Classical Topology

noncomputable section

namespace Comp

/-! ### Dyadic ancestors -/

/-- the level-`j` dyadic cell containing `n` -/
def anc (j n : ℕ) : Cell := ⟨j, n / 2 ^ j⟩

lemma mem_points_iff (J : Cell) (n : ℕ) : n ∈ J.points ↔ n / 2 ^ J.level = J.index := by
  have h2 : 0 < 2 ^ J.level := by positivity
  simp only [Cell.points, Cell.lo, Cell.hi, Cell.len, Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h3⟩
    apply le_antisymm
    · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul h2).2 h3)
    · exact (Nat.le_div_iff_mul_le h2).2 h1
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← h]; exact Nat.div_mul_le_self n _
    · rw [← h]; exact (Nat.div_lt_iff_lt_mul h2).1 (Nat.lt_succ_self _)

lemma mem_anc (j n : ℕ) : n ∈ (anc j n).points := by
  rw [mem_points_iff]; rfl

lemma eq_anc_of_mem {J : Cell} {n : ℕ} (h : n ∈ J.points) : J = anc J.level n := by
  rw [mem_points_iff] at h
  obtain ⟨l, k⟩ := J
  simp only [anc] at h ⊢
  rw [h]

lemma anc_anc {a b n : ℕ} (hab : a ≤ b) : anc b (anc a n).lo = anc b n := by
  simp only [anc, Cell.lo, Cell.len]
  congr 1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel _ (by positivity)]

lemma anc_of_mem {J : Cell} {n a : ℕ} (h : n ∈ J.points) (ha : J.level ≤ a) :
    anc a J.lo = anc a n := by
  have e := eq_anc_of_mem h
  rw [e, anc_anc ha]

lemma anc_pred (a n : ℕ) : ∃ side : Bool, anc a n = (anc (a + 1) n).child side := by
  refine ⟨decide ((n / 2 ^ a) % 2 = 1), ?_⟩
  simp only [anc, Cell.child, Nat.add_sub_cancel]
  congr 1
  have h1 : n / 2 ^ (a + 1) = n / 2 ^ a / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [h1]
  have := Nat.div_add_mod (n / 2 ^ a) 2
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ a) with h | h <;> simp [h] <;> omega

lemma child_points_subset (J : Cell) (side : Bool) (h : 0 < J.level) :
    (J.child side).points ⊆ J.points := by
  intro m hm
  rw [mem_points_iff] at hm ⊢
  obtain ⟨l, k⟩ := J
  simp only [Cell.child] at hm h ⊢
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hm
  rw [pow_succ, ← Nat.div_div_eq_div_mul, hm]
  cases side <;> simp <;> omega

/-! ### Bands -/

lemma anc_top {L n : ℕ} (hL : 0 < L) (h1 : 2 ^ (L - 1) ≤ n) (h2 : n < 2 ^ L) :
    anc (L - 1) n = bandCell L := by
  simp only [anc, bandCell]
  congr 1
  apply Nat.div_eq_of_lt_le
  · simpa using h1
  · have : 2 ^ L = 2 * 2 ^ (L - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

lemma inBand_anc {L n j : ℕ} (hL : 0 < L) (h1 : 2 ^ (L - 1) ≤ n) (h2 : n < 2 ^ L) (hj : j ≤ L - 1) :
    inBand L (anc j n) := by
  refine ⟨hL, ?_, ?_⟩
  · simp only [bandBase, anc, Cell.lo, Cell.len]
    have e : 2 ^ (L - 1) = 2 ^ (L - 1 - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
    have hk : 2 ^ (L - 1 - j) ≤ n / 2 ^ j := (Nat.le_div_iff_mul_le (by positivity)).2 (e ▸ h1)
    rw [e]; exact Nat.mul_le_mul_right _ hk
  · simp only [anc, Cell.hi, Cell.len]
    have e : 2 ^ L = 2 ^ (L - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
    have hk : n / 2 ^ j < 2 ^ (L - j) := (Nat.div_lt_iff_lt_mul (by positivity)).2 (e ▸ h2)
    rw [e]; exact Nat.mul_le_mul_right _ hk

lemma level_le_of_inBand {L : ℕ} {J : Cell} (h : inBand L J) : J.level ≤ L - 1 := by
  obtain ⟨hL, h1, h2⟩ := h
  have e := J.hi_eq
  simp only [bandBase] at h1
  have hlen : J.len ≤ 2 ^ (L - 1) := by
    have : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  simp only [Cell.len] at hlen
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hlen

lemma mem_band_of_mem {L : ℕ} {J : Cell} (h : inBand L J) {n : ℕ} (hn : n ∈ J.points) :
    2 ^ (L - 1) ≤ n ∧ n < 2 ^ L := by
  obtain ⟨_, h1, h2⟩ := h
  simp only [Cell.points, Finset.mem_Ico] at hn
  simp only [bandBase] at h1
  exact ⟨h1.trans hn.1, lt_of_lt_of_le hn.2 h2⟩

/-! ### Masses -/

lemma mass_unit (J : Cell) : J.mass unitWeights = ∑ p ∈ J.points.filter Nat.Prime, Real.log (p : ℝ) := by
  simp [Cell.mass, unitWeights]

lemma mass_nonneg (J : Cell) : 0 ≤ J.mass unitWeights := by
  rw [mass_unit]; exact Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p

lemma fmass_nonneg (c : ℝ) (L : ℕ) (J : Cell) : 0 ≤ forbiddenMass c L J :=
  Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p

lemma mass_split (c : ℝ) (L : ℕ) (J : Cell) :
    J.mass unitWeights = forbiddenMass c L J +
      ∑ p ∈ (J.points.filter Nat.Prime).filter (fun p => ¬ forbidden c L p), Real.log (p : ℝ) := by
  rw [mass_unit, forbiddenMass, Finset.sum_filter_add_sum_filter_not]

lemma exists_forbidden_of_bad {c : ℝ} {L : ℕ} {K : Cell} (h : Bad c L K) :
    ∃ p ∈ K.points, p.Prime ∧ forbidden c L p := by
  by_contra hne
  push_neg at hne
  have h0 : forbiddenMass c L K = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact absurd hp.2 (hne p hp.1.1 hp.1.2)
  unfold Bad at h
  rw [h0, mul_zero] at h
  exact absurd h (not_lt.2 (mass_nonneg K))

lemma fmass_pos_of_mem {c : ℝ} {L : ℕ} {J : Cell} {p : ℕ} (hp : p ∈ J.points) (hpr : p.Prime)
    (hf : forbidden c L p) : 0 < forbiddenMass c L J := by
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
  refine lt_of_lt_of_le hlog ?_
  apply Finset.single_le_sum (f := fun q : ℕ => Real.log (q : ℝ)) (fun q _ => Real.log_natCast_nonneg q)
  simp only [Finset.mem_filter]
  exact ⟨⟨hp, hpr⟩, hf⟩

lemma singleton_bad (c : ℝ) (L : ℕ) {p : ℕ} (hp : p.Prime) (hf : forbidden c L p) :
    Bad c L (anc 0 p) := by
  have hpts : (anc 0 p).points = {p} := by
    simp [anc, Cell.points, Cell.lo, Cell.hi, Cell.len]
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  unfold Bad forbiddenMass
  rw [mass_unit, hpts]
  simp only [Finset.filter_singleton, if_pos hp, if_pos hf, Finset.sum_singleton]
  linarith

/-! ### Selection -/

/-- a good cell, all of whose strict ancestors in the band are good, with a bad child -/
def ActiveC (c : ℝ) (L : ℕ) (J : Cell) : Prop :=
  0 < J.level ∧ inBand L J ∧ ¬ Bad c L J ∧ (∀ a ∈ Ioc J.level (L - 1), ¬ Bad c L (anc a J.lo)) ∧
    ∃ side : Bool, Bad c L (J.child side)

/-- an active cell without active strict ancestor -/
def SelC (c : ℝ) (L : ℕ) (J : Cell) : Prop :=
  ActiveC c L J ∧ ∀ a ∈ Ioc J.level (L - 1), ¬ ActiveC c L (anc a J.lo)

/-- a finite set containing every cell of band `L` -/
def cellsIn (L : ℕ) : Finset Cell :=
  ((range L) ×ˢ (range (2 ^ L))).image (fun x => (⟨x.1, x.2⟩ : Cell))

/-- the selected cells of band `L` -/
def sel (c : ℝ) (L : ℕ) : Finset Cell := (cellsIn L).filter (SelC c L)

lemma mem_sel {c : ℝ} {L : ℕ} {J : Cell} (h : J ∈ sel c L) : SelC c L J :=
  (Finset.mem_filter.1 h).2

lemma sel_unique {c : ℝ} {L : ℕ} {J₁ J₂ : Cell} (h₁ : J₁ ∈ sel c L) (h₂ : J₂ ∈ sel c L) {n : ℕ}
    (hn₁ : n ∈ J₁.points) (hn₂ : n ∈ J₂.points) : J₁ = J₂ := by
  have s₁ := mem_sel h₁
  have s₂ := mem_sel h₂
  have e₁ := eq_anc_of_mem hn₁
  have e₂ := eq_anc_of_mem hn₂
  rcases lt_trichotomy J₁.level J₂.level with hlt | heq | hgt
  · exfalso
    have hJ : anc J₂.level J₁.lo = J₂ := by rw [anc_of_mem hn₁ hlt.le, ← e₂]
    apply s₁.2 J₂.level (Finset.mem_Ioc.2 ⟨hlt, level_le_of_inBand s₂.1.2.1⟩)
    rw [hJ]; exact s₂.1
  · rw [e₁, e₂, heq]
  · exfalso
    have hJ : anc J₁.level J₂.lo = J₁ := by rw [anc_of_mem hn₂ hgt.le, ← e₁]
    apply s₂.2 J₁.level (Finset.mem_Ioc.2 ⟨hgt, level_le_of_inBand s₁.1.2.1⟩)
    rw [hJ]; exact s₁.1

lemma sel_disjoint (c : ℝ) (L : ℕ) : (↑(sel c L) : Set Cell).PairwiseDisjoint Cell.span := by
  intro J₁ h₁ J₂ h₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  simp only [Cell.span, Set.mem_Ico] at hx₁ hx₂
  set n := max J₁.lo J₂.lo with hn
  have hnx : (n : ℝ) ≤ x := by
    rw [hn, Nat.cast_max]; exact max_le hx₁.1 hx₂.1
  have hn₁ : n ∈ J₁.points := by
    simp only [Cell.points, Finset.mem_Ico]
    exact ⟨le_max_left _ _, by exact_mod_cast lt_of_le_of_lt hnx hx₁.2⟩
  have hn₂ : n ∈ J₂.points := by
    simp only [Cell.points, Finset.mem_Ico]
    exact ⟨le_max_right _ _, by exact_mod_cast lt_of_le_of_lt hnx hx₂.2⟩
  exact sel_unique (Finset.mem_coe.1 h₁) (Finset.mem_coe.1 h₂) hn₁ hn₂

/-- **Coverage.** In a band with a good root, every forbidden prime lies in a selected cell. -/
lemma cover (c : ℝ) {L : ℕ} (hL : 0 < L) (hroot : ¬ Bad c L (bandCell L)) {p : ℕ} (hp : p.Prime)
    (h1 : 2 ^ (L - 1) ≤ p) (h2 : p < 2 ^ L) (hf : forbidden c L p) : ∃ J ∈ sel c L, p ∈ J.points := by
  set a0 := Nat.findGreatest (fun a => Bad c L (anc a p)) (L - 1) with ha0
  have hP0 : Bad c L (anc a0 p) :=
    Nat.findGreatest_spec (P := fun a => Bad c L (anc a p)) (Nat.zero_le _) (singleton_bad c L hp hf)
  have ha0le : a0 ≤ L - 1 := Nat.findGreatest_le _
  have ha0lt : a0 < L - 1 := by
    rcases lt_or_eq_of_le ha0le with h | h
    · exact h
    · exfalso; apply hroot; rw [← anc_top hL h1 h2, ← h]; exact hP0
  have hA : ActiveC c L (anc (a0 + 1) p) := by
    refine ⟨Nat.succ_pos _, inBand_anc hL h1 h2 (by omega), ?_, ?_, ?_⟩
    · exact Nat.findGreatest_is_greatest (P := fun a => Bad c L (anc a p)) (n := L - 1)
        (k := a0 + 1) (by rw [← ha0]; omega) (by omega)
    · intro a ha
      have ha' : a0 + 1 < a ∧ a ≤ L - 1 := Finset.mem_Ioc.1 ha
      rw [anc_anc ha'.1.le]
      exact Nat.findGreatest_is_greatest (P := fun a => Bad c L (anc a p)) (n := L - 1)
        (k := a) (by rw [← ha0]; omega) ha'.2
    · obtain ⟨side, hs⟩ := anc_pred a0 p
      exact ⟨side, hs ▸ hP0⟩
  set a1 := Nat.findGreatest (fun a => ActiveC c L (anc a p)) (L - 1) with ha1
  have hP1 : ActiveC c L (anc a1 p) :=
    Nat.findGreatest_spec (P := fun a => ActiveC c L (anc a p)) (show a0 + 1 ≤ L - 1 by omega) hA
  have ha1le : a1 ≤ L - 1 := Nat.findGreatest_le _
  refine ⟨anc a1 p, ?_, mem_anc _ _⟩
  rw [sel, Finset.mem_filter]
  refine ⟨?_, hP1, ?_⟩
  · rw [cellsIn, Finset.mem_image]
    refine ⟨(a1, p / 2 ^ a1), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨by omega, lt_of_le_of_lt (Nat.div_le_self _ _) h2⟩
  · intro a ha
    have ha' : a1 < a ∧ a ≤ L - 1 := Finset.mem_Ioc.1 ha
    rw [anc_anc ha'.1.le]
    exact Nat.findGreatest_is_greatest (P := fun a => ActiveC c L (anc a p)) (n := L - 1)
      (k := a) (by rw [← ha1]; exact ha'.1) ha'.2

lemma sel_valid (c : ℝ) (L : ℕ) : ValidCells c L (sel c L) where
  inside := fun J hJ => (mem_sel hJ).1.2.1
  disjoint := sel_disjoint c L
  badChild := fun J hJ => ⟨(mem_sel hJ).1.1, (mem_sel hJ).1.2.2.2.2⟩
  touchesForbidden := fun J hJ => by
    obtain ⟨side, hb⟩ := (mem_sel hJ).1.2.2.2.2
    obtain ⟨p, hp, hpr, hf⟩ := exists_forbidden_of_bad hb
    exact ⟨p, child_points_subset J side (mem_sel hJ).1.1 hp, hpr, hf⟩

/-! ### The weight -/

/-- the band containing `p ≥ 1` -/
def bitlen (p : ℕ) : ℕ := Nat.log 2 p + 1

lemma bitlen_eq {L p : ℕ} (hL : 0 < L) (h1 : 2 ^ (L - 1) ≤ p) (h2 : p < 2 ^ L) : bitlen p = L := by
  unfold bitlen
  have : Nat.log 2 p = L - 1 := by
    have hp0 : p ≠ 0 := by have := Nat.one_le_two_pow (n := L - 1); omega
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hp0⟩)]
    exact ⟨h1, by rw [show L - 1 + 1 = L by omega]; exact h2⟩
  omega

lemma bitlen_spec {p : ℕ} (hp : p ≠ 0) : 0 < bitlen p ∧ 2 ^ (bitlen p - 1) ≤ p ∧ p < 2 ^ bitlen p := by
  unfold bitlen
  refine ⟨Nat.succ_pos _, ?_, Nat.lt_pow_succ_log_self (by norm_num) p⟩
  rw [Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 hp

/-- bands with a good root -/
def GoodRoot (c : ℝ) (L : ℕ) : Prop := 0 < L ∧ ¬ Bad c L (bandCell L)

/-- the chosen cells -/
def cells (c : ℝ) (L : ℕ) : Finset Cell := if GoodRoot c L then sel c L else ∅

lemma mem_cells {c : ℝ} {L : ℕ} {J : Cell} (h : J ∈ cells c L) : GoodRoot c L ∧ J ∈ sel c L := by
  unfold cells at h
  split_ifs at h with hg
  · exact ⟨hg, h⟩
  · simp at h

lemma cells_valid (c : ℝ) (L : ℕ) : ValidCells c L (cells c L) := by
  unfold cells
  split_ifs
  · exact sel_valid c L
  · exact { inside := by simp, disjoint := by simp, badChild := by simp, touchesForbidden := by simp }

/-- the compensation factor `M(J)/(M(J) - F(J))` -/
def lam (c : ℝ) (L : ℕ) (J : Cell) : ℝ :=
  J.mass unitWeights / (J.mass unitWeights - forbiddenMass c L J)

lemma sel_gap {c : ℝ} {L : ℕ} {J : Cell} (h : J ∈ sel c L) :
    2 * forbiddenMass c L J ≤ J.mass unitWeights ∧ 0 < forbiddenMass c L J := by
  have s := mem_sel h
  refine ⟨not_lt.1 s.1.2.2.1, ?_⟩
  obtain ⟨p, hp, hpr, hf⟩ := (sel_valid c L).touchesForbidden J h
  exact fmass_pos_of_mem hp hpr hf

lemma lam_bounds {c : ℝ} {L : ℕ} {J : Cell} (h : J ∈ sel c L) :
    0 ≤ lam c L J ∧ lam c L J ≤ 2 := by
  obtain ⟨h1, h2⟩ := sel_gap h
  have hpos : 0 < J.mass unitWeights - forbiddenMass c L J := by linarith
  unfold lam
  refine ⟨div_nonneg (mass_nonneg J) hpos.le, ?_⟩
  rw [div_le_iff₀ hpos]; linarith

/-- the common weight -/
def wgt (c : ℝ) : Weights := fun p =>
  if h : ∃ J ∈ cells c (bitlen p), p ∈ J.points then
    (if forbidden c (bitlen p) p then 0 else lam c (bitlen p) (Classical.choose h))
  else 1

lemma wgt_bounded (c : ℝ) : BoundedWeights (wgt c) := by
  intro p _
  unfold wgt
  split_ifs with h hf
  · exact ⟨le_rfl, by norm_num⟩
  · exact lam_bounds (mem_cells (Classical.choose_spec h).1).2
  · exact ⟨by norm_num, by norm_num⟩

lemma wgt_matchesOff (c : ℝ) (p : ℕ) (_ : p.Prime) (h : ∀ L : ℕ, ∀ J ∈ cells c L, p ∉ J.points) :
    wgt c p = 1 := by
  unfold wgt
  rw [dif_neg]
  rintro ⟨J, hJ, hp⟩
  exact h _ J hJ hp

lemma wgt_on_cell {c : ℝ} {L : ℕ} {J : Cell} (hJ : J ∈ cells c L) {p : ℕ} (hp : p ∈ J.points) :
    wgt c p = if forbidden c L p then 0 else lam c L J := by
  obtain ⟨hg, hs⟩ := mem_cells hJ
  have hband := mem_band_of_mem (mem_sel hs).1.2.1 hp
  have hb : bitlen p = L := bitlen_eq hg.1 hband.1 hband.2
  have h : ∃ J' ∈ cells c (bitlen p), p ∈ J'.points := ⟨J, hb ▸ hJ, hp⟩
  unfold wgt
  rw [dif_pos h]
  have hspec := Classical.choose_spec h
  have hc : Classical.choose h ∈ cells c L := hb ▸ hspec.1
  have heq : Classical.choose h = J :=
    sel_unique (mem_cells hc).2 hs hspec.2 hp
  rw [heq, hb]

lemma wgt_conserves {c : ℝ} {L : ℕ} {J : Cell} (hJ : J ∈ cells c L) :
    J.mass (wgt c) = J.mass unitWeights := by
  obtain ⟨_, hs⟩ := mem_cells hJ
  obtain ⟨h1, h2⟩ := sel_gap hs
  have hpos : J.mass unitWeights - forbiddenMass c L J ≠ 0 := by linarith
  have hsum : J.mass (wgt c) = lam c L J *
      ∑ p ∈ (J.points.filter Nat.Prime).filter (fun p => ¬ forbidden c L p), Real.log (p : ℝ) := by
    unfold Cell.mass
    calc ∑ p ∈ J.points.filter Nat.Prime, wgt c p * Real.log (p : ℝ)
        = ∑ p ∈ J.points.filter Nat.Prime,
            (if ¬ forbidden c L p then lam c L J * Real.log (p : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [wgt_on_cell hJ (Finset.mem_filter.1 hp).1]
          split_ifs <;> simp
      _ = ∑ p ∈ (J.points.filter Nat.Prime).filter (fun p => ¬ forbidden c L p),
            lam c L J * Real.log (p : ℝ) := (Finset.sum_filter _ _).symm
      _ = _ := by rw [Finset.mul_sum]
  rw [hsum]
  have hsplit := mass_split c L J
  have e : ∑ p ∈ (J.points.filter Nat.Prime).filter (fun p => ¬ forbidden c L p), Real.log (p : ℝ) =
      J.mass unitWeights - forbiddenMass c L J := by linarith
  rw [e, lam, div_mul_cancel₀ _ hpos]

/-! ### Mersenne exclusion -/

lemma wgt_excludes {c : ℝ} (hc : c < 1 / 2) {L₁ : ℕ} (hL₁ : 1 ≤ L₁)
    (hroot : ∀ L ≥ L₁, ¬ Bad c L (bandCell L)) : MersenneExcluded (wgt c) c := by
  unfold MersenneExcluded
  rw [Filter.eventually_atTop]
  refine ⟨2 * L₁ + 1, fun L hL p hp hle hw => ?_⟩
  have hpL : p < 2 ^ L := by have := Nat.one_le_two_pow (n := L); omega
  have hcompl := E4.wt_compl L p hpL
  have hwt : (E4.wt (2 ^ L - 1 - p) : ℝ) = L - E4.wt p := by
    have : E4.wt (2 ^ L - 1 - p) = L - E4.wt p := by omega
    rw [this, Nat.cast_sub (by omega)]
  rw [hwt]
  obtain ⟨hL'0, h1, h2⟩ := bitlen_spec hp.ne_zero
  have hL'L : bitlen p ≤ L := by
    by_contra hlt
    push_neg at hlt
    have : 2 ^ L ≤ 2 ^ (bitlen p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hwtL' : E4.wt p ≤ bitlen p := E4.wt_le _ p h2
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hcL : c * L < (1 / 2) * L := mul_lt_mul_of_pos_right hc hLr
  rcases le_or_gt L₁ (bitlen p) with hbig | hsmall
  · have hnf : ¬ forbidden c (bitlen p) p := by
      intro hf
      obtain ⟨J, hJ, hpJ⟩ := cover c hL'0 (hroot _ hbig) hp h1 h2 hf
      have hJc : J ∈ cells c (bitlen p) := by
        unfold cells; rw [if_pos ⟨hL'0, hroot _ hbig⟩]; exact hJ
      have := wgt_on_cell hJc hpJ
      rw [if_pos hf] at this
      linarith
    unfold forbidden at hnf
    push_neg at hnf
    rw [Nat.cast_sub hwtL'] at hnf
    have h1' : ((bitlen p : ℕ) : ℝ) ≤ L := by exact_mod_cast hL'L
    have h3 : c * ((L : ℝ) - bitlen p) ≤ (L : ℝ) - bitlen p :=
      mul_le_of_le_one_left (by linarith) (by linarith)
    nlinarith
  · have hw' : (E4.wt p : ℝ) + 1 ≤ L₁ := by exact_mod_cast (show E4.wt p + 1 ≤ L₁ by omega)
    have hLL : 2 * (L₁ : ℝ) + 1 ≤ L := by exact_mod_cast hL
    linarith

/-! ### The band root is eventually good -/

lemma sum_two_pow_wt (L : ℕ) : ∑ n ∈ range (2 ^ L), (2 : ℝ) ^ (E4.wt n) = 3 ^ L := by
  induction L with
  | zero => simp [E4.wt_zero]
  | succ L ih =>
    rw [pow_succ, mul_comm, E4.sum_range_two_mul]
    have h : ∀ t, (2 : ℝ) ^ (E4.wt (2 * t)) + (2 : ℝ) ^ (E4.wt (2 * t + 1)) = 3 * 2 ^ (E4.wt t) := by
      intro t
      have h0 := E4.wt_two_mul_add t 0 (by norm_num)
      have h1 := E4.wt_two_mul_add t 1 (by norm_num)
      rw [add_zero] at h0
      rw [h0, h1, zero_add, pow_add]; ring
    simp only [h, ← Finset.mul_sum, ih, pow_succ]; ring

lemma count_le (L : ℕ) :
    (((range (2 ^ L)).filter (fun n => 4 * (L - E4.wt n) ≤ L)).card : ℝ) ≤
      2 ^ (L / 4) * 3 ^ L / 2 ^ L := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  calc ∑ n ∈ (range (2 ^ L)).filter (fun n => 4 * (L - E4.wt n) ≤ L), ((1 : ℕ) : ℝ)
      ≤ ∑ n ∈ (range (2 ^ L)).filter (fun n => 4 * (L - E4.wt n) ≤ L),
          (2 : ℝ) ^ (L / 4) * 2 ^ (E4.wt n) / 2 ^ L := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_filter, Finset.mem_range] at hn
        have hw := E4.wt_le L n hn.1
        have hk : L ≤ L / 4 + E4.wt n := by omega
        rw [Nat.cast_one, le_div_iff₀ (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) hk
    _ ≤ ∑ n ∈ range (2 ^ L), (2 : ℝ) ^ (L / 4) * 2 ^ (E4.wt n) / 2 ^ L :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = 2 ^ (L / 4) * 3 ^ L / 2 ^ L := by
        rw [← Finset.sum_div, ← Finset.mul_sum, sum_two_pow_wt]

lemma two_pow_eq {L : ℕ} (hL : 0 < L) : 2 ^ L = 2 * 2 ^ (L - 1) := by
  rw [← pow_succ']; congr 1; omega

lemma bandCell_points {L : ℕ} (hL : 0 < L) : (bandCell L).points = Ico (2 ^ (L - 1)) (2 ^ L) := by
  simp only [bandCell, Cell.points, Cell.lo, Cell.hi, Cell.len]
  rw [one_mul, two_pow_eq hL]

lemma fmass_band_le {c : ℝ} (hc : c < 1 / 4) {L : ℕ} (hL : 0 < L) :
    forbiddenMass c L (bandCell L) ≤ L * (2 ^ (L / 4) * 3 ^ L / 2 ^ L) := by
  set T := ((bandCell L).points.filter Nat.Prime).filter (forbidden c L) with hT
  have hsub : T ⊆ (range (2 ^ L)).filter (fun n => 4 * (L - E4.wt n) ≤ L) := by
    intro n hn
    simp only [hT, Finset.mem_filter, bandCell_points hL, Finset.mem_Ico] at hn
    obtain ⟨⟨⟨_, hlt⟩, _⟩, hf⟩ := hn
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hlt, ?_⟩
    unfold forbidden at hf
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    have h4 : ((L - E4.wt n : ℕ) : ℝ) * 4 < L := by nlinarith
    have h5 : (L - E4.wt n) * 4 < L := by exact_mod_cast h4
    omega
  have hterm : ∀ n ∈ T, Real.log (n : ℝ) ≤ L := by
    intro n hn
    simp only [hT, Finset.mem_filter, bandCell_points hL, Finset.mem_Ico] at hn
    obtain ⟨⟨⟨_, hlt⟩, hpr⟩, _⟩ := hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hpr.pos
    have hle : (n : ℝ) ≤ 2 ^ L := by exact_mod_cast hlt.le
    calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log hn0 hle
      _ = L * Real.log 2 := Real.log_pow _ _
      _ ≤ L := by
        have := Real.log_two_lt_d9
        have : (0 : ℝ) ≤ L := by positivity
        nlinarith
  calc forbiddenMass c L (bandCell L) = ∑ n ∈ T, Real.log (n : ℝ) := rfl
    _ ≤ ∑ n ∈ T, (L : ℝ) := Finset.sum_le_sum hterm
    _ = T.card * L := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((range (2 ^ L)).filter (fun n => 4 * (L - E4.wt n) ≤ L)).card : ℝ) * L := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (2 ^ (L / 4) * 3 ^ L / 2 ^ L) * L := mul_le_mul_of_nonneg_right (count_le L) (by positivity)
    _ = _ := by ring

lemma mass_zero_eq (N : ℕ) : mass unitWeights 0 (N : ℝ) =
    ∑ n ∈ range (N + 1), (if n.Prime then Real.log (n : ℝ) else 0) := by
  unfold mass
  rw [Nat.floor_natCast, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : n.Prime
  · have : (0 : ℝ) < n := by exact_mod_cast hn.pos
    simp [hn, this, unitWeights]
  · simp [hn]

lemma band_mass_eq {L : ℕ} (hL : 0 < L) : (bandCell L).mass unitWeights =
    mass unitWeights 0 ((2 ^ L - 1 : ℕ) : ℝ) - mass unitWeights 0 ((2 ^ (L - 1) - 1 : ℕ) : ℝ) := by
  have e1 : 2 ^ L - 1 + 1 = 2 ^ L := Nat.sub_add_cancel Nat.one_le_two_pow
  have e0 : 2 ^ (L - 1) - 1 + 1 = 2 ^ (L - 1) := Nat.sub_add_cancel Nat.one_le_two_pow
  have hle : 2 ^ (L - 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [mass_unit, bandCell_points hL, Finset.sum_filter, mass_zero_eq, mass_zero_eq, e1, e0,
    ← Finset.sum_range_add_sum_Ico _ hle]
  ring

lemma sqrt_two_pow (L : ℕ) : Real.sqrt ((2 : ℝ) ^ L) = Real.sqrt 2 ^ L := by
  have e : (2 : ℝ) ^ L = (Real.sqrt 2 ^ L) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [e, Real.sqrt_sq (by positivity)]

set_option maxHeartbeats 1600000 in
lemma band_mass_lower (hp : PointwiseInput unitWeights) :
    ∃ L₂ : ℕ, ∀ L ≥ L₂, (2 : ℝ) ^ L / 4 ≤ (bandCell L).mass unitWeights := by
  obtain ⟨C, hC, hev⟩ := hp
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 hev
  have hs2 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hE := (tendsto_pow_const_div_const_pow_of_one_lt 2 hs2).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (32 * C + 1) by positivity))
  obtain ⟨L₃, hL₃⟩ := Filter.eventually_atTop.1 hE
  refine ⟨max (max L₃ 2) (⌈X₀⌉₊ + 2), fun L hL => ?_⟩
  have hL2 : 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLL₃ : L₃ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLX : ⌈X₀⌉₊ + 2 ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := by omega
  have hpow1 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
  have hlt2 : L - 1 < 2 ^ (L - 1) := Nat.lt_two_pow_self
  have h2L := two_pow_eq hL0
  have hN₀1 : 1 ≤ 2 ^ (L - 1) - 1 := by omega
  have hN₀N₁ : 2 ^ (L - 1) - 1 ≤ 2 ^ L - 1 := by omega
  have hX₀N₀ : X₀ ≤ ((2 ^ (L - 1) - 1 : ℕ) : ℝ) := by
    have : (⌈X₀⌉₊ : ℝ) ≤ ((2 ^ (L - 1) - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈X₀⌉₊ ≤ 2 ^ (L - 1) - 1)
    exact (Nat.le_ceil X₀).trans this
  have hX₀N₁ : X₀ ≤ ((2 ^ L - 1 : ℕ) : ℝ) := hX₀N₀.trans (by exact_mod_cast hN₀N₁)
  have b₁ := abs_le.1 (hX₀ _ hX₀N₁)
  have b₀ := abs_le.1 (hX₀ _ hX₀N₀)
  have c₁ : ((2 ^ L - 1 : ℕ) : ℝ) = 2 ^ L - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  have c₀ : ((2 ^ (L - 1) - 1 : ℕ) : ℝ) = 2 ^ (L - 1) - 1 := by
    rw [Nat.cast_sub hpow1]; push_cast; ring
  have h2Lr : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by exact_mod_cast h2L
  have herr : ∀ N : ℕ, 1 ≤ N → N ≤ 2 ^ L →
      C * Real.sqrt N * (Real.log (2 * N)) ^ 2 ≤ C * Real.sqrt 2 ^ L * ((L : ℝ) + 1) ^ 2 := by
    intro N hN1 hN2
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hN2r : (N : ℝ) ≤ 2 ^ L := by exact_mod_cast hN2
    have hsq : Real.sqrt N ≤ Real.sqrt 2 ^ L := by
      rw [← sqrt_two_pow]; exact Real.sqrt_le_sqrt hN2r
    have hlog0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have hlog1 : Real.log (2 * N) ≤ L + 1 := by
      calc Real.log (2 * N) ≤ Real.log ((2 : ℝ) ^ (L + 1)) :=
            Real.log_le_log (by positivity) (by rw [pow_succ]; linarith)
        _ = (L + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
        _ ≤ L + 1 := by
          have := Real.log_two_lt_d9
          have : (0 : ℝ) ≤ L + 1 := by positivity
          nlinarith
    have hl2 : (Real.log (2 * N)) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hlog0 hlog1 2
    have hs0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    calc C * Real.sqrt N * (Real.log (2 * N)) ^ 2 ≤ C * Real.sqrt 2 ^ L * (Real.log (2 * N)) ^ 2 := by
          gcongr
      _ ≤ C * Real.sqrt 2 ^ L * ((L : ℝ) + 1) ^ 2 := by gcongr
  have e₁ := herr (2 ^ L - 1) (by omega) (by omega)
  have e₀ := herr (2 ^ (L - 1) - 1) hN₀1 (by omega)
  -- the polynomial bound
  have hpoly : 8 * C * ((L : ℝ) + 1) ^ 2 ≤ Real.sqrt 2 ^ L := by
    have h := hL₃ L hLL₃
    have hp2 : 0 < Real.sqrt 2 ^ L := by positivity
    rw [div_lt_iff₀ hp2] at h
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have h4 : ((L : ℝ) + 1) ^ 2 ≤ 4 * (L : ℝ) ^ 2 := by nlinarith
    have h5 : (32 * C + 1) * (L : ℝ) ^ 2 < Real.sqrt 2 ^ L := by
      have := mul_lt_mul_of_pos_left h (show (0 : ℝ) < 32 * C + 1 by positivity)
      rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
    nlinarith
  have hsq2 : Real.sqrt 2 ^ L * Real.sqrt 2 ^ L = 2 ^ L := by
    rw [← sqrt_two_pow, Real.mul_self_sqrt (by positivity)]
  have herr2 : 2 * (C * Real.sqrt 2 ^ L * ((L : ℝ) + 1) ^ 2) ≤ 2 ^ L / 4 := by
    have : 2 * (C * Real.sqrt 2 ^ L * ((L : ℝ) + 1) ^ 2) =
        Real.sqrt 2 ^ L * (8 * C * ((L : ℝ) + 1) ^ 2) / 4 := by ring
    rw [this, ← hsq2]
    gcongr
  rw [band_mass_eq hL0, c₁, c₀]
  rw [c₁] at b₁ e₁
  rw [c₀] at b₀ e₀
  obtain ⟨b₁l, -⟩ := b₁
  obtain ⟨-, b₀r⟩ := b₀
  linarith

/-- **The band root is eventually good.** -/
lemma root_good (hp : PointwiseInput unitWeights) {c : ℝ} (hc : c < 1 / 4) :
    ∃ L₁ : ℕ, 1 ≤ L₁ ∧ ∀ L ≥ L₁, ¬ Bad c L (bandCell L) := by
  obtain ⟨L₂, hL₂⟩ := band_mass_lower hp
  have hE := (tendsto_pow_const_div_const_pow_of_one_lt 4 (show (1 : ℝ) < 128 / 81 by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 4096 by norm_num))
  obtain ⟨L₃, hL₃⟩ := Filter.eventually_atTop.1 hE
  refine ⟨max (max L₂ L₃) 1, le_max_right _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hLL₂ : L₂ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLL₃ : L₃ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hM := hL₂ L hLL₂
  have hF := fmass_band_le hc (show 0 < L by omega)
  have h4 := hL₃ L hLL₃
  rw [div_lt_iff₀ (by positivity)] at h4
  have h4' : 4096 * (L : ℝ) ^ 4 ≤ (128 / 81 : ℝ) ^ L := by linarith
  have hab : 8 * (L : ℝ) * 2 ^ (L / 4) * 3 ^ L ≤ 2 ^ L * 2 ^ L := by
    have ha0 : 0 ≤ 8 * (L : ℝ) * 2 ^ (L / 4) * 3 ^ L := by positivity
    rw [← pow_le_pow_iff_left₀ ha0 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)]
    have e1 : ((2 : ℝ) ^ (L / 4)) ^ 4 = 2 ^ (4 * (L / 4)) := by rw [← pow_mul, mul_comm]
    have e2 : ((3 : ℝ) ^ L) ^ 4 = 81 ^ L := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e3 : ((2 : ℝ) ^ L * 2 ^ L) ^ 4 = 256 ^ L := by
      rw [← pow_add, ← pow_mul, show (L + L) * 4 = 8 * L by ring, pow_mul]; norm_num
    have e4 : (2 : ℝ) ^ (4 * (L / 4)) ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le L 4)
    calc (8 * (L : ℝ) * 2 ^ (L / 4) * 3 ^ L) ^ 4
        = 4096 * (L : ℝ) ^ 4 * ((2 : ℝ) ^ (L / 4)) ^ 4 * ((3 : ℝ) ^ L) ^ 4 := by ring
      _ = 4096 * (L : ℝ) ^ 4 * 2 ^ (4 * (L / 4)) * 81 ^ L := by rw [e1, e2]
      _ ≤ 4096 * (L : ℝ) ^ 4 * 2 ^ L * 81 ^ L := by gcongr
      _ = 4096 * (L : ℝ) ^ 4 * 162 ^ L := by
          rw [mul_assoc _ ((2 : ℝ) ^ L), ← mul_pow]; norm_num
      _ ≤ (128 / 81 : ℝ) ^ L * 162 ^ L := by gcongr
      _ = 256 ^ L := by rw [← mul_pow]; norm_num
      _ = _ := e3.symm
  have key : 2 * ((L : ℝ) * (2 ^ (L / 4) * 3 ^ L / 2 ^ L)) ≤ (2 : ℝ) ^ L / 4 := by
    have h2 : (0 : ℝ) < 2 ^ L := by positivity
    have : 2 * ((L : ℝ) * (2 ^ (L / 4) * 3 ^ L / 2 ^ L)) = 8 * (L : ℝ) * 2 ^ (L / 4) * 3 ^ L / (4 * 2 ^ L) := by
      field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  unfold Bad
  rw [not_lt]
  linarith

end Comp

/-- **Finite dyadic compensation with one common weight.** -/
theorem exists_compensation (hp : PointwiseInput unitWeights) {c : ℝ} (_hc₀ : 0 < c) (hc : c < E4.cRH) :
    ∃ (S : ℕ → Finset Cell) (w : Weights), Compensation c S w := by
  have hc4 : c < 1 / 4 := by
    have := E4.cRH_bounds.2
    norm_num at this ⊢
    linarith
  obtain ⟨L₁, hL₁, hroot⟩ := Comp.root_good hp hc4
  exact ⟨Comp.cells c, Comp.wgt c,
    { valid := Comp.cells_valid c
      bounded := Comp.wgt_bounded c
      matchesOff := Comp.wgt_matchesOff c
      conserves := fun _ _ hJ => Comp.wgt_conserves hJ
      excludes := Comp.wgt_excludes (by linarith) hL₁ hroot }⟩

end

end Erdos10.WeightedBarrier

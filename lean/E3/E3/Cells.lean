import E3.Fourier
import E3.Inputs

/-!
# The box `[0,H)^K`, cells modulo `L`, and the union bound

* `prog H L c = {a < H : a ≡ c (mod L)} = {c + L j : j < n}`, `n = progLen H L c`,
  with `⌊H/L⌋ ≤ n ≤ ⌊H/L⌋ + 1`.
* `box K H = [0,H)^K` (as tuples of naturals), `cell H L c = ∏_i prog H L (c i)`.
* `card_filter_box_eq_sum`: counts over the box split over the cells modulo `L`.
* `card_filter_forall_ge`: the union bound.
-/

namespace E3

open Finset

/-- Number of `a < H` with `a ≡ c (mod L)`, for `c < L`. -/
def progLen (H L c : ℕ) : ℕ := (H + L - 1 - c) / L

/-- `{c + L j : j < progLen H L c}`. -/
def prog (H L c : ℕ) : Finset ℕ := (range (progLen H L c)).image (fun j => c + L * j)

lemma mem_prog {H L c a : ℕ} (hL : 0 < L) (hc : c < L) :
    a ∈ prog H L c ↔ a < H ∧ a % L = c := by
  unfold prog progLen
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨?_, ?_⟩
    · have h1 : (j + 1) * L ≤ H + L - 1 - c := (Nat.le_div_iff_mul_le hL).1 hj
      have h2 : (j + 1) * L = L * j + L := by ring
      omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · rintro ⟨haH, hac⟩
    refine ⟨a / L, ?_, ?_⟩
    · show a / L + 1 ≤ _
      rw [Nat.le_div_iff_mul_le hL]
      have := Nat.mod_add_div a L
      rw [hac] at this
      have h2 : (a / L + 1) * L = L * (a / L) + L := by ring
      omega
    · have := Nat.mod_add_div a L
      rw [hac] at this; exact this

lemma card_prog (H L c : ℕ) (hL : 0 < L) : (prog H L c).card = progLen H L c := by
  unfold prog
  rw [card_image_of_injective]
  · simp
  · intro x y h
    simp only at h
    have : L * x = L * y := by omega
    exact Nat.eq_of_mul_eq_mul_left hL this

lemma progLen_ge (H L c : ℕ) (hc : c < L) : H / L ≤ progLen H L c := by
  unfold progLen
  exact Nat.div_le_div_right (by omega)

lemma progLen_le (H L c : ℕ) (hL : 0 < L) : progLen H L c ≤ H / L + 1 := by
  unfold progLen
  calc (H + L - 1 - c) / L ≤ (H + L) / L := Nat.div_le_div_right (by omega)
    _ = H / L + 1 := by rw [Nat.add_div_right _ hL]

/-- The box `[0,H)^K` as a set of tuples of naturals. -/
def box (K H : ℕ) : Finset (Fin K → ℕ) := Fintype.piFinset (fun _ => range H)

/-- The cell `{a ∈ [0,H)^K : a ≡ c (mod L)}`. -/
def cell (K H L : ℕ) (c : Fin K → ℕ) : Finset (Fin K → ℕ) := Fintype.piFinset (fun i => prog H L (c i))

/-- Residue tuples modulo `L`. -/
def resTuples (K L : ℕ) : Finset (Fin K → ℕ) := Fintype.piFinset (fun _ => range L)

lemma mem_cell {K H L : ℕ} (hL : 0 < L) {c : Fin K → ℕ} (hc : c ∈ resTuples K L) (a : Fin K → ℕ) :
    a ∈ cell K H L c ↔ a ∈ box K H ∧ (fun i => a i % L) = c := by
  simp only [cell, box, resTuples, Fintype.mem_piFinset, mem_range] at hc ⊢
  constructor
  · intro h
    refine ⟨fun i => ((mem_prog hL (hc i)).1 (h i)).1, funext fun i => ((mem_prog hL (hc i)).1 (h i)).2⟩
  · rintro ⟨h1, h2⟩ i
    exact (mem_prog hL (hc i)).2 ⟨h1 i, by rw [← h2]⟩

lemma card_cell (K H L : ℕ) (hL : 0 < L) (c : Fin K → ℕ) :
    (cell K H L c).card = ∏ i, progLen H L (c i) := by
  simp [cell, Fintype.card_piFinset, card_prog _ _ _ hL]

/-- Counts over the box split over the cells modulo `L`. -/
lemma card_filter_box_eq_sum (K H L : ℕ) (hL : 0 < L) (X : (Fin K → ℕ) → Prop) [DecidablePred X] :
    ((box K H).filter X).card = ∑ c ∈ resTuples K L, ((cell K H L c).filter X).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun a => fun i => a i % L) (t := resTuples K L)]
  · refine sum_congr rfl (fun c hc => ?_)
    congr 1
    ext a
    simp only [mem_filter, mem_cell hL hc]
    tauto
  · intro a _
    simp only [resTuples, coe_filter, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, mem_coe,
      mem_range, forall_true_left]
    intro i; exact Nat.mod_lt _ hL

/-- **Union bound**: `#{a ∈ s : no A_q holds} ≥ #s − ∑_q #{a ∈ s : A_q}`. -/
lemma card_filter_forall_ge {α ι : Type*} [DecidableEq α] (s : Finset α) (T : Finset ι)
    (A : ι → α → Prop) [∀ q, DecidablePred (A q)] :
    (s.card : ℝ) - ∑ q ∈ T, ((s.filter (A q)).card : ℝ)
      ≤ ((s.filter (fun a => ∀ q ∈ T, ¬ A q a)).card : ℝ) := by
  classical
  have hsub : s ⊆ s.filter (fun a => ∀ q ∈ T, ¬ A q a) ∪ T.biUnion (fun q => s.filter (A q)) := by
    intro a ha
    by_cases h : ∀ q ∈ T, ¬ A q a
    · exact mem_union_left _ (mem_filter.2 ⟨ha, h⟩)
    · push_neg at h
      obtain ⟨q, hq, hA⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨q, hq, mem_filter.2 ⟨ha, hA⟩⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := (card_biUnion_le (s := T) (t := fun q => s.filter (A q)))
  have : (s.card : ℝ) ≤ ((s.filter (fun a => ∀ q ∈ T, ¬ A q a)).card : ℝ)
      + ∑ q ∈ T, ((s.filter (A q)).card : ℝ) := by
    have := h1.trans (Nat.add_le_add_left h2 _)
    exact_mod_cast this
  linarith

/-! ## Powers of two modulo `q` on cells -/

/-- The hit predicate depends only on the residues of the exponents modulo any multiple of
`ord_q(2)`. -/
lemma hit_congr_of_ord_dvd {K : ℕ} {q L : ℕ} (hL : ord2 q ∣ L) (a c : Fin K → ℕ)
    (hac : ∀ i, a i % L = c i % L) (r : ℕ) :
    (∑ i, 2 ^ a i) % q = r % q ↔ (∑ i, 2 ^ c i) % q = r % q := by
  rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff']
  have : ((∑ i, 2 ^ a i : ℕ) : ZMod q) = ((∑ i, 2 ^ c i : ℕ) : ZMod q) := by
    push_cast
    refine sum_congr rfl (fun i _ => ?_)
    rw [← pow_mod_orderOf, ← pow_mod_orderOf (2 : ZMod q) (c i)]
    congr 1
    have h := hac i
    unfold ord2 at hL
    exact Nat.ModEq.of_dvd hL h
  rw [this]

end E3

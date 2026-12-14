import E3.Inputs
import ErdosE0.AtomSparse

/-!
# The subgroup atom lemma from cluster E0

`atomLemma_of_E0`: E3's `AtomLemma` (paper Lemma `lem:atom`), modulo the named inputs of cluster
E0 used for it: `BGK` (Bourgain–Glibichuk–Konyagin) and `PolyBSG` (polynomial
Balog–Szemerédi–Gowers).

The bridge: E0 counts `h ∈ H^K` as functions into `(ZMod p)ˣ` with values in `H`
(`Erdos10.E0.cnt`), E3 counts functions into the subtype `↥G`; coercion is a bijection between the
two sets of solutions.
-/

namespace E3

open Classical in
theorem card_eq_cnt (p : ℕ) [NeZero p] (G : Subgroup (ZMod p)ˣ) (K : ℕ) (x : Fin K → (ZMod p)ˣ)
    (c : ZMod p) :
    (Finset.univ.filter (fun h : Fin K → G =>
        ∑ i, (((x i * (h i : (ZMod p)ˣ) : (ZMod p)ˣ)) : ZMod p) = c)).card =
      Erdos10.E0.cnt G (fun i => (x i : ZMod p)) c := by
  unfold Erdos10.E0.cnt
  refine Finset.card_bij' (fun h _ => fun i => (h i : (ZMod p)ˣ))
    (fun h hh => fun i => ⟨h i, ?_⟩) ?_ ?_ ?_ ?_
  · obtain ⟨hmem, -⟩ := Finset.mem_filter.1 hh
    have := Fintype.mem_piFinset.1 hmem i
    simpa [Erdos10.E0.subFinset] using this
  · intro h hh
    obtain ⟨-, hsum⟩ := Finset.mem_filter.1 hh
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
    · simp [Erdos10.E0.subFinset]
    · simpa [Units.val_mul] using hsum
  · intro h hh
    obtain ⟨-, hsum⟩ := Finset.mem_filter.1 hh
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simpa [Units.val_mul] using hsum
  · intro h _
    rfl
  · intro h _
    rfl

/-- **Subgroup atom lemma** (paper v22, Lemma `lem:atom`) in E3's form, from cluster E0. -/
theorem atomLemma_of_E0 (hBGK : Erdos10.E0.BGK) (hBSG : Erdos10.E0.PolyBSG) : AtomLemma := by
  intro A hA
  obtain ⟨KA, hKA, CA, h⟩ := Erdos10.E0.atom_lemma hBGK hBSG A hA
  refine ⟨KA, CA, hKA, ?_⟩
  intro p hp hp2 G hG K hK hKe x c
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [card_eq_cnt]
  exact h p hp hp2 G hG K hK hKe x c

end E3

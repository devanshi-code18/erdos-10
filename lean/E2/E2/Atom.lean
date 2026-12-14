import Mathlib

/-!
# Paper v22, Theorem 9.9 `thm:cong-10000`, first piece: the `d = 2` atom bound

In the peeling step of 9.9, at a removed prime whose re-randomized subgroup has order `d = 2`, each of
the three terms is uniform on a coset `{x, −x}` of `H = {±1}` in `𝔽_p^*`. The paper: "two cosets
have at most one sum with two representations (at 0) and all other sums have one, so averaging
against the third coset bounds the probability of the forbidden residue by `3/8`".
`atom_two`: for an odd prime `p`, nonzero `a, b, c ∈ 𝔽_p` and any `r`, at most `3` of the `8` sign
patterns satisfy `±a ± b ± c = r`; `two_cosets`: `±a ± b` takes a value `t ≠ 0` at most once and `0`
at most twice. Kernel proofs.
-/
namespace Erdos10.E2.Atom

variable {p : ℕ} [hp : Fact p.Prime]

/-- The sign `±1` attached to a Boolean. -/
def sg (e : Bool) : ZMod p := if e then 1 else -1

theorem half (hp2 : p ≠ 2) (x : ZMod p) (h : 2 * x = 0) : x = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h h2
  · exact h

theorem ite_pair {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬ (P ∧ Q)) :
    (if P then 1 else 0) + (if Q then 1 else 0) ≤ 1 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all

/-- Number of sign patterns `(ε₁, ε₂)` with `ε₁ a + ε₂ b = t`. -/
def mult (a b t : ZMod p) : ℕ :=
  (if a + b = t then 1 else 0) + (if a - b = t then 1 else 0) + (if -a + b = t then 1 else 0) +
    (if -a - b = t then 1 else 0)

/-- **Two cosets.** `±a ± b` takes each value `t ≠ 0` at most once and `0` at most twice. -/
theorem two_cosets (hp2 : p ≠ 2) (a b t : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    mult a b t ≤ 2 ∧ (t ≠ 0 → mult a b t ≤ 1) := by
  have h12 := ite_pair (P := a + b = t) (Q := a - b = t)
    (fun ⟨h1, h2⟩ => hb (half hp2 b (by linear_combination h1 - h2)))
  have h13 := ite_pair (P := a + b = t) (Q := -a + b = t)
    (fun ⟨h1, h2⟩ => ha (half hp2 a (by linear_combination h1 - h2)))
  have h24 := ite_pair (P := a - b = t) (Q := -a - b = t)
    (fun ⟨h1, h2⟩ => ha (half hp2 a (by linear_combination h1 - h2)))
  have h34 := ite_pair (P := -a + b = t) (Q := -a - b = t)
    (fun ⟨h1, h2⟩ => hb (half hp2 b (by linear_combination h1 - h2)))
  refine ⟨by unfold mult; omega, fun ht => ?_⟩
  have h14 := ite_pair (P := a + b = t) (Q := -a - b = t)
    (fun ⟨h1, h2⟩ => ht (half hp2 t (by linear_combination -h1 - h2)))
  have h23 := ite_pair (P := a - b = t) (Q := -a + b = t)
    (fun ⟨h1, h2⟩ => ht (half hp2 t (by linear_combination -h1 - h2)))
  unfold mult; omega

/-- **The `d = 2` atom bound.** At most `3` of the `8` sign patterns give `±a ± b ± c = r`. -/
theorem atom_two (hp2 : p ≠ 2) (a b c r : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ((Finset.univ : Finset (Bool × Bool × Bool)).filter
      (fun e => sg e.1 * a + sg e.2.1 * b + sg e.2.2 * c = r)).card ≤ 3 := by
  have hsplit : ((Finset.univ : Finset (Bool × Bool × Bool)).filter
      (fun e => sg e.1 * a + sg e.2.1 * b + sg e.2.2 * c = r)).card = mult a b (r - c) + mult a b (r + c) := by
    rw [Finset.card_filter]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [sg, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul, mult]
    have e1 : ∀ x : ZMod p, (x + c = r) ↔ (x = r - c) :=
      fun x => ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    have e2 : ∀ x : ZMod p, (x + -c = r) ↔ (x = r + c) :=
      fun x => ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    simp only [e1, e2]
    simp only [← sub_eq_add_neg]
    omega
  rw [hsplit]
  obtain ⟨h1, h1'⟩ := two_cosets hp2 a b (r - c) ha hb
  obtain ⟨h2, h2'⟩ := two_cosets hp2 a b (r + c) ha hb
  by_cases hrc : r - c = 0
  · have : r + c ≠ 0 := by
      intro h; apply hc; apply half hp2; linear_combination h - hrc
    have := h2' this; omega
  · have := h1' hrc; omega

end Erdos10.E2.Atom

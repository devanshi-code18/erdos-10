import Mathlib

/-!
# Erdős #10, cluster E0: shared definitions and named literature inputs

Paper: Erdős #10 notes, v22 (14 December 2026), Section 9 ("congruences").

* `ordTwo p = d(p) = ord_p(2)`, the multiplicative order of `2` modulo `p`.
* `e(t x / N)` is `ZMod.stdAddChar (t * x)` for `t x : ZMod N`.
* `expSum H t = ∑_{h ∈ H} e(t h / p)` for a subgroup `H ≤ (ZMod p)ˣ`.

Named inputs (literature theorems cited, not proved, by the paper; each is a `Prop` passed as a
hypothesis, never an axiom):
* `BGK`: Bourgain–Glibichuk–Konyagin.
* `BourgainChangTwoPrime`: Bourgain–Chang, Theorem 2.1, for moduli with two prime factors.
-/

namespace Erdos10.E0

open Finset

/-- `d(p) = ord_p(2)`. -/
noncomputable def ordTwo (p : ℕ) : ℕ := orderOf (2 : ZMod p)

open Classical in
/-- The elements of a subgroup `H ≤ (ZMod p)ˣ`, as a finset of units. -/
noncomputable def subFinset {p : ℕ} [NeZero p] (H : Subgroup (ZMod p)ˣ) : Finset (ZMod p)ˣ :=
  Finset.univ.filter (· ∈ H)

/-- `∑_{h ∈ H} e(t h / p)`. -/
noncomputable def expSum {p : ℕ} [NeZero p] (H : Subgroup (ZMod p)ˣ) (t : ZMod p) : ℂ :=
  ∑ h ∈ subFinset H, ZMod.stdAddChar (t * (h : ZMod p))

/-- **Bourgain–Glibichuk–Konyagin** (J. London Math. Soc. (2) 73 (2006), 380–398, Theorem 1),
as used in the paper (proofs of Lemmas 9.1 and 9.3 and of Theorem 9.4): for every `ε > 0` there
is `η > 0` such that `|∑_{x ∈ H} e(t x / p)| ≤ |H| p^{-η}` for every prime `p`, every subgroup
`H ≤ 𝔽_p^*` with `|H| ≥ p^ε` and every `t ≢ 0 (mod p)`. The constant `C` absorbs the finitely
many small primes excluded in the source (`p > p_0(ε)`). -/
def BGK : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, ∀ (p : ℕ) [NeZero p], p.Prime →
    ∀ H : Subgroup (ZMod p)ˣ, (p : ℝ) ^ ε ≤ (Nat.card H : ℝ) →
      ∀ t : ZMod p, t ≠ 0 → ‖expSum H t‖ ≤ C * (Nat.card H : ℝ) * (p : ℝ) ^ (-η)

open Classical in
/-- `∑_{h ∈ H} e(t₁ h₁ / p + t₂ h₂ / p')` for a subgroup `H ≤ (ZMod p × ZMod p')ˣ`. -/
noncomputable def expSum2 {p p' : ℕ} [NeZero p] [NeZero p'] (H : Subgroup (ZMod p × ZMod p')ˣ)
    (t₁ : ZMod p) (t₂ : ZMod p') : ℂ :=
  ∑ h ∈ (Finset.univ.filter (· ∈ H) : Finset (ZMod p × ZMod p')ˣ),
    ZMod.stdAddChar (t₁ * (h : ZMod p × ZMod p').1) * ZMod.stdAddChar (t₂ * (h : ZMod p × ZMod p').2)

/-- First projection of a subgroup of `(ZMod p × ZMod p')ˣ`. -/
noncomputable def proj₁ {p p' : ℕ} (H : Subgroup (ZMod p × ZMod p')ˣ) : Subgroup (ZMod p)ˣ :=
  H.map (Units.map (RingHom.fst (ZMod p) (ZMod p')).toMonoidHom)

/-- Second projection of a subgroup of `(ZMod p × ZMod p')ˣ`. -/
noncomputable def proj₂ {p p' : ℕ} (H : Subgroup (ZMod p × ZMod p')ˣ) : Subgroup (ZMod p')ˣ :=
  H.map (Units.map (RingHom.snd (ZMod p) (ZMod p')).toMonoidHom)

/-- **Bourgain–Chang** (Exponential sum estimates over subgroups of `ℤ_q^*`, `q` composite with few
prime factors; GAFA 2006 / preprint 2004, Theorem 2.1), in the case used by the paper's proof of
Lemma 9.3 ("the balanced case"): moduli `N = p p'` with two distinct prime factors, each at least
`N^κ`, and subgroups `H ≤ (ℤ/Nℤ)^* ≅ (𝔽_p × 𝔽_{p'})^*` whose two projections have size at least
`N^γ`. Then the normalized exponential sum at every character nonzero in both components
(primitive modulo `N`) is at most `C N^{-η}`. To be checked against the source by the
faithfulness audit. -/
def BourgainChangTwoPrime : Prop :=
  ∀ κ γ : ℝ, 0 < κ → 0 < γ → ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, ∀ (p p' : ℕ) [NeZero p] [NeZero p'],
    p.Prime → p'.Prime → p ≠ p' → ((p * p' : ℕ) : ℝ) ^ κ ≤ p → ((p * p' : ℕ) : ℝ) ^ κ ≤ p' →
    ∀ H : Subgroup (ZMod p × ZMod p')ˣ,
      ((p * p' : ℕ) : ℝ) ^ γ ≤ (Nat.card (proj₁ H) : ℝ) →
      ((p * p' : ℕ) : ℝ) ^ γ ≤ (Nat.card (proj₂ H) : ℝ) →
      ∀ (t₁ : ZMod p) (t₂ : ZMod p'), t₁ ≠ 0 → t₂ ≠ 0 →
        ‖expSum2 H t₁ t₂‖ ≤ C * (Nat.card H : ℝ) * ((p * p' : ℕ) : ℝ) ^ (-η)

end Erdos10.E0

namespace Erdos10.E0

open scoped Pointwise

/-- **Polynomial Balog–Szemerédi–Gowers**, in the symmetric form used in the paper's proof of
Lemma 9.1 (Step 2: "the Balog–Szemerédi–Gowers theorem with polynomial bounds [Tao–Vu, Additive
Combinatorics, Theorem 2.29] gives `B ⊆ U` with `n = |B| ≥ K'^{-C}|U|` and `|B − B| ≤ K'^C n` for
an absolute `C`"): if `E(U) ≥ |U|³/K'` with `K' ≥ 1`, there is a nonempty `B ⊆ U` with
`|U| ≤ C K'^C |B|` and `|B − B| ≤ C K'^C |B|`. (Tao–Vu 2.29 gives `A', B' ⊆ U` with
`|A'|, |B'| ≫ K^{-1}|U|` and `|A' − B'| ≪ K^{O(1)}|U|`; the Ruzsa triangle inequality
`|A' − A'||B'| ≤ |A' − B'|²` turns this into the form above.) Stated for subsets of `ZMod p`,
all that is used; the leading constant `C` allows `K'` close to `1`. -/
def PolyBSG : Prop :=
  ∃ C : ℕ, ∀ (p : ℕ) (U : Finset (ZMod p)) (K' : ℝ), 1 ≤ K' → U.Nonempty →
    (U.card : ℝ) ^ 3 ≤ K' * (Finset.addEnergy U U : ℝ) →
      ∃ B ⊆ U, B.Nonempty ∧ (U.card : ℝ) ≤ C * K' ^ C * B.card ∧
        ((B - B).card : ℝ) ≤ C * K' ^ C * B.card

end Erdos10.E0

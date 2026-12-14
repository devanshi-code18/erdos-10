import E3.InputBC

/-!
# Named inputs (besides `BourgainChangCor45`)

* `Bound5 K C₀`: the report's survival bound (5) = paper (v22) eq. `eq:cong-survival`
  (Theorem `thm:cong-coprime`, Step 1). Owned by E0; a hypothesis here.
* `AtomLemma`: the subgroup atom lemma, paper Lemma `lem:atom`.
* `Mertens2`: Mertens' second theorem (classical; used through "Mertens' theorem" in the
  sources: S′ write-up §2 item 6, and the sum `∑ 1/q ≤ log(1/(1-ε')) + o(1)` in Theorem S).
-/

namespace E3

/-- `L(𝒫) = lcm_{p ∈ 𝒫} ord_p(2)`. -/
noncomputable def lcmOrd (P : Finset ℕ) : ℕ := P.lcm ord2

/-- The complete model: the number of residue tuples `c ∈ (ℤ/L)^K` (represented in
`Fin K → Fin L`) whose power sum `∑ 2^{c_i}` avoids the forbidden residue `r p` modulo every
`p ∈ 𝒫`. -/
noncomputable def completeAvoid (K L : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Fin K → Fin L => ∀ p ∈ P, (∑ i, 2 ^ (c i : ℕ)) % p ≠ r p % p)).card

/-- **Bound (5)** (paper v22, `eq:cong-survival`, Theorem `thm:cong-coprime` Step 1; the
earlier report's "Probability of survival in the complete residue model"):
"Let `Z ≥ 3` and let `𝒫` be a set of odd primes with `d(p) ≤ Z`, with a forbidden residue at
each. Let `U` be the independent uniform law on all prime-power coordinates of `K` exponent
residues and `G` the event that the sum avoids every forbidden residue. Then
`U(G) ≥ (log 3Z)^{-C₀}`."

Formalization: by the Chinese remainder theorem the independent uniform law on the prime-power
coordinates `a mod ℓ^{v_ℓ(L)}` (`ℓ ∣ L`) of each exponent residue is the uniform law on
`ℤ/L`, `L = lcm_{p ∈ 𝒫} d(p)`; so `U(G) = completeAvoid K L 𝒫 r / L^K`. `𝒫` is finite
(every `p ∈ 𝒫` divides `2^{d(p)} - 1` with `d(p) ≤ Z`). The budget `K` is a parameter (the
paper fixes an even `K`; `bound5_mono` extends any instance to all larger budgets). -/
def Bound5 (K : ℕ) (C₀ : ℝ) : Prop :=
  ∀ Z : ℝ, 3 ≤ Z → ∀ (P : Finset ℕ) (r : ℕ → ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ Z) →
    Real.log (3 * Z) ^ (-C₀) * (lcmOrd P : ℝ) ^ K ≤ (completeAvoid K (lcmOrd P) P r : ℝ)

open Classical in
/-- **Subgroup atom lemma** (paper v22, Lemma `lem:atom`):
"For every fixed `A > 2` there are an even `K_A` and a constant `C_A` with the following
property. Let `p` be an odd prime, `H ⊆ 𝔽_p^*` a subgroup of size `d ≥ 2`, `K ≥ K_A` even, and
`X_1, …, X_K` independent with `X_i` uniform on a coset `x_i H`. Then for every `c ∈ 𝔽_p`,
`Pr(X_1 + ⋯ + X_K = c) ≤ 1/p + C_A d^{-A}`, and if `p ≥ d^{2A+2}` the term `1/p` may be
omitted."

Formalization: `Pr(∑ X_i = c) = #{h ∈ H^K : ∑ x_i h_i = c} / d^K`. -/
def AtomLemma : Prop :=
  ∀ A : ℝ, 2 < A → ∃ (K_A : ℕ) (C_A : ℝ), Even K_A ∧
    ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 → haveI : NeZero p := ⟨hp.ne_zero⟩;
    ∀ (G : Subgroup (ZMod p)ˣ), 2 ≤ Nat.card G →
    ∀ K : ℕ, K_A ≤ K → Even K → ∀ (x : Fin K → (ZMod p)ˣ) (c : ZMod p),
      ((Finset.univ.filter (fun h : Fin K → G =>
          ∑ i, (((x i * (h i : (ZMod p)ˣ) : (ZMod p)ˣ)) : ZMod p) = c)).card : ℝ)
          / (Nat.card G : ℝ) ^ K ≤ 1 / p + C_A * (Nat.card G : ℝ) ^ (-A) ∧
      ((Nat.card G : ℝ) ^ (2 * A + 2) ≤ p →
        ((Finset.univ.filter (fun h : Fin K → G =>
          ∑ i, (((x i * (h i : (ZMod p)ˣ) : (ZMod p)ˣ)) : ZMod p) = c)).card : ℝ)
          / (Nat.card G : ℝ) ^ K ≤ C_A * (Nat.card G : ℝ) ^ (-A))

/-- **Mertens' second theorem** (F. Mertens, J. reine angew. Math. 78 (1874)): there are
constants `B` (the Meissel–Mertens constant) and `C` such that for all real `x ≥ 2`,
`|∑_{p ≤ x} 1/p − log log x − B| ≤ C / log x`. -/
def Mertens2 : Prop :=
  ∃ B C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log x) - B|
      ≤ C / Real.log x

end E3

import E3.Inputs

/-!
# Statements of Theorems S, S′, S″ (paper v22, Theorems `thm:barriers-S`, `thm:barriers-Sprime`)

`H = ⌊log₂ n⌋`; the box is `[0,H)^K` (Theorem S) or `[0,E)^K` with `E = H − 3 − ⌈log₂ K⌉`
(Theorems S′, S″). A tuple `a` *avoids* `q` (with forbidden residue `r q`) if
`∑_i 2^{a_i} ≢ r_q (mod q)`.
-/

namespace E3

/-- Number of tuples `a ∈ [0,H)^K` with `∑_i 2^{a_i} ≢ r_q (mod q)` for every `q ∈ P`. -/
noncomputable def boxSurvivors (K H : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) : ℕ :=
  (Finset.univ.filter (fun a : Fin K → Fin H => ∀ q ∈ P, (∑ i, 2 ^ (a i : ℕ)) % q ≠ r q % q)).card

/-- **Theorem S** (paper v22, Theorem `thm:barriers-S`, "coverings whose small orders share a
short period"): "For every `A ≥ 1` there are `K`, `ε' > 0` and `c ∈ (0, 1/C₀)`, with `C₀` the
constant of (5), such that for all large `H = ⌊log₂ n⌋` the following holds. Let `P` be a set of
odd primes with `∏_{q∈P} q ≤ 2^{AH}` and arbitrary residues `r_q`, and suppose every `q ∈ P`
satisfies either (i) `ord_q(2) ∣ Q` for one integer `Q` with `log Q ≤ (log H)^c`, or
(ii) `ord_q(2) ≥ H^{1-ε'}`. Then at least `H^K (log 3Q)^{-C₀}/2` tuples
`(a_1, …, a_K) ∈ [0,H)^K` satisfy `∑_i 2^{a_i} ≢ r_q (mod q)` for every `q ∈ P`."
(`Q ≥ 1`; `P` finite, as `∏ q ≤ 2^{AH}`.) -/
def TheoremS (C₀ : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ (K : ℕ) (ε' c : ℝ), 0 < ε' ∧ 0 < c ∧ c < 1 / C₀ ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
    ∀ (P : Finset ℕ) (r : ℕ → ℕ) (Q : ℕ), (∀ q ∈ P, q.Prime ∧ q ≠ 2) →
      (∏ q ∈ P, (q : ℝ)) ≤ 2 ^ (A * H) → 0 < Q → Real.log Q ≤ Real.log H ^ c →
      (∀ q ∈ P, ord2 q ∣ Q ∨ (H : ℝ) ^ (1 - ε') ≤ ord2 q) →
      (H : ℝ) ^ K * Real.log (3 * Q) ^ (-C₀) / 2 ≤ boxSurvivors K H P r

end E3

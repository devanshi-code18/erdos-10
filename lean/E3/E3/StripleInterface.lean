import E3.Sprime

/-!
# Theorem S‴ (`thm:barriers-Striple`, periodic middles): interface for the pieces

Paper v26: "Fix `c' ∈ (0,1/3)`, `η ∈ (0,1)` and `ε > 0`. There is an even `K = K(η,ε)` such that for
every `A ≥ 1` and `H ≥ H₀(A,η,ε,c')` the following holds. Let `P` be a set of odd primes with
`∏_{q∈P} q ≤ 2^{AH}`, each of order at most `Z₁`, or at least `H^η`, or in `(Z₁,H^η)` and dividing one
integer `P_mid ≤ H^{1-ε}` (the middle primes, of arbitrary reciprocal mass). Then for every choice of
residues at least `c E^K/log H` tuples in `[0,E)^K` avoid every `q ∈ P`, with `c = c(η,K) > 0`."
(The middle orders divide `P_mid`, so the middle avoidance `Mid` depends only on the exponents modulo
`P_mid`.)

Single box parameter `N` (box `[0,N)^K`), as in `SprimeCore`; the statement with `E` follows as for S′.

| piece | owner | statement |
|---|---|---|
| (1) head sandwich with the periodic middle factor; box transport of `G·Mid`; mixed counts | X1 | `HeadMidBox` (may assume `MidTail`) |
| (2) Lemma T on cells modulo `lcm(m_j, P_mid)` (period-reduced Bourgain–Chang) | E6 | `MidTail` |
| (3) near-middle tails: relative order `< N^{η/2}` have reciprocal mass `≤ N^{-η/8}` | E0 (proposed) | `NearMidMass` |
| assembly (S′ core skeleton) | E3 | `StripleCore` from the three |
-/

namespace E3

namespace S3

open Finset Real

/-- Middle prime for `P_mid`: order in `(Z₁, N^η)` dividing `P_mid`. -/
def IsMidP (c' η : ℝ) (N Pmid q : ℕ) : Prop :=
  q.Prime ∧ q ≠ 2 ∧ MS.Z1 c' N < ord2 q ∧ (ord2 q : ℝ) < (N : ℝ) ^ η ∧ ord2 q ∣ Pmid

/-- Relative order of `2` modulo `p` with respect to `P_mid`: `ord_p(2)/gcd(ord_p(2), P_mid)`. -/
noncomputable def relOrd (p Pmid : ℕ) : ℕ := ord2 p / Nat.gcd (ord2 p) Pmid

/-- Tail prime of large relative order: `p ≤ A₁N`, `ord_p(2) ≥ N^η`, `relOrd ≥ N^{η/2}`. -/
def IsTailP (η A₁ : ℝ) (N Pmid p : ℕ) : Prop :=
  p.Prime ∧ (p : ℝ) ≤ A₁ * N ∧ (N : ℝ) ^ η ≤ ord2 p ∧ (N : ℝ) ^ (η / 2) ≤ relOrd p Pmid

/-- **(1) Head and periodic middle in the box (X1).** For heads `P₀` (orders `≤ Z₁`), middle primes `M`
(orders in `(Z₁, N^η)` dividing `P_mid ≤ N^{1-ε}`) and tail sets `J` of at most `r` primes of large
relative order, with their own targets: the box mean of `1_G 1_Mid` is the complete-model probability
`U(G ∩ Mid) = headProb K (P₀ ∪ M) t` up to `(log N)^{-3}`, and the mixed box count factors over `N_J`
with error `(log N)^{-3}/N_J`. `K₀` does not depend on `A₁`. -/
def HeadMidBox : Prop :=
  ∀ c' η ε : ℝ, 0 < c' → c' < 1 / 3 → 0 < η → η < 1 → 0 < ε → ε < 1 → ∀ r : ℕ,
  ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → Even K → ∀ A₁ : ℝ, 1 ≤ A₁ → ∃ H₀ : ℝ, ∀ N : ℕ, H₀ ≤ N →
  ∀ (P₀ M J : Finset ℕ) (Pmid : ℕ) (t tJ : ℕ → ℕ), 1 ≤ Pmid → (Pmid : ℝ) ≤ (N : ℝ) ^ (1 - ε) →
    (∀ p ∈ P₀, MS.IsHead c' N p) → (∀ q ∈ M, IsMidP c' η N Pmid q) → J.card ≤ r →
    (∀ p ∈ J, IsTailP η A₁ N Pmid p) →
    |boxMean K N (fun x => avoidI P₀ t x * avoidI M t x) - headProb K (P₀ ∪ M) t|
        ≤ Real.log N ^ (-3 : ℝ) ∧
    |boxMean K N (fun x => avoidI P₀ t x * avoidI M t x * xS J tJ x)
        - boxMean K N (fun x => avoidI P₀ t x * avoidI M t x) / MS.NJ J|
        ≤ Real.log N ^ (-3 : ℝ) / MS.NJ J

/-- **(2) Lemma T on cells modulo `lcm(m_j, P_mid)` (E6).** For a tail set `J` of at most `r` primes of
large relative order with respect to `P_mid ≤ N^{1-ε}`, and any nonempty cell
`a_j ≡ b_j (mod lcm(m_j, P_mid))` with `m_j ≤ N^θ`: the conditional probability that every `p ∈ J` is
hit is `1/N_J + O(N^{-L₀})`. `K₀` does not depend on `A₁`. -/
def MidTail : Prop :=
  ∀ η ε : ℝ, 0 < η → η < 1 → 0 < ε → ε < 1 → ∀ (r : ℕ) (L₀ : ℝ),
  ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → Even K → ∃ θ : ℝ, 0 < θ ∧ ∀ A₁ : ℝ, 1 ≤ A₁ →
  ∃ H₀ : ℝ, ∀ N : ℕ, H₀ ≤ N →
  ∀ (J : Finset ℕ) (tJ : ℕ → ℕ) (Pmid : ℕ) (m bv : Fin K → ℕ),
    1 ≤ Pmid → (Pmid : ℝ) ≤ (N : ℝ) ^ (1 - ε) → J.card ≤ r → (∀ p ∈ J, IsTailP η A₁ N Pmid p) →
    (∀ j, 1 ≤ m j ∧ (m j : ℝ) ≤ (N : ℝ) ^ θ) →
    (MS.cellBox K N (fun j => Nat.lcm (m j) Pmid) bv).Nonempty →
    |MS.cellBoxMean K N (fun j => Nat.lcm (m j) Pmid) bv (xS J tJ) - 1 / MS.NJ J| ≤ (N : ℝ) ^ (-L₀)

open Classical in
/-- **(3) Near-middle tails (E0, proposed).** Primes `q ≤ A₁N` with `ord_q(2) ≥ N^η` but relative order
`< N^{η/2}` (so `gcd(ord_q(2), P_mid) > N^{η/2}`) have reciprocal mass at most `N^{-η/8}`. -/
def NearMidMass : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∀ A₁ : ℝ, 1 ≤ A₁ → ∃ H₀ : ℝ, ∀ N : ℕ, H₀ ≤ N →
  ∀ (P : Finset ℕ) (Pmid : ℕ), (∀ q ∈ P, q.Prime ∧ q ≠ 2) → 1 ≤ Pmid → Pmid ≤ N →
    (∑ q ∈ P.filter (fun q : ℕ => (q : ℝ) ≤ A₁ * N ∧ (N : ℝ) ^ η ≤ ord2 q ∧
        (relOrd q Pmid : ℝ) < (N : ℝ) ^ (η / 2)), (1 : ℝ) / q) ≤ (N : ℝ) ^ (-(η / 8))

/-- **Theorem S‴, core form** (single box parameter `N`). -/
def StripleCore : Prop :=
  ∀ c' η ε : ℝ, 0 < c' → c' < 1 / 3 → 0 < η → η < 1 → 0 < ε → ε < 1 →
  ∃ K : ℕ, Even K ∧ ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (P : Finset ℕ) (r : ℕ → ℕ) (Pmid : ℕ), (∀ q ∈ P, q.Prime ∧ q ≠ 2) →
      (∏ q ∈ P, (q : ℝ)) ≤ 2 ^ (A * N) → 1 ≤ Pmid → (Pmid : ℝ) ≤ (N : ℝ) ^ (1 - ε) →
      (∀ q ∈ P, (ord2 q : ℝ) ≤ MS.Z1 c' N ∨ (N : ℝ) ^ η ≤ ord2 q ∨
        (MS.Z1 c' N < ord2 q ∧ (ord2 q : ℝ) < (N : ℝ) ^ η ∧ ord2 q ∣ Pmid)) →
      c * (N : ℝ) ^ K / Real.log N ≤ boxSurvivors K N P r

end S3

end E3

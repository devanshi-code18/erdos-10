import Mathlib

/-!
# Paper v22, Proposition 10.17 `prop:barriers-adversarial` (adversarial residues at three powers)

`E_3(H)`: triples `a < b < c < H` of distinct exponents. An assignment `β` forbids one residue
`β q (mod q)` for every odd prime `q ≤ cH`; a triple is covered if `2^a + 2^b + 2^c ≡ β q (mod q)`
for some such `q`. The paper's statement is a local-search upper bound on the minimum uncovered
share: some assignment leaves `0.196` (`c = 1`), `0.145` (`c = 2`) at `H = 30` and `0.172`, `0.136`
at `H = 60`. `adversarial_*` exhibit assignments (found by an independent coordinate-ascent search,
120 restarts) and count their uncovered triples exactly: `797/4060 = 0.1963`, `588/4060 = 0.1448`,
`5898/34220 = 0.1724`, `4657/34220 = 0.1361`, each rounding to the paper's value. The comparison with
random residues (the factor 1.6–1.9) is a statistical observation and is not formalized.
-/
namespace Erdos10.E2.Adversarial

/-- Triples `a < b < c < H`. -/
def triples (H : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range H).flatMap fun a => (List.range H).flatMap fun b => (List.range H).filterMap fun c =>
    if a < b ∧ b < c then some (a, b, c) else none

/-- Odd primes `≤ n`. -/
def oddPrimes (n : ℕ) : List ℕ := (List.range (n + 1)).filter fun q => 3 ≤ q ∧ Nat.Prime q

/-- Number of uncovered triples for the assignment `β` (given as a list of pairs `(q, β q)`). -/
def uncovered (H : ℕ) (P : List ℕ) (β : List (ℕ × ℕ)) : ℕ :=
  ((triples H).filter fun t =>
    P.all fun q => (2 ^ t.1 % q + 2 ^ t.2.1 % q + 2 ^ t.2.2 % q) % q != (β.lookup q).getD 0).length

/-- `β` assigns a residue in `[0, q)` to every prime of `P`, and to nothing else. -/
def Assigns (P : List ℕ) (β : List (ℕ × ℕ)) : Prop :=
  β.map Prod.fst = P ∧ ∀ x ∈ β, x.2 < x.1

instance (P : List ℕ) (β : List (ℕ × ℕ)) : Decidable (Assigns P β) := by
  unfold Assigns; infer_instance

/-- The assignment for `H = 30`, `c = 1`. -/
def beta_30_1 : List (ℕ × ℕ) := [(3, 1), (5, 1), (7, 0), (11, 7), (13, 4), (17, 1), (19, 14), (23, 0), (29, 0)]

/-- The assignment for `H = 30`, `c = 2`. -/
def beta_30_2 : List (ℕ × ℕ) := [(3, 1), (5, 1), (7, 0), (11, 6), (13, 4), (17, 1), (19, 2), (23, 7), (29, 3), (31, 7), (37, 13), (41, 23), (43, 32), (47, 6), (53, 36), (59, 55)]

/-- The assignment for `H = 60`, `c = 1`. -/
def beta_60_1 : List (ℕ × ℕ) := [(3, 1), (5, 1), (7, 0), (11, 7), (13, 10), (17, 1), (19, 12), (23, 0), (29, 0), (31, 21), (37, 17), (41, 40), (43, 8), (47, 36), (53, 11), (59, 31)]

/-- The assignment for `H = 60`, `c = 2`. -/
def beta_60_2 : List (ℕ × ℕ) := [(3, 1), (5, 1), (7, 0), (11, 10), (13, 2), (17, 1), (19, 13), (23, 0), (29, 9), (31, 22), (37, 23), (41, 40), (43, 8), (47, 33), (53, 4), (59, 52), (61, 52), (67, 50), (71, 34), (73, 0), (79, 36), (83, 23), (89, 44), (97, 54), (101, 0), (103, 0), (107, 33), (109, 108), (113, 4)]

theorem adversarial_30_1 :
    Assigns (oddPrimes 30) beta_30_1 ∧ (triples 30).length = 4060 ∧
      uncovered 30 (oddPrimes 30) beta_30_1 = 797 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

theorem adversarial_30_2 :
    Assigns (oddPrimes 60) beta_30_2 ∧ (triples 30).length = 4060 ∧
      uncovered 30 (oddPrimes 60) beta_30_2 = 588 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

theorem adversarial_60_1 :
    Assigns (oddPrimes 60) beta_60_1 ∧ (triples 60).length = 34220 ∧
      uncovered 60 (oddPrimes 60) beta_60_1 = 5898 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

theorem adversarial_60_2 :
    Assigns (oddPrimes 120) beta_60_2 ∧ (triples 60).length = 34220 ∧
      uncovered 60 (oddPrimes 120) beta_60_2 = 4657 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

/-- The shares round to the paper's values `0.196, 0.145, 0.172, 0.136`. -/
theorem shares :
    ((0.1955 : ℚ) ≤ 797 / 4060 ∧ (797 : ℚ) / 4060 < 0.1965) ∧
    ((0.1445 : ℚ) ≤ 588 / 4060 ∧ (588 : ℚ) / 4060 < 0.1455) ∧
    ((0.1715 : ℚ) ≤ 5898 / 34220 ∧ (5898 : ℚ) / 34220 < 0.1725) ∧
    ((0.1355 : ℚ) ≤ 4657 / 34220 ∧ (4657 : ℚ) / 34220 < 0.1365) := by
  norm_num

end Erdos10.E2.Adversarial

# Referee verdicts: G1 milestone 2 (bundle [internal])

Independent hostile referee, 2026-12-13. **Verdicts: (1) GAP, (2) GAP (fixable), (3) GAP. Nothing FALSE.** In each item the computation is right; the stated consequence is broader than what is proved.

## (1) Level-of-distribution cap: GAP
- **The lemma is SOUND.** For d > 2|A| one has |A_d − |A|/d| ≥ |A|/d: if A_d = 0 the term equals |A|/d, and if A_d ≥ 1 it is ≥ 1 − |A|/d > |A|/d. Summing gives the stated bound.
  - I checked it on 300 random sets.
  - Precise form: for any fixed log-power saving, the ℓ¹ level is ≤ 2|A|(1+o(1)). The displayed "− 1" version only bites for D > 2e·|A|, but the termwise bound already gives the 2|A| cap.
  - For the cube, the ℓ¹ level is therefore ≲ 2L^k/k!, so any ℓ¹-based route gets roughness at most L^{k/2}.
- **The inference "so any β-sieve route tops out at (log n)^{O(k)}" does not follow.** The β-sieve and weighted sieves need only the signed remainder Σ_d λ_d^± r_d (Iwaniec's well-factorable form), not Σ_d |r_d|.
- **Counterexample to the inference pattern.** Take A = (x − x^θ, x] with θ ≤ 1/2, so |A| = x^θ.
  - The same lemma gives ℓ¹ level ≤ 2x^θ.
  - Yet these results detect P₂ in A, which needs sieve level ≈ x^{0.51} (degree below 2 − δ₂): Chen (θ = 1/2, then 0.477), Halberstam–Heath-Brown–Richert (0.455), and Iwaniec–Laborde (0.45, Ann. Inst. Fourier 31 (1981) 37–56).
  - The method is a "non-trivial treatment of double sums of error terms" by Fourier expansion of the errors and van der Corput (Iwaniec–Laborde §1).
- **What survives.** The cap holds for routes that consume an absolute-value remainder hypothesis. Whether Chen-type cancellation in Σλ_d r_d exists on cubes is open and is not addressed.
- **Fix.** Restrict the claim to ℓ¹-remainder routes.

## (2) Parseval cluster obstruction: GAP (fixable)
- **The computation is right, with one slip.** In the lower-support mass, the e' = 1 term is |Ĥ(0)|² = 1, not 1/t.
  - Corrected bound: primitive mass ≥ (e − Σ_{1<e'<e, e'|e} e')/t − 1. Since e/t ≫ 1, the conclusion max_{supp v = e} |Ĥ(v)| ≫ t^{−1/2} is unchanged.
  - Numerical check at e = 23·89 (both of order 11): primitive mass 176.91, matching the exact value (2047 − 112)/11 + 1; max |Ĥ| = 0.727 ≥ 11^{−1/2}.
- **The gap.** The universal claim "no multi-prime Fourier bound uniform in the number of prime factors holds" needs clusters of r > 1/(2δ) primes sharing one exact order t, for arbitrarily small δ, i.e. for unbounded r.
  - Unbounded ω of the primitive part of Φ_t(2) is not shown, and to my knowledge it is not known.
  - Known clusters are small. For example t = 29 gives 233·1103·2089, which refutes only uniform bounds with δ ≳ 0.08, not Bourgain-scale δ.
- **Fix.** Either state the obstruction conditionally, or prove a mixed-order variant.
  - Candidate: e = Π p_d over Zsigmondy primes p_d for all divisors d of a T with many large prime factors. Then H has order T and log e ≥ (τ(T)/2)·log T.
  - The primitive mass is given exactly by Σ_{e'|e} μ(e/e') e'/ord_{e'}(2), and it should stay ≈ e/T.
  - Numerical evidence: e = 2^15 − 1 = 7·31·151, with orders 3, 5, 15. Primitive mass is 1805 ≈ 0.83·e/T, and max |Ĥ| = 0.79 ≥ 15^{−1/2}.
  - This variant needs a written proof.

## (3) Transfer cap: GAP
- **The arithmetic is SOUND.**
  - Bazzi–Razborov gives k = O(log²(m/ε)) = O((log Z)²), hence the proved Z = exp(c·√(log E)).
  - Here log m ≍ log Z and log(1/ε) ≍ log log Z. A lower bound k ≳ log m·log(1/ε), together with the transfer constraint 2^{O(k)} ≤ E, gives log Z ≲ log E / log log E, i.e. Z ≤ exp(O(log log n / log log log n)).
- **The citation checks.** Tal (CCC 2017) attributes to Mansour, in Luby–Velickovic (1996), a (log^{d−1} m · log(1/ε))-wise independent distribution that does not ε-fool some depth-d circuit of size m.
- **Gap (i): worst case versus the actual family.** That result is a worst-case existence statement: some circuit, some distribution, failure direction unspecified.
  - The transfer needs lower-fooling of the specific residue-avoidance CNFs: one clause block per prime, each a function of K-fold sums of powers of 2 mod p.
  - No Mansour-type hard instance is shown inside this family.
- **Gap (ii): the short-exponent law is stronger than k-wise independence.** LP duality ties degree-k sandwiching to fooling by every k-wise independent bit distribution.
  - But the short-exponent law matches the complete model on every monomial whose moduli are ≤ E, whatever its bit degree.
  - A sandwich LP that bounds moduli instead of degree is outside the Mansour/Luby–Velickovic bound.
- **What survives.** The cap holds for the generic route that uses only clause count, width and error, which is what the bundle's own phrase "generic bounded independence" says. It is not a cap on bounded-degree transfer for this CNF as such.
- **Fix.** State it as a cap on size-only fooling arguments.

## Checks
- Lemma (1) on random sets and on a real cube (k = 2, |A| = 782).
- Exact Fourier masses for e = 23·89, 7·73, 31·151, 3·5·17 and 2^15 − 1.
- Source checks: Iwaniec–Laborde §1 for the short-interval P₂ history; Tal (CCC 2017) for the Luby–Velickovic citation.
- All of these are finite.

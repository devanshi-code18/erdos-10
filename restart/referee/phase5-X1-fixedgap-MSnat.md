# Referee report: X1's fixed-gap MS♮ candidate (Erdős #10, private)

Source: an internal note (phase5/X1/MSnat_fixedgap_candidate.md).

Context:
- Inputs taken as proved: the head floor c_h V ≤ U(G) ≤ C_h V and the MS′ local deletion (both refereed SOUND in 1701899967982187); the atom lemma; BGK; Bourgain's composite-modulus bound (Kim, Theorem 2.3, checked against the source); Bourgain–Chang for boundedly many prime factors; the S′ Bazzi–Razborov head sandwich.
- Everything new was re-derived by hand. The proof is purely analytic, so no numerical check applies.

**Overall: SOUND. I found no gap.** NC_K follows at budget K = K(A): K grows with the bit budget A. Only modular noncovering follows, not prime remainders. There are four presentational fixes, listed at the end.

## Verdicts by step

| step | verdict | notes |
|---|---|---|
| Parameters (c, C′ before η; ω after η; K after the scales; Y after K) | SOUND | Quantifier order is consistent. κ = cη²/(4(C′+1)) is fixed before K. |
| Bad (smooth-heavy) middle primes | SOUND | Same Rankin bound as the refereed MS′; the mass beats every power of log H. |
| Graph and bound (1) on Δ | SOUND | Brun–Titchmarsh with p ≡ 1 mod ℓ; |I(q)| ≤ log H/log Y; sparse head budget O(ℓ^{−3}). |
| Pointwise bracket from recursion (2) | SOUND | See "Pointwise bracket" below. |
| Supports (3) and coefficients | SOUND | See "Supports and coefficients" below. |
| Reference expectation (two cutoffs, graph) | SOUND | See "Reference expectation" below. |
| Complete moments (4), (5) | SOUND | See "Complete moments" below. |
| **Mixed tail lemma (6), unbounded degree** | **SOUND** | The key new idea; see below. |
| C₀ (number of Bourgain–Chang factors) after freezing | SOUND, bounded | At most r + ⌈a/ω⌉ factors. |
| **Box decoupling of frozen small primes** | **SOUND** | See below. F3's box-deletion failure does not apply. |
| Box means and aperture (transport) | SOUND | See "Box means" below. |
| Mixed estimate with the head; restoring G | SOUND | See "Mixed estimate with the head" below. |
| Final assembly (sparse middle, tail Bonferroni, big primes) | SOUND, with the scope note on K = K(A) | See below. |

## Pointwise bracket

- The least-hit identity F(V) = 1 − Σ_q x_q F(V_{<q}) holds.
- Its pruned form adds R(V) = Σ_q x_q[F(V_{<q}∖N(q)) − F(V_{<q})]. Since F(A∖N) − F(A) ≤ #(hits in A∩N), we get 0 ≤ R(V) ≤ Σ_{edges ⊂ V} x_{pq}.
- Both gates omit children only at the testing parity, so every omitted term has the same sign. The R-terms at the wrong-sign prefixes are replaced by their edge-sum bounds.
- Bad primes: 1_{avoid Q} ≥ 1_{avoid Q_g} − Σ_bad x_q, so subtracting the bad singletons keeps w⁻ below.

## Supports and coefficients

- The global gate gives ∏q ≤ D₀X² < H^a, using a₀ + 2bη < a.
- The small gate gives ∏_{q≤x} q ≤ D_s x² < H^{η/4}, using ω < η/32.
- A correction monomial determines its prefix: the edge is its two smallest primes. Coefficients are therefore ≤ 1 and there are ≤ H^a monomials. Degree is unbounded; (3) is the constraint that matters.

## Reference expectation

- Admission depends only on the chain, so the pruned retained chains are exactly the admitted independent chains. Dropped chains plus corrections cost ≤ ∏(1+1/q)·Σ_edges 1/(pq) ≪ (log H)^{1−c′}·Δ·log log H = o(Π) for B > 10.
- Global-gate boundary: O(e^{−a₀/(bη)})V, by the fundamental lemma in dimension 1 with large fixed s.
- Small-gate boundary: relax the global constraint (all boundary terms are ≥ 0) and factor out the high prefix. This gives ∏_{x<q<X}(1+1/q)·O(e^{−η/(8ω)})·V_low = O((bη/ω)² e^{−η/(8ω)})·V. Both are made ≪ κ/C′.

## Complete moments (4), (5)

- Independent S have disjoint I(q), so given the outside blocks the tests are independent. Each has probability 1/q + O(q^{−3}), since the free subgroup has order R_q ≥ q^{1/(2b)}.
- Strong/weak split, for each head prime p:
  - Strong tests satisfy gcd(R_q, d_p) > d_q^{1/4} > Z^{1/4}. These gcds are coprime and their product divides d_p ≤ Z, so there are ≤ 3 strong tests and ∏q < d_p^{4b}.
  - Weak tests keep a free coset of order ≥ d_q^{1/4}.
  - Joint Fourier on ≤ 5 primes for dense p. For sparse p, the atom bound d_p^{−D_h} with D_h > 4b + 4.
- (5) then follows: U(1_G x_S) = U(G)p_S + O(p_S(|S|Δ + 1/Z)), with error sum o(Π).

## Mixed tail lemma (6) and decoupling of frozen primes

Fourier on n = N_{S′}N_J:
- Frequencies with ξ_J = 0 give exactly L(x_{S′}|cell)/N_J.
- The rest are bounded by max over ξ with ξ_J ≠ 0 of Π_j |E[e(θ2^{a_j})|cell]|. The 1/n normalisation absorbs the number of frequencies, so the bound is independent of |S′|.

For one coordinate:
- Condition on a mod M, where M = lcm(cell modulus H^{o(1)}, d_q for active small q (≤ H^{η/4}), absorbed large q (each factor < H^χ, at most B₁ of them, χB₁ < η/12)). So M < H^{η/2}.
- The small-prime phases become constants. No decoupling is needed: the main term is computed in the same law (box or complete), not compared across laws.
- The remaining conductor has:
  - ≤ r + ⌈a/ω⌉ prime factors, each ≥ H^{min(ω,η)} ≥ m′^{ω/(a+r+1)};
  - local orders of 2^M ≥ H^{min(χ,η/2)}. For tail primes, d_p/gcd(d_p, M) ≥ H^η/M ≥ H^{η/2}, **whatever d_p shares with middle periods**: this is how aliased tail orders are handled. Only incremental orders are charged to M, which stays small thanks to the second cutoff.
  - box length E/M ≥ H^{1−η/2}.
- The frequency stays primitive: ξ_p·2^c is a unit.
- So Bourgain–Chang applies with fixed exponents. The complete case uses Kim's Theorem 2.3 for ⟨2^M⟩ mod m′, of order ≥ max local order.
- This gives |E| ≤ H^{−δ₀} uniformly in the conditioning, and K ≥ L₀/δ₀ finishes.

Why F3's box-deletion failure does not apply: the box is never asked for CRT-block independence.
- Means are transported by period counting.
- Mixed estimates are proved inside the box by (6).
- G → G_S is handled by the union bound 1_{G_S∖G} ≤ Σ_p 1_{B_p}, applied term by term.

## Box means

- Every non-mixed term (head monomial or B_p, times x_S) depends on a_j modulo ≤ H^{a+o(1)}. Box TV ≤ K·period/E.
- Summed over ≤ H^a supports and ≤ Z² = H^{o(1)} head primes, this is H^{2a−1+o(1)} = o(Π) because a < 1/2.
- (7): Θ ≥ 0 is outside-measurable, so U(Θx_S) ≤ Cp_S U(Θ) ≪ p_S(log H)^{−8}. It transfers to the box with the same period error.
- Hence floor, upper bound and aperture hold in the box. The box aperture's o(Π) error enlarges κ only negligibly.

## Mixed estimate with the head; restoring G

- Sandwich monomials are constant on cells mod H^{o(1)}. Multiply the pointwise sandwich by x_S 1_{A_J} ≥ 0 and apply (6) per monomial.
- Errors: L(Θx_S)/N_J (summable), plus H^{a−L₀+o(1)}. The latter is o(Π/N_J) uniformly over J, and summable over all J with |J| ≤ r, because L₀ > a + r + 3 > a + r + 1.
- Restoring G: B_p is a cell function mod d_p ≤ Z, so (6) applies on those cells. The box transport error divided by N_J is H^{2a−1+o(1)}/N_J.
- Corrections and bad singletons are bounded absolutely via (6) with no cell.

## Final assembly (sparse middle, tail Bonferroni, big primes)

- Odd r. Even depths use w⁻ and odd depths use w⁺ (valid since 1_G 1_{A_J} ≥ 0).
- Survivors ≥ cΠ(S_e − S_o) − κΠS_o − o(Π) ≥ cηΠ(7/8 − 1/(8(C′+1))).
- Here Π ≫ 1/(bη log H), because all dense head and middle primes are ≤ H^{bη}.
- Losses:
  - sparse middle primes: O(Z^{2−b});
  - big primes A′H < p ≤ H^{L₁}: one-prime Bourgain–Chang, total ≤ A/(A′ log₂H);
  - p > H^{L₁} with d_p ≥ H: total ≤ A/(L₁ log₂H);
  - H^η ≤ d_p < H: atom lemma with D > 2 + 2/η, total o(1/log H).
- **Scope note:** the survivor floor and the big-prime loss are both ≍ 1/log H. So L₁ must grow like A·b/c, and the K needed for Bourgain–Chang up to H^{L₁} then grows with A. The conclusion is: for every A there is K = K(A) such that no covering with modulus ≤ n^A blocks budget K. This differs from S′, where K = K(η) is independent of A. The earlier "fixed-gap MS♮ + S″ ⇒ NC_K" sketch has the same dependence. If "fixed K" must be uniform in A, that remains open.

## Fixes requested (presentational, no change to the proof)

1. In (6), say explicitly that when the progression length exceeds ord(2^M) mod m′, the sum splits into complete periods (Kim/Bourgain complete bound) plus one incomplete Bourgain–Chang sum.
2. State NC_K as "K = K(A)" and keep the noncovering-only disclaimer.
3. Make the uniformity of the o(·) terms over J explicit: they need L₀ > a + r + 1.
4. Note that the box aperture is κΠ + o(Π), so κ should be taken slightly below the target.

## Source check of the exponential-sum inputs (added after F3 red-team input)

Checked against the original texts, not against secondary statements:

| input | source statement | X1 use | verdict |
|---|---|---|---|
| BGK | Kowalski, arXiv 2401.04756, Thm 1.1: for a subgroup H ≤ F_p^× with \|H\| ≥ p^γ, \|Σ_{x∈H} e(ax/p)\| ≪_γ \|H\|p^{−ν(γ)} for a ≠ 0 | single middle tests on free cosets of order ≥ q^{1/(2b)} (or q^{1/(4b)} for weak tests); a coset only rescales a | matches |
| Bourgain, arbitrary modulus | Kim, arXiv 1509.03768, Thm 2.3: \|H\| > n^ε gives max over (m,n)=1 of \|Σ_{a∈H} e(ma/n)\| < n^{−δ}\|H\|, any n ≥ 1 | complete-model (6); the fixed-factor joint bounds in (4), which may involve small head primes | matches; no large-prime hypothesis needed |
| Bourgain–Chang (C. R. 339 (2004)), Thm 2.5 | q = ∏p_i^{α_i} with Σα_i < C and every **p_i > q^{ε₀}** (hypotheses (1)–(2) of the Note); O_p(θ) > q^ε for all p \| q; t > q^ε. Conclusion: max over a ∈ Z_q^* of \|Σ_{s≤t} e_q(aθ^s)\| < C t q^{−δ}, with no upper limit on t | box (6) on the remaining conductor m′ | hypotheses hold: m′ squarefree with ≤ r+⌈a/ω⌉ primes; each prime ≥ H^{min(ω,η)} ≥ m′^{ω/(a+r+1)}; local orders of 2^M ≥ H^{min(χ,η/2)}; t ≥ H^{1−η/2} |
| Bourgain–Chang GAFA preprint, Cor 4.5 (range-corrected, paper v25 Lemma barriers-BC) | (a) for N^δ < t ≤ T = ord_N θ, sums < t^{1−ε}; (b) for every t, \|Σ_t\|/t ≤ 2 min(T,t)^{−ε} + N^δ/t | same; t = E/M can exceed T | (b) gives saving ≤ 2·H^{−ε·min(χ,η/2)} + H^{(a+r)δ−1+η/2}, a fixed power of H. **SOUND with the period-reduced form; not with (a) alone** |
| GAFA Thm 4.7 | few prime factors, \|H\| = q^δ gives \|Σ_{x∈H} e_q(ξx)\| < q^{−ε}\|H\| | alternative citation for the complete case | matches |

Consequences:
- F3 point 4 is confirmed and satisfied. The Note requires p_i > q^{ε₀}; this is automatic here, and it also follows from ord_p θ > q^ε since p > ord_p θ.
- X1 must cite Cor 4.5 in its period-reduced form (v25 Lemma barriers-BC(b)) or C. R. Thm 2.5. Uncorrected Cor 4.5 does not cover box lengths beyond the order.
- Also apply F3 point 3: absorption is done per exponent j, with its own cell modulus M_j and frozen modulus M (the ξ-dependent active set is common to all j). The bound is per j, so nothing changes.
- F3 points 1, 2 and 5 match my fixes and remain presentational. Point 1 (three strong tests, not four) is already in my table.

None of this changes the verdict: **SOUND**.

## What this gives

If these external inputs are accepted as stated, the result is an unconditional fixed-budget modular noncovering theorem: for every A there is K(A) such that every set of odd primes with ∏p ≤ 2^{AH}, under every residue assignment, leaves ≫ H^K/log H tuples with Σ2^{a_i} avoiding every forbidden residue. It says nothing about primality of the remainders.

Recommendation: before any claim leaves the team, get a second independent referee on (6) and the two-cutoff boundary estimate. Those are the new devices, and the conclusion is strong.

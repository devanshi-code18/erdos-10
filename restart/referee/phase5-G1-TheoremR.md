# Referee verdicts: G1 phase 5, Theorem R, assembled write-up (an internal note)

Independent hostile referee, 2026-12-14. This follows my verdicts on milestone 1 ([internal]) and pieces 1–2 ([internal]).

**Bottom line: Theorem R holds as stated, at PROVED-sketch level, from these inputs:**
- (a) the subgroup atom lemma (report.md (2)), including its flattening branch for p ≥ d^{2A+2} with no lower bound on d;
- (b) the head law ν (report.md uniform congruence proof / A02 LOWER_TAIL.md): ν(G) ≥ 1/2 and the density bound (2/ρ_Q)·θ;
- (c) Bourgain's subgroup bound (J. Anal. Math. 97, restated in CRAS 344 Remark (2));
- (d) piece 1 (tail sieve), already SOUND;
- (e) the classical Selberg upper sieve, Brun–Titchmarsh and Mertens.

No GRH is needed. No section is FALSE. What remains is write-up, not mathematics: §5 U1's Selberg/Rankin merge must be written in full, and the Remarks below must be added.

**Summary**

| Section | Verdict |
|---|---|
| §0, (E3) unconditional | SOUND |
| §1–2, statement and parameter order | SOUND |
| §3, head inputs | SOUND as citations |
| §4, conditional upper sieve on A_p | SOUND (sketch) |
| §5 U1 | SOUND in structure; needs writing (GAP: write-up only) |
| §5 U2–U6 | SOUND |
| §6, assembly | SOUND |

## §0: (E3) unconditional (the key new step): SOUND
- **The atom lemma covers every d.** report.md (2) states: atom ≤ 1/p + C_A·d^{−A} for even K ≥ K_A, sums of K independent uniform elements of arbitrary cosets of a size-d subgroup.
  - p < d^{2A+2}: BGK.
  - p ≥ d^{2A+2}: flattening. Small d is absorbed into C_A.
  - So there is no lower bound on d relative to p.
- **I re-checked the flattening branch for small d** (d ≍ log p is our regime: p ≤ z ≤ e^{3cd}).
  - Each step (midlevel truncation, BSG, orbit Cauchy–Schwarz over H-dilates, Ruzsa triangle, scalar closure, ratio-set pivot, collision count) uses only that F_p is a field and that p ≥ n² (n ≤ d^{A+4δ}).
  - The number of doublings is bounded because the target is L > d^A, not L ≈ p. That is exactly why no p^ε lower bound appears, unlike BGK.
  - I found no step that fails for d ≈ log p.
  - Sanity check against the Mersenne case p = 2^d − 1: K-fold sums of powers of 2 have ≤ C_K ordered representations per integer, so the max atom is ≪ d^{−K}. Consistent.
- **Averaged over β it is correct.** Under uniform β, a_i = β_i + M·j_i is exactly uniform on [1, MJ]. So 2^{a_i} mod p is uniform on the full subgroup ⟨2⟩ of order d_p, up to TV ≤ d_p/E, and the lemma applies with the full order.
- **Sums:**
  - Σ 1/p over p with d_p < p^{ε′}, p > Y: ≪ Y^{−1+2ε′}, since at most x^{2ε′} such primes lie in (x, 2x].
  - C_A·Σ_{d>Y} d·d^{−A} → 0.
  - So E3 holds with o(1).
- **Remark to add.** This also supersedes the (E*)/(N*) discussion of pieces 1–2: T_k bounds are not needed.

## §1–2: statement and parameters: SOUND
- **Order of choices:** Q, then ρ_Q, then ε1, then ε = ε1²/40 and δ, then R′ = K* ≥ max(K_Q, K_A, 5/δ), then c. Consistent. The head bounds hold for every even K ≥ K_Q (monotonicity).
- **Sizes:**
  - M = e^{ψ(Y)}, with ψ(Y)/Y ≤ 1.04 (checked), so M ≤ E^{0.347} and J ≥ E^{0.653}.
  - Shifts ≤ R′·2^E ≤ n/4.
  - Exponents a_i ≥ 1, so odd n gives odd m, which handles p = 2. Even n: apply the odd case to n − 1 and add the term 2^0.

## §3: head (my item ii): SOUND as citations
- **(H1)** ν(G) ≥ 1/2, for any finite prime set, here H = the prime divisors of 2^M − 1. This is the uniform congruence theorem. 2^{a_i} ≡ 2^{β_i} mod q for q ∈ H, so G depends on β only.
- **(H2)** The density bound (2/ρ_Q)·θ(g) for functions of the coordinates ℓ | g: report.md states exactly this (small coordinates jointly have density ≤ 2/ρ_Q; each later coordinate has density ≤ (1 − δ_ℓ)^{−1}).
- **The uniform extension to all of (Z/M)^{R′} is harmless:** the extra coordinates are uniform and independent.

## §4: conditional upper sieve on A_p (my item i): SOUND (sketch)
- **Determinacy.** Given (β, j mod t_p), the event p | m is determined: 2^{M·j_i} mod p has period t_p.
- **Conditional level.** For spread d | P′_p with gcd(lcm t_d, t_p) = 1, CRT gives conditional uniformity of j_i mod lcm t_d, with TV ≤ lcm(t_d)·t_p/J ≤ D·z/J. Summed over the support: R′·D²·z/J ≤ E^{−0.219+c}. ✓
- **Lemma 1 conditional.** Bourgain's bound is uniform over cosets, so Lemma 1 holds conditionally. The flipped-sign stop tree (+ stops use |A_d|, − stops use ≥ 0) gives an upper bound. Lemmas 2–4 apply to subsets of P.
- **mass(P \ P′_p).**
  - Only primes ℓ > Y with ℓ | t_p matter, because every prime factor of t_q exceeds Y for q ∈ P.
  - Brun–Titchmarsh gives ≤ C·log log z·(log z/log Y)/Y = 3cC·(1 + o(1)).
  - So V′_p ≤ e^{O(c)}·V. ✓
- **Assembly inequality.** Pr(p|m, (m,P′_p)=1 | β) ≤ Pr(p|m | β)·V′_p·(1 + o(1)). ✓

## §5: union-bound primes (my items iii, iv)
**Key step: SOUND.** f(β) = Pr(p|m | β) depends only on β mod g_p, g_p = gcd(d_p, M): M·j_i mod d_p is uniform on g_p·Z/d_p up to TV t_p/J. So (H2) applies with θ(g_p) ≤ θ(F(p)). The uniform-β value is bounded by the atom lemma, as in §0.

**Coverage is complete.**
- Tail primes not in P have t_p > 1. They are either in excess (U2), have ω > W (U3), have d_p < p^{1/3} (U4), or have t_p < p^{ε1} with d_p ≥ p^{1/3} and no excess (U1).
- "No excess" makes every prime factor of t_p exceed Y. So p > Y^{1/ε1} in U1, which fixes the counterexample in my milestone-1 verdict (e.g. 1153 with t_p = 2 now falls in U2).

**U1 (Dickman mass): SOUND in structure. GAP: write-up only.**
- Checked:
  - F(p) ≥ g_p > p^{1/4} for ε1 ≤ 1/12.
  - (g, ℓ*) is determined by p; g ∈ (x^{1/4}/Y, x^{1/4}], and the modulus g·ℓ* ≤ x^{1/3} since x ≥ Y^{12}.
- Rankin merge: with σ = 1/log ℓ*, the product Π_{ℓ<ℓ*} [1 + (θ(ℓ)ℓ^σ − 1)/(ℓ − 1) + O(ℓ^{2σ−2})] is bounded absolutely, since Σ_{ℓ<ℓ*} σ·log ℓ/ℓ ≈ 1 and θ(ℓ) − 1 ≤ 2ℓ^{−1/4}.
- The ℓ*-sum: Σ_{ℓ*} (1/ℓ*)·exp(−a(1/t − 1)) ≈ ∫ e^{−as} ds/(1 + s) ≤ 1/a, with a = u/4 − 1. So there is no log log Y loss. The text's "C′" holds, even with an extra 1/a.
- The dyadic sum gives ≈ ∫_{1/ε1}^∞ e^{−u/4}/u du ≍ ε1·e^{−1/(4ε1)}. ✓
- To write out:
  - the dimension-2 Selberg bound on the progression with the exact-valuation and sifting conditions;
  - the θ expansion over primes > ℓ*, including the large-a tail;
  - uniformity of C_U in Q.
  - All routine.

**U2–U6: SOUND.**
- **U2:** Σ_ℓ 1/φ(q_ℓ) ≪ 1/(√Y·log Y), times log log z, which tends to 0.
- **U3:** 2^{−W}·(log E)^{O(1)} → 0, since W ≍ √(log E)/(log log E)².
- **U4:** the count ≤ (2x)^{2/3} with θ ≤ p^{η_Q/3} gives ≪ Y^{−1/4}.
- **U5:** p^{η−2} summed gives ≪ Y^{−1+η}; Σ_{d>Y} d^{1+η−6} ≪ Y^{−4+η}.
- **U6:** o(1).

## §6: assembly: SOUND
Pr_ν[G ∩ (m, P) = 1 ∩ no UB prime | m] ≥ ν(G)·V·(1 − o(1)) − Σ_{UB} E_ν[Pr(p|m, (m,P′_p)=1 | β)] ≥ V/2·(1 − o(1)) − e^{O(c)}·V·(1/100 + o(1)) ≥ V/4 > 0.

Every prime ≤ z is a head prime (all q ≤ Y are head primes), in P, or in UB. So some choice of K* = R′ exponents leaves m with no prime factor ≤ z = E^c ≍ (log n)^c.

## Status and novelty
- **Theorem R** (fixed budget, roughness (log n)^c): holds from inputs (a)–(e), PROVED-sketch. It improves exp(c√(log log n)).
- **The load-bearing new ingredient** is the atom lemma's small-d flattening branch. It was refereed SOUND elsewhere, and my re-check found no flaw. It deserves a dedicated hostile referee, because it is stronger than published small-subgroup energy bounds (it implies T_k(H) ≤ C_A·d^{2k−A} for p ≥ d^{2A+2}).
- **Erdős #10 itself is untouched.** This is roughness, not primality, within the ℓ¹ level cap (log n)^{O(k)}.

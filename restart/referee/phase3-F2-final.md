# Referee verdicts: F2 final (Erdős #10 phase 3)

**Inputs:**
- PROVED list: an internal note (P3, P4, P5);
- final bundle: an internal note, which contains sparse/SUMMARY.md and run_A.jsonl.
  - run_A.jsonl is byte-identical to the milestone-2 bundle [internal], which I had already verified.
- report: an internal note, for the §0.8 numerics.

**How I checked:** every deduction re-derived by hand, every number recomputed with my own code. RH and GRH (Dirichlet) are taken as available.

| item | verdict |
|---|---|
| P5 / §0.6: #{p < X : s_2(p) ≤ λ log2 X} ≥ X^{e_RH(λ)−ε} | **SOUND**; table reproduced |
| P4 / §0.5: E_k(X) ≪ X(log X)³2^{−k}, uniformly in k | **SOUND** |
| P3 / §0.3, including the generalization h + F_below/2 ≥ L/2 + 3 log2 L + C₀ | **SOUND** |
| §0 data, L = 3..6000: z ≤ 2, w ≤ 4; z = 0 ⟺ Mersenne, w = 2 ⟺ Fermat | **CHECKED** (independent verification, 0 failures) |
| §0.8 numerics: s(q) = log2(2(q² + (1−q)²)) | **CONFIRMED** (numerics only; the item itself is HYPOTHESIS-level) |

## P5 (§0.6). SOUND

**Proof check:**
- Windows [a_u, a_u + B) with a_u = 2^{L−1} + Bu, B ≍ X^θ, and u of weight (λ−θ/2−ε)L in the top (1−θ)L − 1 positions.
- There are 2^{(1−θ)H(a)L − O(log L)} such windows, with a = (λ−θ/2)/(1−θ) ≤ 1/2 ⟺ λ ≤ 1/2. They are disjoint and lie in [2^{L−1}, 2^L).
- RH (via Selberg, as in P1) leaves ≤ X^{1−2θ+ε} of them deficient; the strict constraint makes this a negligible fraction.
- Each good window holds ≫ X^θ/L primes. Hoeffding puts all but a fraction e^{−cL} ≪ 1/L of the residues at low-block weight ≤ (θ/2+ε)L, so (1−o(1)) of those primes have s_2(p) ≤ 1 + (λ−ε)L + εL.
- Total count: X^{θ + (1−θ)H(a) − ε}.
- Feasibility of the constraint is exactly λ > c* = 0.2368378.
- The zeros version is the same argument at n = 2^L − 1.

**Table** (my code: max over θ on a 2·10⁵-point grid in (0, 1/2]):

| λ | e_RH(λ), mine (optimal θ) | F2 | H(λ) |
|---|---|---|---|
| 0.237 | 0.6210 (0.379) | 0.621 | 0.7900 |
| 0.25 | 0.7276 (0.272) | 0.728 | 0.8113 |
| 0.26 | 0.7660 (0.234) | 0.766 | 0.8267 |
| 0.30 | 0.8606 (0.139) | 0.861 | 0.8813 |
| **0.33** | **0.9056** (0.094) | 0.906 | **0.9149** |
| **0.40** | **0.9700** (0.030) | 0.970 | **0.9710** |
| 0.45 | 0.9927 (0.007) | 0.993 | 0.9928 |

The spot checks asked for hold: 0.906 vs 0.915 at λ = 0.33, and 0.970 vs 0.971 at λ = 0.40.

## P4 (§0.5). SOUND

- If (n−2^k, n] contains a prime p, then n − p < 2^k, so s_2(n−p) ≤ k.
- Otherwise let p_j be the largest prime ≤ n. Then p_j ≤ n − 2^k and p_{j+1} > n, so g_j > 2^k and n ∈ [p_j + 2^k, p_{j+1}). That set has fewer than g_j elements.
- Hence E_k(X) ≤ Σ_{g_j > 2^k} g_j ≤ 2^{−k}Σ g_j² ≪ X log³X·2^{−k} (Selberg under RH), uniformly in k. This counts a superset of {f(n) > k}, so the upper bound is valid.
- Crossover with A02: X(log X)³2^{−k} < X·2^{−k/138.63} ⟺ k > (138.63/137.63)·3·log2 log X = 3.0218·log2 log X. This matches the report's 3.02, and 200·ln 2 = 138.63 matches its 138.6.

## P3 (§0.3) and its generalization. SOUND

**Base case** (h ≥ L/2 + 4 log2 L):
- The pieces are arithmetic progressions mod 2^K of length 2^h.
- Pointwise GRH gives ψ(I; 2^K, b) = |I|/2^{K−1} + O(2^{L/2}L²).
- With a main term of 2^{h+1}, the relative error is O(L^{−2}) for the ψ-sum and O(1/L) for the prime count (the fix from the earlier milestone is included).

**Generalization** (h + F_below/2 ≥ L/2 + 3 log2 L + C₀):
- B′ = the allowed odd residues mod 2^K, with |B′| = 2^{F_below}.
- Non-principal characters: by Cauchy–Schwarz with Parseval Σ_χ|B̂′(χ)|² = φ(2^K)|B′|, and pointwise GRH for each χ, (1/φ(q))·|Σ_{χ≠χ₀} B̂′(χ̄)E_χ(I)| ≤ |B′|^{1/2}·2^{L/2}L².
- Main term: |B′|·2^{h+1}. The ratio is 2^{h + F_below/2 + 1 − L/2}/L² ≥ L·2^{C₀+1}, i.e. relative error O(1/L).
- Principal character: its error is ≪ |B′|·2^{L/2}L²/2^{K−1}. Its ratio to the main term is ≪ 2^{L/2−K−h}L² ≤ 2^{L/2 − h − F_below}L², which is negligible because K + h ≥ h + F_below ≥ L/2 + 3 log2 L.
- Prime powers are ≪ 2^{L/2}, negligible against every piece's main term.
- Free bits above the block are enumerated, so each sub-piece has the same ratio.
- Ones cap: L − (h+F_below)/2 is maximised subject to h + F_below/2 ≥ L/2 at F_below = 0, h = L/2, giving 3L/4.

## §0 data (L = 3..6000). CHECKED independently

| check | result |
|---|---|
| Coverage | all 5998 lengths 3..6000 present; max z = 2, max w = 4 |
| Encoding | every witness has the claimed number of zeros/ones (wit_z = zero positions, wit_w = extra one positions), positions in [1, L−2], distinct |
| Exact bit length | every witness has exactly L bits |
| Primality, random sample | 60 lengths (45 uniform in 3..6000 plus 15 in 4000..6000), 120 witnesses. My own test: trial division to 3000, Miller–Rabin base 2 plus 2 random bases, my own strong Lucas–Selfridge. **0 failures** (107 s) |
| Minimality spot check | 8 random lengths with z = 2 and 8 with w = 4 (L ≤ 1200): every 1-zero (resp. 3-one) candidate fails a strong-pseudoprime test or has a small factor. These compositeness results are rigorous. |
| Mersenne coincidence | Lucas–Lehmer on every prime L ≤ 6000 gives {3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279, 2203, 2281, 3217, 4253, 4423}, **exactly the z = 0 set** (19 lengths). z(L) = 0 ⟺ 2^L − 1 prime, and composite L give composite 2^L − 1. |
| Fermat coincidence | an L-bit prime with exactly 2 ones is 2^{L−1}+1, which needs L−1 = 2^m. Pépin's test for m ≤ 12 gives prime lengths {3, 5, 9, 17}, **exactly the w = 2 set**; F₅..F₁₂ are composite. |

The witnesses are BPSW-type probable primes: there is no proof of primality, but no BPSW counterexample is known. The label CHECKED is appropriate.

## §0.8 numerics. CONFIRMED (item is HYPOTHESIS-level)

s(q) = log2(2(q² + (1−q)²)):
- 0.0566 at q = 0.4;
- 0.2141 at 0.3;
- 0.3219 at 0.25;
- **0.3528 at q = 0.23684**.

s(q) = 1/3 at q = 0.24509, i.e. 75.49% ones, matching the report's 0.2451.

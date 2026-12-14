# Referee verdicts: G1 milestone 7 ([internal])

Independent hostile referee, 2026-12-13. I checked against the source: the Bourgain–Chang preprint (math.ucr.edu/~mcc/paper/122 NewExp.pdf, 56 pp.) and their published announcement, C. R. Acad. Sci. Paris 339 (2004) 463–466.

**Theorem Q2: SOUND.** It is a direct corollary of Bourgain–Chang; the only fix is cosmetic (C0 = 3, not 2). Bounded-clique part: PROVED-sketch is accurate, with one fixable gap in the factorization step.

## (1) Corollary 4.5: SOUND, with two notes
- **Exact preprint text, §4.**
  - Definition: q = Π p_α^{ν_α} has few prime factors if Σ ν_α < C0. The inequality is strict.
  - Corollary 4.5: if q has few prime factors and θ ∈ Z_q^* has ord_p(θ) > q^δ for all p | q (4.18), then for t > q^δ, max_{ξ∈Z_q^*} |Σ_{s=1}^{t} e_q(ξθ^s)| < t^{1−ε} (4.19).
- **G1's quotation matches, except for C0.** Because the inequality is strict, N = qq′ (Σν = 2) needs C0 = 3, not C0 = 2. Cosmetic: ε = ε(δ, 3) is still a constant.
- **The preprint proof is one line.** It goes via Theorem 4.1, which bounds the multilinear sum S_k(ξ, A) = Σ e_q(ξ x1⋯xk) over A = {θ^s}. The fibre condition (4.1) follows from (4.17). The passage from S_k to the linear incomplete sum (shifts θ^{s+s′} = θ^s θ^{s′}, then Hölder) is the standard Bourgain–Glibichuk–Konyagin step and is not written out.
- **Published corroboration.** Bourgain–Chang, CRAS 339 (2004), Theorem 2.5, states the same estimate. Its hypotheses: q = Π p_i^{α_i} with Σα_i < C and every p_i > q^{ε0}; O_p(θ) > q^ε for all p | q; t > q^ε. Conclusion: max_{a∈Z_q^*} |Σ_{s≤t} e_q(aθ^s)| < C·t·q^{−δ}.
  - The extra hypothesis p_i > q^{ε0} holds here: p > ord_p(2) ≥ H^η ≥ N^{η/3} for large H.
  - I recommend citing CRAS Theorem 2.5 alongside the preprint.
- **GAFA numbering: not confirmed.** I could not access the published GAFA 16 (2006) 327–366 text (paywalled), so I cannot confirm that "Corollary 4.5" keeps its number there. Cite it as "preprint numbering" or use CRAS Theorem 2.5.

## (2) ξ is a unit and the sum identity holds: SOUND
- q ≠ q′ are odd primes (an order ≥ H^η > 1 excludes 2).
- ξ = t·q′ + t′·q ≡ t·q′ ≢ 0 (mod q), and ≡ t′·q ≢ 0 (mod q′), so ξ ∈ Z_N^*.
- t·2^a/q + t′·2^a/q′ = ξ·2^a/N exactly, so e(·) = e_N(ξ·2^a).
- θ = 2 ∈ Z_N^*. q ≠ q′ is needed: for q = q′, ξ = (t+t′)·q is not a unit.

## (3) Order and length conditions: SOUND
- N ≤ (AH)², so N^{η/3} ≤ A^{2η/3}·H^{2η/3} < H^η once H > A². Hence ord_p(2) ≥ H^η > N^δ, and t = H > N^δ.
- Index shift: Σ_{a=0}^{H−1} differs from Σ_{s=1}^{H} by at most 2.
- Uniformity in q, q′, t, t′ is as claimed. ε(η) is ineffective in practice, as G1 says. Q2 gives some power saving, not one tied to η.

## (4) Mersenne remark: SOUND in substance; wording fix
- As written, Lemma M bounds the one-prime sum (t′ = 0), which is outside Q2's hypotheses.
- A two-prime witness needs both orders small, or a small lcm. Unconditional examples:
  - q = 3, q′ = 7, t = t′ = 1: |S|/H → 0.236 (period 6);
  - q = 3, q′ = 5: |S|/H → 0.5.
  - Two Mersenne primes of comparable size give |S| = H(1 − O(1/T)), but infinitely many such pairs are not known.
- If only one order is small, m6's Lemma Q2-mixed still saves. So the hypothesis is genuinely needed only when both orders are small (or the lcm is).

## Cluster lemma, bounded cliques: SOUND as PROVED-sketch, one GAP (fixable)
- **Theorem 4.7 (preprint)** states: q with few prime factors, H < Z_q^*, |H| = q^δ ⇒ max_{ξ∈Z_q^*} |Σ_{x∈H} e_q(ξx)| < q^{−ε}|H|, with ε = ε(δ, number of prime factors). It applies with C0 = s0 + 1 (strict inequality) and δ ≥ ε0/s0, since |H| ≥ ℓ ≥ e^{ε0/s}.
- **Non-unit ξ (needed for Fourier inversion): covered.** Every projection π_p(H) has size ≥ ℓ ≥ e^{ε0/s0}. So Corollary 4.2's condition (4.7) holds, and Remark 4.6 extends the bound to every ξ ∈ Z_e \ {0}. State this explicitly.
- **GAP: the factorization over cliques.** "Conditional on all other components, the ℓ-components of distinct cliques are independent (CRT), so Pr(d|m) factors" is not literally true.
  - A prime p in clique K_ℓ can have a smaller clique prime ℓ′ dividing t_p. Its event then depends on the ℓ′-coordinate as well.
  - It does hold by downward induction on ℓ. Because ℓ_p = P^+(t_p), no lower clique's event depends on the top clique's coordinate. So condition on all other coordinates, apply the clique bound uniformly in the coset shift, and peel cliques off one at a time.
  - Fixable; write the induction.
- Pr(e | m | rest) = Π(1/p)·(1 + O(e^{1−εR})) for R > 1/ε follows from Fourier inversion. Moduli stay ≤ J^{1/2} (from m5), so the tail coordinates are uniform.
- Composition with Brun is still unwritten. "PROVED-sketch" is the right label.
- **Unbounded cliques: OPEN, correctly labelled.**
  - Obstruction (a) is right: e > ℓ^s, and at most ℓ^{aR} values.
  - (b) is right: ε(C0) is not uniform in s.
  - (c), the factorial-moment formulation, is a fair statement of what Brun needs.

## Checks
- Preprint §4 text: Definition, Theorem 4.1, Corollaries 4.2 and 4.5, Remark 4.6, Theorem 4.7.
- CRAS 2004 Theorem 2.5.
- Numerical: the q = 3, q′ = 5 and q = 3, q′ = 7 witnesses.

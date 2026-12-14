# F3 phase 5, milestone 2: OpenAI 021 against S′'s middle range, the CRAS 2007 lead, clique-block numerics, and a costed plan for MS

Private. Labels: PROVED / CHECKED / HYPOTHESIS. Notation follows Theorem S′ / S″ (an internal note, [internal]). The missing statement MS is defined in M1 §4.

## 1. OpenAI 021, "A quadratic bound for Jacobsthal's function" (read from the 83-page PDF, commit adc7f12)
- **Thm 1.1:** h(k) ≤ C·k²/(log log 3k)².
- **Thm 1.2:** fix one residue class a_p at every prime p ≤ z. Put L = log z, Y = ⌊z²/L²⌋, w = L/(log L)², B = L/log w, V0 = Π_{p≤w}(1 − 1/p). Then #{1 ≤ n ≤ Y : n avoids every class} ≥ c·Y·V0/B² ~ e^{−γ}·Y·log w/L².
- **Mechanism:**
  - a decreasing-prime tree whose reference values are the product densities;
  - the linear sieve run at the critical parameter s = 2, keeping a boundary term of size B^{−2};
  - Lemma 2.1, the fundamental lemma: actual counts in LONG progressions match the reference;
  - Section 8, an inverse estimate: a discrepancy in a short progression forces many primes of a bin to align with one rational, D·a_p ≡ A (mod p);
  - Section 10, stops: averaging over an aligned prime gives extra survivors.

**G3's claim tested: CONFIRMED.**
- Thm 1.2 reaches z ≍ √Y·log Y, i.e. s = 2 − O(log L/L). That is a logarithmic gain beyond the square root, not a power.
- With Korobov's level H^{2−2/K}, the 021 method would certify survival only against primes up to about H^{1−1/K}·log H, not up to A·H.

**Does it plug into S′'s middle range? NO, for two exact reasons.**
1. S′ never needs the square-root sieve. Its tail (orders ≥ H^η, all sizes) is handled by fixed-depth Bonferroni plus Bourgain–Chang with level (AH)^r. The SQ(i) wall is bypassed, not met.
2. The middle-range primes lie below H^{10η}. Every sieve modulus built from them is at most H^{1−ε}, so it is periodic in the box: the level is unlimited there, and f(s) ≈ 1. The obstruction is instead the failure of 021's own input, Lemma 2.1, in our setting:
   - Our product reference is false for clique moduli at every length: if all primes of d have orders dividing L′ < d^δ, the K-fold sum mod d is supported on ≤ L′^K points, so ν(d) ∈ {0} ∪ [L′^{−K}, 1].
   - 021's inverse estimate works for integers in progressions, whose classes are rationals mod p. Its analogue here would be "deviation forces a clique". But the stop step averages over the aligned prime ranging through its whole bin inside an interval, and our base set is not an interval.
   - Status: 021's §§8–10 are the right SHAPE of argument for CL (structured deviation, then extra survivors), but no step transfers verbatim.

## 2. Bourgain CRAS 2007 "Remark (2)" (q arbitrary, |H| > q^ε)
- The coordinator's message referred to it as "see below", but no text came through; I don't have G1's quote.
- Whatever the remark says, its hypothesis |H| > q^ε excludes clique moduli by definition, since |⟨2⟩ mod d| = lcm of the orders < d^δ.
- So it can at most give short-orbit (incomplete) sums mod general q uniformly in ω. S″ and MS no longer need that: middle moduli are periodic.
- Verdict: it does not touch CL or HS.

## 3. OpenAI 011 (Poisson–Dirichlet law for prime factors of p − 1; Ford–Konyagin–Luca)
- **Relevant to HS:** the near-head primes are those with small relative order t_q = d_q/gcd(d_q, L_head). Their reciprocal mass is what HS needs bounded.
- **Gap:** 011 describes the factorization of q − 1, but HS concerns ord_q 2 = (q − 1)/index. Using it needs index control (Erdős–Murty-type, almost all q) plus a mass bound valid for an ADVERSARIAL subset P, i.e. a bound on the total mass of all such primes. Not checked yet; this is task W4 below.

## 4. CHECKED: common-period cliques give no super-product killing in finite blocks
`clique_block.py` (on the bundle node):
- block period L′; all primes q ≤ QMAX with ord_q 2 | L′, ord ≥ dmin and q ≤ ord^e;
- N uniform samples of c ∈ (ℤ/L′)^K;
- a greedy adversary that chooses r_q = the most common residue among current survivors, prime by prime;
- benchmark Π_j(1 − a_j), where a_j is the unconditional max atom of s mod q_j.

| L′ | K | primes (mass Σ1/q) | greedy survival | Π(1 − a_j) | ratio | Π(1 − 1/q) |
|---|---|---|---|---|---|---|
| 5040 | 4 | 36 (0.342) | 0.68863 | 0.68884 | 0.9997 | 0.70583 |
| 55440 | 4 | 72 (0.378) | 0.66066 | 0.66140 | 0.9989 | 0.68090 |
| 720720 | 4 | 166 (0.442) | 0.61232 | 0.61394 | 0.9973 | 0.63837 |
| 232792560 | 4 | 552 (0.511) | 0.55614 | 0.56102 | 0.9913 | 0.59548 |
| 720720 | 6 | 225 (0.449, q ≤ d³) | 0.61113 | 0.61470 | 0.9942 | 0.63388 |
| 907200 | 6 | 194 (0.566, dmin 8) | 0.53989 | 0.54336 | 0.9936 | 0.56064 |

Parameters: e = 2 and QMAX = 3·10⁶ for the first three rows; QMAX = 2·10⁷ for the last three, with e = 2, 3, 3.

Reading:
- Greedy survival matches the product of the individual atoms to within 0.03–0.9%. The small, slowly growing deficit is consistent with the greedy adversary overfitting the sample (hundreds of argmax choices on 3–4·10⁵ points).
- The gap to Π(1 − 1/q) is only the per-prime atom excess (q·a_j ≈ 1.01–1.19), which the atom lemma controls at large K.
- So in these blocks, MS holds numerically. The clique structure that defeats Fourier decay does not show up as extra killing.

Limits: masses ≤ 0.57; q ≤ d² or d³; sampling plus greedy, not exact minimization.

## 5. MS: cost estimate and work split ("infeasible" is not a stopping point)
MS is a dimension-one, complete-model survival bound for dense middle primes with non-multiplicative local densities. Split:

**W1, reduction: moduli and block structure.** About 1–2 agent-days, mostly writing.
- Partition the dense middle primes into period-blocks.
- Non-concentrated moduli: β-sieve with [B3] remainders and PS (G2).
- Reduce MS to W2 (survival within one block) and W3 (near-independence across blocks).
- Inputs exist: [B3], via B–C Remark 4.8 and Kim; PS (G2, refereed status pending).

**W2, sharp block survival.** About 1–2 weeks of research; success uncertain. This is the core.
- Target: U(avoid all primes with orders dividing L′) ≥ c·Π(1 − a_j).
- CHECKED numerically above.
- Proof route: the complete model is a product space over order-primes, where the distortion method applies with no box obstruction. The report's (5) loses (log Z)^{−C0}: the cost E_ν f_p is inflated by a factor (2/ρ_Q)·θ(d). The sharp version needs E_ν f_p ≤ (1 + o(1))/p, i.e. the distorted history must not bias f_p. Then D(ν‖U) ≤ mass + O(1), and with ν(G) ≥ 1 − ε, U(G) ≥ c_ε·exp(−(1+ε)·mass).
- Known obstacle: for primes whose order has a small top prime power q^j and a large smooth cofactor u, f_p is pointwise only ≤ 1/p + C q^{−jA}, which is not summable. That is HS inside the block.

**W3, cross-block independence.** About 1 week.
- Two blocks interact through the gcd of their periods.
- Analogue of 021 §7 (independent prime boxes) and Theorem 7.2.
- Needed: a correlation-decay bound by gcd(L′_1, L′_2) relative to the blocks' sizes.

**W4, HS mass.** About 2–3 days to check whether OpenAI 011 / Ford–Konyagin–Luca, combined with index bounds, gives Σ over near-head primes of 1/q ≤ ε uniformly in the head scale. If not, it reduces to an Omega-type count, which is open.

**First piece, started and done:**
- W2 numerics (§4);
- the exact sharpness-loss point in (5) (W2, last bullet).

Next: W4 (cheapest), then the W2 proof attempt.

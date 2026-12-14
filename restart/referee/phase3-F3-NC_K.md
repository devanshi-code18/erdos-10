# Referee verdict: F3 final, NC_K(s0) (F3_NC.md, with F3_M3.md as background), 13 Dec 2026

**Overall call: NC_K(s0) is NOT yet a theorem modulo citations.** It has one real gap: the interface between the fixed head and the tail on a fixed cell. That gap is not a citation issue, and it is the same "head-smooth" obstruction G1 identified (m2 §5, m9 class B). There are also several fixable gaps. I found no counterexample to the statement itself; [R] guarantees avoidance for every finite prime set, so the problem is the quantitative c·H^K/log H bound, not existence.

## Real gap (Steps 1–3 interface): primes whose order is mostly head-smooth
- Step 1 fixes one cell t ≡ c (mod L0), with L0 = lcm{d ≤ Z0} ≈ e^{Z0}. On that cell each a_i = c_i + L0·b_i. For a non-head prime q of order d, 2^{a_i} is then uniform on a coset of <2^{L0}> mod q. That subgroup has size t_q = d/gcd(d, L0), not d.
- t_q can be tiny for non-head primes. Take d = 2g with g | L0 and v_2(g) = v_2(L0). Then 2^{L0} ≡ −1 mod q, t_q = 2, and the cell event is Σ ε_i 2^{c_i} ≡ r_q for a sign vector ε ∈ {±1}^K. Its probability is 0 or at least 2^{−K}, which is not about 1/q.
- Zsigmondy gives at least one such prime per order 2g. The number of admissible g is at least τ(L0)/(v_2(L0)+1) ≥ 2^{π(Z0)}/(log Z0), far more than 2^K, since Z0 is chosen after K.
- More generally, any order d = g·m with g | L0 and m small gives cell densities up to m^{−K}. All such primes satisfy q ≤ L0^{O(1/δ)}: a bounded set, but with reciprocal mass ≈ log Z0, so they cannot be union-bounded.
- Where the write-up goes wrong:
  - **Step 3 main term:** "No clique in d′: |<2> mod d′| ≥ d′^δ, so [B3] gives |φ| ≤ d′^{−ε}". On the cell the relevant group is <2^{L0}> mod d′, of size about |<2> mod d′|/L0. For d′ < L0^{O(1/δ)} the [B3] hypothesis fails, so neither the claimed V_pre·(1 + O(Z0^{2(1−ε3K)})) nor the multi-prime bounds ν(d) ≤ 2^{ω(d)}∏ν(q) are justified there.
  - **Step 2:** "Σ_{d>Z0} d(d^{−10} + C·L0^{A′}·d^{−A′}) ≤ 1/4 for Z0 large" is false as written. The factor L0^{A′} ≈ e^{A′Z0} outgrows Z0^{2−A′}.
- These primes are not excluded by the clique-free hypothesis. Primes of orders 2g with g | L0 share the period 2L0, but s0 + 1 of them form a clique only if δ(s0+1) ≳ 1. With s0 fixed and Z0 chosen later, the hypothesis does not remove them.
- Enlarging the head does not fix it. Taking all primes q ≤ L0^{O(1/δ)} as head makes the new head modulus L1 = lcm of their orders ≈ e^{L0^{O(1)}}, and the problem recurs one level up. This is the regress G1 recorded.
- Averaging over cells instead of fixing one gives Pr(A_q | t mod L0 ∈ G) ≤ Pr(A_q)/u0. That only yields a likelihood-ratio bound in the style of A02's LOCAL_MODEL (4), i.e. losses of (log z)^{−C0}, not the stated 1/log H.
- **Missing statement:** a lower bound for the cell-conditional (or G-averaged) sieve density V_pre ≫ ∏_{dense q ≤ A′H}(1 − 1/q), uniform in the residues, that accounts for head-entangled primes.

## Step-by-step verdicts
- **[R] congruence theorem at K ≥ K_univ: SOUND.** Uniformity over residues lets one fix the extra exponents and shift the targets. The head cell set G is nonempty, so u0 ≥ L0^{−K}.
- **[R] atom lemma (exponent A′ > 2): SOUND where applicable, with one fixable gap.** It needs uniform draws from the coset. On a cell that holds up to a factor (1 + L0·t_q/H)^K only when t_q ≤ H/L0.
  - **GAP (fixable):** sparse primes with t_q > H/L0 (incomplete orbits) are sent to Step 2's absolute bound, which does not apply to them.
  - Fix: route them through Step 4 — B–C Cor 4.5 for one prime with θ = 2^{L0} when q ≤ H^L, and the injectivity count Pr_cell ≤ L0/H when q > H^L. The latter totals A·L0/(L·log2 H), which is fine since L is chosen after Z0.
  - **Notation:** "A′" is used both as the atom exponent (which must precede K) and as the cutoff multiplier in q ≤ A′H (chosen after K). Use two symbols; with that, the parameter order has no circularity.
- **[C] Bourgain–Chang Cor 4.5 / Thm 4.7: hypotheses match** (checked in the GAFA preprint for G1 m9).
  - Cor 4.5 needs Σν < C0, ord_p(θ) > q^δ for every p | q, and t > q^δ. Step 3's remainder satisfies this with θ = 2^{M′} (times L0 on a cell), ω ≤ r, ord ≥ H^{η0} ≥ N^{δ′}, and length H/M′ ≥ N^{δ′}.
  - Thm 4.7 with C0 = s0 + 1 covers cliques of size ≤ s0, but again only for the cell subgroup and only above bounded size.
- **[C] [B3] via B–C Remark 4.8 and Kim Thm 2.3: matches as restated.** Arbitrary q, |H| > q^δ, unit frequencies, ε = ε(δ) uniform in ω(q). The S(d′) sum runs over primitive (unit) ξ mod d′, which fits. The primary [B3] text is still unread, and the use must be with H = <2^{L0}> (see the real gap).
- **[S] Lemma PS and the pre-sifted composition: sketch-level.**
  - The composition S ≥ Σ λ⁻_{d1} S(A_{d1}, P_main), split by the sign of λ⁻, is standard (Friedlander–Iwaniec, Opera de Cribro).
  - Lemma PS is not a standard citation, because the densities ν are not multiplicative. It needs a short proof via the fundamental lemma with ν(d) = ∏ν(q)·(1 + E(d)) and Σ_d |λ_d|·g(d)·|E(d)| = o(V).
  - It would count as proved with a citation plus that half page once the densities are controlled, which they currently are not on the entangled bounded primes.
- **[S] Progression-cell sieve (Step 2, small sparse d): sketch.** It is routine once the cell densities are controlled, so it inherits the real gap.
- **Fixed-head correction ν(d) = (1/d)·Σ_{d′|d} S(d′): the identity is correct** (Fourier on periodic moduli, S(1) = 1). The bounds |S(d′)| ≤ d′^{1−ε3K} and the 2^ω multi-prime bounds hold only when the cell subgroup <2^{L0}> mod d′ has size ≥ d′^δ. This fails for bounded d′ built from head-entangled primes, which is the real gap.
- **Step 3 remainder (periodic / non-periodic split): plausible, sketch-level.**
  - Iteratively moving primes with ord(2^M) < H^{η0} into the periodic part, with r ≤ (2+η)s/γ, is consistent.
  - The non-periodic part uses Cor 4.5 correctly. The periodic part needs no remainder only if the main sieve uses the exact complete-model densities, which inherits the real gap.
  - The bound K > (3+η+γ)/ε + 2 is fine.
- **Step 4 (big primes, fixed A′ and L): SOUND, modulo two fixes.** Probabilities are per cell, so the q > H^L term is A·L0/(L·log2 H), not A/(L·log2 H); L must come after Z0, which the stated order allows. With the multiplier notation fixed, choosing A′ > 8A·ln2·e^γ/f(s) and L large makes the losses ≤ f·V_dense/4. The Korobov and B–C one-prime Parseval bounds Pr ≤ 1/q + max|φ|^{K−2}(L0/H + 1/t_q) are correct.

## Addendum: G2 milestone 7 (CLIQUE.md)

1. **Heavy-clique mechanism: PROVED and correct.** If every q | d has order dividing T, each x_i takes at most |H_d| ≤ T values mod d. So Σx_i takes at most T^K residues, and by pigeonhole plus CRT some class of n has ν(d) ≥ T^{−K}. Pointwise (b2) therefore fails once d > T^K·(2C)^ω.
   - The existence heuristic (primes in (T1^9, T1^10) of order T1 | T, for T1 ranging over divisors of lcm(1..m)) is plausible.
   - My cell example is the same mechanism with T = 2 relative to <2^{L0}>: primes of order 2g with g | L0 have cell subgroup {±1}.
2. **Survival of exactly periodic blocks: SOUND, but trivial.** It is the union bound Pr(∪A_q) ≤ Σν(q). "Exact" means up to a relative O(T/H) per coordinate, for T ≤ H^{1−ε}. It is useful only when the block's mass is below 1.
3. **Mass reduction: SOUND, given [B3] and a working generic sieve.**
   - The inequality 1_{(m,P)=1} ≥ Σλ⁻_d 1_{d|m} − Σ_{q∈P_clq} 1_{q|m} Σλ⁺_d 1_{d|m} is correct.
   - So is the one-prime insertion: if X = |H_{qe}| ≥ max(ord q, |H_e|), then q ≤ X^{10} and e ≤ X^{1/δ}, hence X ≥ (qe)^{1/(10+1/δ)}.
   - Then Σ_d λ⁺_d ν(qd) = ν(q)·V_gen·(1 + ε).
   - **Caveat:** on F3's fixed cell, every "order" must be the cell-subgroup order t_q = |<2^{L0}> mod q|. That includes the density condition t_q ≥ q^{1/10} for P_gen.
4. **PS via Brun weights: GAP (fixable).**
   - For pure-sieve weights μ(d)·1[ω(d) ≤ 2r], the computation is correct. But the error e^G·G^{2r−ω+1}/(2r−ω+1)! is small only if G = Σg is bounded.
   - In F3's pre-sieve (Z0, H^{γ/s}], G ≍ log log H − log log Z0 → ∞, while 2r ≤ s is forced by the level H^γ. So pure weights do not give PS there.
   - Use Brun's blocked sieve: products over dyadic-in-log blocks of truncated Möbius. There Σ_e λ_{d′e} g(e) factorizes blockwise and PS follows with error ∏_j(1 + O(tail_j))·C^{ω(d′)}. This is elementary, about half a page, and still needs writing.

**Overall verdict, revised.** NC_K(s0) with (b2) replaced by "clique-prime mass < 1/2" and PS via Brun weights is still not a theorem as it stands.
- (a) Admissible splits must be defined with cell-subgroup orders. The head-entangled primes (small dense q with t_q = d_q/gcd(d_q, L0) < q^{δ1}) cannot sit in P_gen. Their heuristic reciprocal mass is about c·δ1·Σ_{g|L0, g>Z0} 1/g ≍ δ1·log Z0, which tends to infinity under the stated parameter order (δ1 and K before Z0). No proved bound puts it below 1/2.
- (b) G2 itself labels the existence of a split with P_gen concentration-free and Σ_{P_clq} 1/q < 1/2 as OPEN.
- (c) PS needs the blocked Brun sieve, not the pure sieve.
- What IS proved, modulo the primary [B3] text and the blocked-Brun PS: NC_K holds for every P whose small dense primes admit a split (with orders taken relative to the cell subgroup <2^{L0}>) into a non-concentrated part and a part of reciprocal mass < 1/2. This includes the fixes to Steps 2 and 4 above. That is a correct conditional theorem, and its hypothesis is a mass statement. Whether natural prime sets (e.g. all primes ≤ A′H) satisfy it is open; the head-entangled primes are the first obstruction.

## What would close it

A proof that the head-entangled primes (q ≤ L0^{O(1/δ)} with small t_q) cost only a constant factor on some cell, uniformly in the residues. For example, an exact finite-modulus argument in the style of A12 R6 for each Z0, or a quantitative [R] giving constant-factor survival for every finite set at budget K. Without it, the stated c·H^K/log H is unproved. The rest of the assembly (Steps 2–4 with the fixes above, and Step 3's remainder) is in good shape at sketch level.

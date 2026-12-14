# Referee verdicts: F3 phase 5 — Theorem S″, MS, and X1's counterexample (Dec 14, private)

Toy check of X1's construction: an internal note.

| Item | Verdict |
|---|---|
| S″ sparse-middle bound (atom exponent 3, < d primes per order) | SOUND, uniform over the middle |
| Absolute accounting avoids t_q | SOUND |
| Combination with S′ | SOUND. **Theorem S″ is SOUND** (≥ 0.45·η·δ0·E^K) |
| X1: "MS is false" | SOUND for the arbitrary-head-measurable reading. Does NOT refute F3's MS as written (G = head-sieve survivor event) |
| MS (as written) | Well-posed and open; not refuted |
| "MS + S″ ⇒ NC_K" | GAP: insufficient as stated, for three reasons (below) |
| Does MS transfer to the box? | Not as a complete-model inequality; yes in a sieve-certified form at level ≤ H^{1/2−ε} |

## 1. Theorem S″: SOUND
- **Box counting.**
  - d_q < H^η ≤ E, so each residue mod d_q has ≤ E/d_q + 1 preimages in [0, E).
  - The box law on (Z/d_q)^K is therefore ≤ (1 + d_q/E)^K ≤ 2^K times uniform.
  - Then Pr_box(A_q) ≤ 2^K M_K(q).
- **Atom lemma.** Exponent 3 > 2, valid for even K ≥ K_atom(3); K(η) ≥ K_atom(3/η) ≥ K_atom(3). It gives M_K(q) ≤ 1/q + C_3 d^{−3} ≤ (1 + C_3)d^{−3}, because q ≥ d^{10}.
- **Per-order count.** Primes of order d divide 2^d − 1 and are ≥ d + 1, so there are ≤ d log 2/log(d+1) < d of them.
- **Total.** Σ_{d>Z1} d·d^{−3} ≤ 1/(Z1 − 1). This is uniform in the middle range and in the residues, with no dependence on A beyond H0.
- **Comparison with the S′ floor.** 2^K(1 + C_3)/Z1 = exp(−(log H)^{c′} + O_η(1)), while δ0 ≫ (log H)^{−c′C0}. So the loss is ≤ 0.05ηδ0 for H ≥ H0.
- **Absolute accounting.** Pr_box(A_q) is unconditional: no head cells, no head polynomial, no relative order. So the t_q/HS issue cannot arise. The price is that the loss must be below the survivor floor, and it is, by a margin exp(−(log H)^{c′}).
- **Combination.**
  - Apply S′ to P∖P_sp. This subset still has ∏ ≤ 2^{AH}, and every prime is head or tail.
  - Then union-bound over P_sp: survivors ≥ (η/2 − 0.05η)δ0·E^K.
  - Sparse primes with d ≤ Z1 or d ≥ H^η are already head or tail, so every sparse prime is covered.
- **Optional strengthening.** The same argument works with "sparse" relaxed to q ≥ d^{2+γ} for any fixed γ > 0. The 1/q part becomes < d·d^{−2−γ}, which sums to ≪ Z1^{−γ}/γ, still ≪ δ0. So "dense middle" can be narrowed to q < d^{2+γ}, which lowers the sieve level the middle needs to (H^{(2+γ)η})^{2+}. This does not change the middle mass: by Erdős–Murty almost all primes have d > q^{1/2}.

## 2. X1's counterexample: SOUND, but for the broad reading only
I checked every step.
- **Head with full period.**
  - For each prime ℓ ≤ Z, with t = ℓ^j ≤ Z maximal, a prime factor p_t of Φ_t(2) = 1 + b + … + b^{ℓ−1} (b = 2^{ℓ^{j−1}}) has order exactly t.
  - Reason: p_t ∤ b − 1, since otherwise the quotient is ≡ ℓ mod p_t, and p_t ≠ ℓ since the quotient is ≡ 1 mod ℓ.
  - The orders have lcm = M_Z = lcm(1..Z). Toy check (own code): Z = 40, 60 give lcm exactly M_Z, with 12 and 17 head primes.
- **Dense middle primes with orders dividing M_Z.**
  - (1): a positive proportion of primes q ∈ (x, 2x] have P⁺(q−1) ≤ x^β with β < 1/2. Proof: Bombieri–Vinogradov at r ∈ [x^{1/2−2δ}, x^{1/2−δ}] plus the uniform two-form Selberg bound with factor a/φ(a). Bad pairs are ≪ (xT_x/log²x)(1 + δ log x). Each q lies in ≤ 2 pairs. Correct, and consistent with Baker–Harman, who give exponent 0.2961.
  - Discarding prime powers > Z in q − 1 (via m² | q − 1, m > Z^{1/3}) and small orders d_q ≤ 2Z leaves d_q | q − 1 | M_Z, with d_q > 2Z1 > q^{1/10} and d_q < H^η.
  - So these primes are admissible dense middle primes, with constant reciprocal mass. Toy check: Z = 40, 60 give 281 and 907 such primes in [Z^{2.2}, Z^{2.8}], mass 0.029 and 0.033 (small but positive, as the proof needs).
  - Bit budget: O(Z² + Z^v log Z) = H^{o(1)}.
- **Killing.**
  - With uniformly random targets, each tuple escapes with probability exactly ∏(1 − 1/q). So some targets give U(∪B_q) ≥ 1 − ∏ ≥ 1 − e^{−λ*}.
  - G := ∪B_q is head-measurable and G ∩ avoid(Q′) = ∅, while ∏ ≥ 3/4.
  - So the inequality fails for every c > 0 when G may be an arbitrary event in the head σ-algebra.
- **Scope.**
  - F3's MS (content.md §4) defines G as "avoidance of the primes of order ≤ Z1 with arbitrary residues", i.e. the head-sieve survivor event. X1's G is a union of middle events and is not of that form, so F3's MS is not refuted. X1 states this itself.
  - The coordinator's paraphrase ("for head events G") is ambiguous and should be read narrowly.
- **What X1 does show (important).**
  - Middle primes whose orders divide the head period are fully exposed: on every head fiber their events are deterministic.
  - So no proof of MS can go through conditional independence or Fourier decay on head fibers.
  - Such primes must be treated jointly with the head, as an enlarged head.

## 3. Correct narrow MS, and what S″ actually needs
**(a) F3's MS as written** (G = head survivor event, relative bound c·U(G)·∏_{Q′}(1−1/q)) is well-posed and not refuted. Exact head minima give min-survival/∏(1−1/q) = 0.719, 0.741, 0.716, 0.713 at Λ = 48, 60, 72, 96 (K = 3; my computation from the refereed exact values). This is consistent with dimension-one behaviour, but only evidence.

**(b) It is not sufficient with S″. Three gaps:**

1. **Box transfer.**
   - The avoidance event over Q′ has period lcm(d_q : q ∈ Q′), which can be far above E. A complete-model inequality says nothing about the box.
   - What transfers is a sieve-certified form: lower and upper weights w^± supported on squarefree d | ∏Q′, with level D.
   - Each modulus d has period lcm(d_q, q | d) < d, so its box error is ≤ K·d/E, and Σ_{d≤D}|λ_d|·Kd/E ≤ KD²/E.
   - That needs D ≤ H^{1/2−ε}, not H^{1−ε}. It is compatible with the dense-middle level H^{(4+2γ)η+} when η is small. The head-polynomial monomials (M_i ≤ H^{o(1)}) multiply the periods only by H^{o(1)}.

2. **Middle/tail interface.**
   - The tail Bonferroni needs both a lower and an upper bound for Pr(G ∩ Mid ∩ A_T).
   - The sign is fine if one uses 1_G·1_{A_T} ≥ 0 and w^− ≤ 1_Mid ≤ w^+ term by term.
   - But it also needs tail independence relative to the middle sieve moduli, whose periods reach up to D.
   - Since D ≥ (max middle prime)² > (max middle order)² > H^η = the tail threshold, tail primes with d_q | 2·lcm(middle orders) exist and have relative order t_q ≤ 2. Lemma T's Bourgain–Chang step fails for them.
   - This is the HS problem one level up (G3's Lemma P regime), and it is unavoidable by moving thresholds: raising the tail threshold above D forces a larger middle and a larger D.
   - MS must therefore include these near-middle tail primes, or a separate statement (HS′) must control them.

3. **Quantitative gap (decisive).**
   - Survivors under MS are ≥ c·U(G)·∏_{Q′} ≥ c·δ0·∏_{Q′}.
   - For Q′ = all dense middle primes, ∏_{Q′} ≍ (log H)^{c′−1}/η (Mertens; the mass is (1−c′)log log H). So survivors are ≳ (log H)^{−c′C0 + c′ − 1}.
   - The big-prime loss T2(b) (q > H^L, d_q ≥ H; ≤ AH/(L log₂H) primes, each costing ≤ 1/E) is ≍ A/(L log H). It can only be taken absolutely: on progressions mod a period P the relative bound costs a factor P, and Bourgain–Chang fails for exponentially large q.
   - So one needs (log H)^{c′(1−C0)} ≫ 1, i.e. C0 < 1. Report (5) only gives an unspecified absolute C0 (F3: C0 > 1).
   - Fixing the head instead (c′ → 0, so δ0 is constant) breaks S″, whose sparse cost 2^K/Z0 is then a constant.
   - **Conclusion:** the floor must be dimension-one including the head.

**(c) The statement S″ actually needs (MS♮).** There are K, c > 0 (with η small and γ fixed) such that for all large H, all head residues, every set Q′ of dense middle primes (q < d_q^{2+γ}, Z1 < d_q < H^η) with residues, and every set T of at most r tail primes ≤ A′H (all orders ≥ H^η, including those with small relative order to middle periods), there exist weights w^− ≤ 1_{avoid Q′} ≤ w^+ of level ≤ H^{1/2−ε}, supported on squarefree products of Q′, with:
- (i) E_U[1_G w^−] ≥ c·∏_{q ∈ P_head ∪ Q′}(1 − 1/q). The head itself is included in the product: this is a dimension-one floor, i.e. (5) with C0 = 1, not c·U(G)·∏_{Q′}.
- (ii) E_U[1_G w^+] ≤ (1 + o(1))·E_U[1_G w^−] + o(∏_{P_head ∪ Q′}).
- (iii) E_U[1_G w^± 1_{A_T}] = E_U[1_G w^±]/N_T + o(∏_{P_head ∪ Q′}/N_T).

**(d) Proof of "MS♮ + S″ ⇒ NC_K" (sketch, checked).**
- The box versions of (i)–(iii) follow by periodicity (item 1), with the head treated by S′'s sandwich in place of 1_G.
- That sandwich step needs E[(P_+ − P_−)|w^±|] = o(∏): use (iii)-type independence at depth 0, with ε ≤ ∏·(log H)^{−C}, which keeps k = O((log Z1)²).
- The tail Bonferroni on T1 relative to the nonnegative weight 1_G·w^∓ (term by term as above) gives ≥ (7η/8)·c·∏_{P_head ∪ Q′} − errors ≍ c/log H.
- T2 is absolute: (A/A′ + 2A/L)/log₂H. Choose A′, L ≥ C·A/(cη).
- S″'s sparse cost exp(−(log H)^{c′}) is negligible.
- So MS♮ suffices; F3's relative MS does not.
- MS♮ is strictly stronger than both (5) and F3's MS. It contains a dimension-one uniform congruence-avoidance bound for the head, which is open; the exact data (ratio ≈ 0.72, K = 3, Λ ≤ 96) is the only evidence.

## 4. Box transfer (direct answer)
- **MS as a complete-model inequality does not transfer.** Its event can have period ≫ E, and the box coordinates beyond log₂H bits are determined (F3 phase 4 §3).
- **The sieve-certified form transfers** when the level is D ≤ H^{1/2−ε}: total TV ≤ KD²/E. With the head handled by the S′ sandwich (monomial moduli H^{o(1)}), the joint periods stay ≤ D·H^{o(1)}.

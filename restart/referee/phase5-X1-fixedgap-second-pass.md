# Second independent referee: X1 fixed-gap MS♮, items (6) and the two-cutoff boundary (Dec 14, private)

Source: an internal note. First referee: [internal]. I re-derived both items by hand, with the Cor 4.5 range issue in mind and against CRAS 339 (2004) Thm 2.5, which I read in the numdam PDF earlier today.

| Item | Verdict |
|---|---|
| (1) Mixed tail lemma (6) | **SOUND** |
| (1a) Main term computed in the same law; error ≤ max_ξ ∏_j\|φ_j\|, uniform in the number of middle factors | SOUND |
| (1b) Tail relative orders d_p/gcd(d_p, M) ≥ H^{η/2}, whatever they share with middle periods | SOUND |
| (1c) Short-sum input: CRAS Thm 2.5 / period-reduced Cor 4.5 | SOUND; unreduced Cor 4.5 would NOT suffice here |
| (2) Two-cutoff boundary estimate | **SOUND** |
| (2a) Second cutoff gives small product ≤ H^{η/4} for every weight term | SOUND |
| (2b) Global-gate error O(e^{−a0/(bη)})·V | SOUND |
| (2c) Small-gate error O((bη/ω)² e^{−η/(8ω)})·V | SOUND |

I agree with the first referee: on these two items the fixed-gap MS♮ is SOUND, and with S″ it gives modular non-covering at K = K(A). It says nothing about primes.

## (1) Mixed tail lemma (6)

### (1a) Fourier step
- With n = N_{S′}N_J, CRT gives x_{S′}1_{A_J} = n^{−1}Σ_{ξ mod n} e(ξ(s − t)/n), where s = Σ_j 2^{a_j}.
- **Main term.** The frequencies with ξ_J = 0 sum pointwise to x_{S′}(s)/N_J. So their expectation is exactly L(x_{S′}|cell)/N_J in whichever law is used. Nothing is compared across laws.
- **Error.** Given a product cell (a_j ≡ b_j mod M_j), the K coordinates are independent in both laws, so E[e(ξs/n)|cell] = ∏_j φ_j(ξ). There are at most n frequencies and the prefactor is 1/n, so the error is at most max_{ξ_J≠0} ∏_j|φ_j(ξ)|.
- This is independent of |S′|, which can be as large as (log H)^{1−c′}.

### (1b) Freezing and relative orders
- For fixed ξ, let the conductor be m. Its active primes are: at least one tail prime, the active small middle primes q ≤ x, and at most B1 = ⌈a/ω⌉ active large middle primes (each > H^ω, total product ≤ H^a).
- **Choice of M.**
  - Start from lcm(M_j, d_q for active small q). This is ≤ H^{o(1)}·∏_{q≤x, q∈S′} q ≤ H^{η/4+o(1)}, by (3).
  - Absorb any large middle q with d_q/gcd(d_q, M) < H^χ. Each absorption multiplies M by less than H^χ, and there are at most B1 of them.
  - So M < H^{η/4+χB1+o(1)} < H^{η/3+o(1)} < H^{η/2}. On termination every unabsorbed q has relative order ≥ H^χ for the final M.
- **Conditioning.** Condition on a ≡ c (mod M); |φ_j| ≤ max over these finer cells.
  - In the box each finer cell is a contiguous progression of length E/M ± 1 ≥ H^{1−η/2}/2.
  - In the complete model it is a full period: L is divisible by M and by every lcm(M, d_p), so L/M is a multiple of ord_{m′}(2^M).
  - Frozen primes contribute constant phases.
- **Remaining sum.** Σ_k e(ξ″2^c θ^k/m′), with θ = 2^M and ξ″ a unit mod m′. A progression shift multiplies the coefficient by a unit.
- **Tail primes.** These are never frozen: d_p ≥ H^η > M, and tail, middle and head orders are disjoint ranges. ord_p(θ) = d_p/gcd(d_p, M) ≥ d_p/M > H^{η/2}. This holds for any gcd with middle periods, because only M is charged, never d_p's overlap with individual middle orders.

### (1c) Short-sum input
- m′ is squarefree with ≤ r + B1 primes. Every prime is > H^{min(η,ω)} = H^ω (tail p > d_p ≥ H^η; large middle q > H^ω). Also m′ ≤ H^{a+r+o(1)}.
- **CRAS Thm 2.5 hypotheses:**
  - (1): Σα_i < C := r + B1 + 1;
  - (2): p_i > m′^{ε0} with ε0 = ω/(a+r+1);
  - (13): O_p(θ) ≥ H^{min(χ,η/2)} > m′^{ε}, with ε = χ/(a+r+1);
  - length t = E/M > m′^ε.
- **Conclusion:** |Σ| < C·t·m′^{−δ}. This holds for every t > m′^ε. Complete periods are Thm 2.1 on ⟨θ⟩, whose projections have order > m′^ε; the remainder is either < ord or trivially small.
- Since m′ contains a tail prime > H^η, |φ_j| ≤ C·H^{−ηδ}, with δ = δ(ε, ε0, C) fixed after η, ω, χ and r.
- **Complete model:** Kim Thm 2.3 on ⟨θ⟩ mod m′ (order ≥ H^{η/2} ≥ m′^{η/(2(a+r+1))}). Same power saving.
- **Range caveat (the issue I raised earlier).** The box length E/M ≥ H^{1−η/2} can exceed ord_{m′}(2^M), which can be as small as about H^{η/2}. So preprint Cor 4.5 as transcribed (t^{1−ε}, implicitly t ≤ ord) does not cover (6). The citation must be CRAS 2.5 or the period-reduced Cor 4.5(b): |Σ|/t ≤ 2 min(T,t)^{−ε} + m′^δ/t ≤ 2H^{−(η/2)ε} + H^{(a+r+1)δ−1+η/2}. X1's write-up and the first referee both use the correct form.
- **Product over coordinates.** ∏_j|φ_j| ≤ C^K H^{−Kηδ}, which is O(H^{−L0}) for K > (L0 + 1)/(ηδ).
- **Summations.**
  - Summing over H^{o(1)} sandwich coefficient mass and ≤ H^a supports gives H^{a−L0+o(1)}.
  - Against Π/N_J ≫ 1/(log H·(A′H)^r), this needs L0 > a + r + 1 (X1 takes L0 > a + r + 3).
  - Restoring G uses cells mod d_p ≤ Z = H^{o(1)}, which is the same lemma.

## (2) Two-cutoff boundary estimate

### (2a) Supports
Gates apply only at testing parity. Along a retained chain p1 > p2 > …, the product after the last tested prime p_i plus one untested p_{i+1} < p_i is ≤ D0·p_{i+1}/p_i^β ≤ D0 (β ≥ 1). A leading untested prime is < X.
- Total product ≤ D0·X ≤ H^{a0+bη}, and with an edge pair ≤ D0X² < H^a (a0 + 2bη < a).
- Small sequence (the tail of the chain, all ≤ x): the same argument at level D_s gives ≤ D_s, and with a pair ≤ D_s x² = H^{η/8+2ω} < H^{η/4} (ω < η/32).
- Correction monomials (prefix plus the two smallest primes as the edge) and bad singletons satisfy the same bounds.
- This is exactly what (1b) consumes.

### (2b) Global gate
- **Truncated tree.** Both gates act only at testing parity, so the two-gate tree is a truncation of the Buchstab expansion whose omitted subtrees all have the same sign.
- **Reference identity.** Under the independent law with hits 1/q:
  |E w − V(Q_g)| = Σ_{first-omitted (S,p)} p_S·(1/p)·V((Q_g)_{<p}), with all terms ≥ 0.
- **Global omissions.** An omission failing the global gate has S retained in the two-gate tree, hence retained in the ordinary beta sieve (same global gates). So it is a first-omitted child of the ordinary sieve.
- **Bound.** The global bucket is a sub-sum of nonnegative terms of the ordinary boundary, which equals |E w_ord − V| ≤ O(e^{−s})V(Q_g), with s = log D0/log X = a0/(bη). This is the fundamental lemma in dimension 1 (Mertens on any subset).
- **Graph pruning.** Admission depends only on the chain, so the pruned retained chains are exactly the independent raw ones. Dropped edge-containing chains and corrections cost ≤ ∏(1 + 1/q)·Σ_edges 1/(pq) = o(Π). This is separate from the gate errors.

### (2c) Small gate
- Write an omitted child as (S_h ∪ S_l, p), with p ≤ x and S_h the primes > x (they come first). Its term is p_{S_h}·[p_{S_l}(1/p)V((Q_g)_{<p})].
- For fixed S_h, relax the global restriction on S_l. This only adds nonnegative terms. The bracket set then becomes exactly the first-omitted children of an ordinary low-prime beta sieve at level D_s, with testing parity shifted by |S_h| (an upper- or lower-type sieve). Its total is ≤ O(e^{−s_low})V((Q_g)_{≤x}), with s_low = (η/8)/ω.
- Summing over all S_h ⊂ (x, X) gives ≤ ∏_{x<q<X}(1 + 1/q) ≪ bη/ω.
- V(Q_g) = V_low·V_high, with V_high ≥ ∏_{x<p<X}(1 − 1/p) ≫ ω/(bη). So the relative error is O((bη/ω)² e^{−η/(8ω)}).
- **Quantifier order:**
  - c and C′ first (head constants, uniform in K by conditioning on extra coordinates);
  - η small so that e^{−a0/(bη)} ≪ κ/C′ = cη²/(4C′(C′+1)), which holds since the exponential beats η²;
  - ω < η/32 small after η;
  - K after (η, ω, χ, r);
  - Y after K.

  All consistent.

## Notes (presentational, no change to the verdict)
1. In (6), state the per-coordinate saving as C·m′^{−δ} ≤ C·H^{−ηδ}, using that the remaining conductor contains a tail prime. The CRAS saving is in the modulus, not the length.
2. Record that C = r + B1 + 1 and ε = χ/(a+r+1) depend on ω and χ, so K depends on (η, ω, χ, r, L0). Together with the big-prime step (L1 ≍ A), this gives K = K(A), as the first referee noted.
3. Say explicitly that unreduced preprint Cor 4.5 is insufficient for (6), because the length E/M can exceed the step order.

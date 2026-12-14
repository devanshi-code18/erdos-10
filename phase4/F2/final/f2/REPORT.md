# F2 — primes with sparse or prescribed binary digits: what each input reaches

Agent F2, Erdős #10 phase 3, [agent]. Private. Labels: PROVED (hand proof, awaiting referee), CHECKED (two independent codes), HYPOTHESIS, DEAD END. Notation: f(n) = min_{p<=n} s_2(n-p), L = log_2 n, H = binary entropy, h = H^{-1} on [0,1/2]. α* = 0.45/2 + 0.55·h(0.18/0.55) = 0.2579761... (the current record, A05 ENTROPY.md from Järviniemi arXiv:2212.10965 Thm 3.2/"many"). Split with G2 (coordinator 12/13): F2 owns Bourgain's prescribed bits and Swaenepoel; G2 owns Maynard and Drmota–Mauduit–Rivat. By G2's transfer lemma (and A05's exact formula f(2^L-1) = min_m (L-m)+z(m)), beating α* is at least as hard as primes with > 74.2% ones in every dyadic range.

## The answer in brief

**Update 12/13 (RH and GRH for Dirichlet L-functions are theorems: Alpöge, Lean proof 20 Nov 2026; checked: Lean FRO statement 2026-11-21 and Sutherland's verification page list RH and "no zeros right of the critical line for every Dirichlet L-function", Dirichlet only).**

0. **Best unconditional percentage of ones is now 76.316%.** RH (Selberg's mean square / Bazzanella–Perelli μ(θ) ≤ 1−θ) fed into A05's entropy theorem gives f(n) ≤ (0.2368378 + o(1))·log2 n for every n (θ = 0.39225, prefix weight 0.04071; A04 R2, reproduced). The windows sit in [3n/4, n], so at n = 2^L − 1: **every large L has exactly-L-bit primes with ≥ (0.763162 − ε)L ones, and (by the same construction at 2^{L−1} + prefix) with ≤ (0.236838 + ε)L ones.** Power-saving exceptional sets also become unconditional: E_{cL}(X) ≪ X^{1−2c+ε}. [PROVED, given RH; §0]
1. **GRH adds nothing to 76.316% by counting.** Restricting windows to classes mod 2^m (one class, or a union of low-weight classes) under GRH second moments is exactly equivalent to RH with a shorter window: the low bits act as extra selector bits with the same γ. Numerical optimum over (window θ, class depth δ, class weight κ) is δ = 0; the referee (phase3-F2-m1 (2)) gives an analytic concavity proof that c_G(θ, δ, κ) ≥ c_RH(θ − δ), and G2 reached the same neutrality independently. A04 R6 shows 0.2368378 is exactly optimal for RH-type interval data. [PROVED formula, CHECKED optimum; §0]
2. **GRH pushes prescribed bits from Swaenepoel's 0.21% to almost half the bits.** Under GRH, every cylinder of L-bit odd integers whose free positions contain one contiguous block of length ≥ L/2 + 4·log2 L, with arbitrary values on all other positions, has the expected number of primes. This gives 75% ones at most (prescribe ones outside the block) and f(n) ≤ L/4 + o(L): below the RH route. Prescribing ≥ L/2 bits is beyond square-root methods by Parseval (ℓ¹ ≥ 2^r). [PROVED from GRH; §0]
3. **Digit-side large deviations in short blocks (my assignment after the G2 split):** (a) GRH character second moments with Cauchy–Schwarz over characters detect no digit bias at all (Gauss-sum loss 2^{k/2} makes the deficient-measure exponent ≥ 1 for every tilt q ≠ 1/2): DEAD END. (b) Fourier-ℓ¹ (circle-method) control with even a diagonal bound per dyadic frequency: product tilts never beat RH (optimum at q = 1/2): DEAD END. (c) What would work: a large-deviation lower bound for primes weighted by a digit tilt at q < 0.2368 (a Drmota–Mauduit–Rivat-type statement far outside its central window). §0.8 reduces it to a tilted level of distribution x^{0.647} (numerically supported: exact AP counts follow the random model) and a Type II estimate from N = x^{0.353}; with those, Harman's sieve loses only ≈ 0.013 at q = 0.2368 and ≈ 0.19 at q = 0.22, i.e. it would give ≈ 78% ones. The standard Mauduit–Rivat Type II chain cannot supply this: after van der Corput the high digits duplicate and the low-digit 2-adic correlation stays Θ(1) for every tilt (§0.8 item 6, DEAD END). What remains is a pointwise bilinear middle-digit decorrelation (§0.8 item 7), which needs a new idea. Minor-arc bounds of the form sup|S|·‖μ̂‖₁ cannot give it (the tilt's ℓ¹ exponent exceeds 1/2 below 32% minority digits, q* = 0.67966); Type I/II machinery is not ruled out (§0.8, referee (5c)). [PROVED reductions, CHECKED numerics; §0]

Pre-RH findings (still valid; RH supersedes items whose coefficient exceeds 0.2368):


1. **No input available through Dec 2026 beats α* = 0.257976.** Checked the 2025–26 literature: Li's x^0.52 (preprint, 2308.04458v8) gives 0.26; the 2610.18923 improvement x^(0.52−c) has c unspecified and would need c > 0.00405; Gafni–Tao exceptional sets (2505.24017, Guth–Maynard inputs) give ≥ 0.307; Chen–Gupta–Li powerful moduli give 17/60 = 0.2833; Bourgain II / Swaenepoel give 0.4989 (general n) and 50.1% ones. [§1 table; PROVED deductions]
2. **Exact break-even targets.** Single interval with a positive-proportion prime lower bound: need θ < 2α* = 0.5159523. Järviniemi-type disjoint-deficiency bound at (θ, γ): need γ < g*(θ) = (1−θ)H((α*−θ/2)/(1−θ)) (table §2). g* lies within 0.002 of the chord through Järviniemi's two proved points on [0.45, 0.48], so an intermediate-θ version of his theorem gains at most ~2·10^-4 unless the true γ(θ) is clearly below the chord. [PROVED formula, CHECKED numerics]
3. **Prescribed bits (my inputs) are a weak route to 74.2% ones.** Swaenepoel's explicit binary proportion c(2) = 0.0021 gives (1+c)/2 = 50.1% ones; reaching 74.2% by prescribing ones needs c ≥ 0.484 (230× Swaenepoel). The only shape that comes close is a top block, i.e. a short interval; the sharp combined target is **H1**: prescribe a fraction c' > 1 − 2α*/θ of the window bits inside a short interval of length x^θ with a positive-proportion prime count; c' > 0.0078 at θ = 0.52 (Li), > 0.0172 at 0.525 (BHP), > 0.0895 at 17/30 (where asymptotics exist). [PROVED implication; target HYPOTHESIS]
4. **Fourier barrier for Bourgain-type circle methods.** A product-tilted digit measure concentrated at ≥ 74.2% ones has Fourier ℓ¹ norm N^{0.604} (rigorous lower bound N^{0.569}, A05). Even square-root minor-arc bounds fail above 67.97% ones (exponent 1/2 at q* = 0.6797); Vinogradov-strength N^{4/5} minor arcs stop at 53.3%. Spread cylinders cost 1.33–1.80 bits of ℓ¹ per prescribed bit versus 1 for a top block, so prescribing bits cannot beat short intervals in this metric. [PROVED for the 0.569 bound; CHECKED numerics]
5. **New transfer lemma: Bourgain/Swaenepoel hold for differences n − p at a cost of one extra prescribed bit per run.** Every large n has primes p with any prescribed pattern of n − p on a union of ρ runs of total length t, provided t + ρ + 2 ≤ cL. Consequence: f(n) ≤ ((1−c)/2 + o(1))L for every n, the exact reach of these inputs. [PROVED from Bourgain II / Swaenepoel as black boxes]
6. **Power-saving exceptional sets at budgets cL (new deduction).** E_{cL}(X) ≪ X^{μ(2c−)+ε} with μ the short-interval PNT exceptional exponent: X^{0.954} at c = 0.1, X^{0.880} at c = 0.2, and X^{0.63+ε}, X^{0.57+ε} for c > 0.225, 0.25 (Järviniemi); E = 0 eventually for c > α*. This beats A02's X·e^{−k/200} once c > 0.067; A02 stays the only bound for bounded k. [PROVED]
7. **Sparse primes data to L = 6000.** For every 3 <= L <= 6000 there is an L-bit prime with at most 2 zeros and one with at most 4 ones; at most 1 zero fails at 13.0% of lengths and at most 3 ones at 13.7%, matching a Cramér model with local factors to within 2% in counts. Hence f(2^L−1) <= 2 and f(2^L) <= 3 for L <= 6000: Mersenne-type targets are not an obstruction anywhere in range. [CHECKED: gmpy2 code + independent pure-Python BPSW code; compositeness rigorous, witnesses BPSW-probable primes]

What the YES side needs vs. what exists: primes in sets of size (log n)^K for every n. Every input above works with candidate sets of size ≥ n^{0.52} (Li) or n^{0.525} (BHP); prescribed-digit theorems need ≥ n^{1−0.0021}; the weight-ball route uses n^{0.63}. No technique known to me detects primes in a polylog-size binary-structured set for every n; F2 found no route that changes this.

## 0. RH and GRH as inputs (new, 12/13)

### 0.1 PROVED (given RH): coefficient 0.2368378, 76.316% ones at every length
Selberg (RH): ∫_X^{2X} |ψ(x+h) − ψ(x) − h|² dx ≪ hX log² X for 1 ≤ h ≤ X; equivalently μ(θ) ≤ 1 − θ for 0 < θ ≤ 1/2 (Bazzanella–Perelli Thm 2(ii), quoted as Gafni–Tao Lemma 1.5(ii)). Chebyshev: x ∈ [X, 2X] with fewer than h/(3 log 3X) primes in [x, x+h] form a set of measure ≪ X log⁴ X / h. A disjoint family of N deficient windows [a, a+a^θ] gives measure ≫ N·X^θ of deficient half-windows, so N ≪ X^{1−2θ+ε}: hypothesis (D) of A05 ENTROPY.md holds with γ(θ) = 1 − 2θ for every θ ∈ (0, 1/2). A05's upper-bound proof gives f(n) ≤ (θ/2 + (1−θ)h((1−2θ)/(1−θ)) + o(1))L; minimized at θ = 0.392253, value 0.23683776 (`calc/breakeven.py`; A04 R2's closed form 1/2 − (1/2 − c')/(2 − H(c')) gives the same 0.23683776 at c' = 0.066987; A04 printed 0.236841). The windows a_u = n − B(u+1) lie in [3n/4, n]; at n = 2^L − 1 every counted prime has exactly L bits, so L-bit primes with at most (0.236838 + ε)L zeros exist for every large L. The few-ones version: take a_u = 2^{L−1} + B·u with u sparse in the bits below position L−1; the same (D) bound applies to this disjoint family in [2^{L−1}, 2^L]. Exceptional sets (§5 argument with μ(θ) = 1 − θ): E_{cL}(X) ≪ X^{1−2c+ε} for 0 < c < 0.2368, and E = 0 eventually above.

New break-even targets against 0.23683776: a positive-proportion prime count in every window (x − x^θ, x] with θ < 0.4736755 (beyond RH, which needs θ > 1/2); prescribed bits inside x^{1/2+ε} windows (H1-type) need a proportion c' > 0.0527 of the window bits; a (θ, γ) count needs γ < g*_RH(θ) = (1−θ)H((0.23683776 − θ/2)/(1−θ)): 0.3786 at θ = 0.30, 0.2947 at 0.35, 0.2155 at 0.39225 (= RH's 1 − 2θ, tangency), 0.1568 at 0.42, 0.0825 at 0.45, 0.0177 at 0.47 (RH gives 0.40, 0.30, 0.2155, 0.16, 0.10, 0.06). The RH line is tangent to the break-even curve at θ = 0.39225, so any input strictly below 1 − 2θ near that θ improves the record.

### 0.2 PROVED: GRH class restrictions are neutral for counting
Under GRH, ψ(x+y; q, b) − ψ(x; q, b) − y/φ(q) = (1/φ(q)) Σ_χ χ̄(b) E_χ(x) with ∫_X^{2X}|E_χ|² ≪ yX log²(qX). Cauchy–Schwarz over χ, for a union C of classes (|Ĉ|² summing to φ(q)|C| by Parseval), gives deficient measure ≪ X^{1+ε} φ(q)²/(|C| y). With y = X^θ, q = 2^{δL}, C = classes n − t with s_2(t) ≤ κδL: disjoint deficient pieces ≪ X^{1+2δ−2θ−δH(κ)+ε}, and the weight of n − p is (θ−δ)/2 + κδ + prefix. Writing θ' = θ − δ, the deficient count equals the RH count at window θ' minus the entropy δH(κ) of the low selector, and the selector bits δ just move from the prefix to the bottom: the pair (selector entropy, selector weight) is the same family as the prefix's. Grid optimum over θ, δ, κ (`calc/grh_mix.py`): δ = 0, value 0.2368425 on the grid vs 0.2368378 exact. No gain. (Cross-term control between different χ, which would beat Cauchy–Schwarz, needs zero-correlation information beyond GRH.)

### 0.3 PROVED (given GRH): prescribed bits up to half the length
Let C be a cylinder of L-bit integers: top bit 1 and bit 0 equal to 1 prescribed, and suppose the free positions contain a contiguous block [K, K+h) ⊂ [1, L−2] with h ≥ L/2 + 4 log2 L. Values on every other position are arbitrary (up to L/2 − 4 log2 L − 2 prescribed bits). Then #{primes in C} = (1 + O(1/L))·2|C|/(L log 2) (referee fix: log m varies by O(1) across [2^{L−1}, 2^L)); for Σ_{p∈C} log p the relative error is O(L^{−2}).
Proof. Fixing all bits outside [K, K+h) splits C into pieces P = {m ≡ b (mod 2^K)} ∩ [A, A + 2^{K+h}) with b odd. GRH (explicit formula for χ mod 2^K, truncated at T = x) gives ψ(A + 2^{K+h}; 2^K, b) − ψ(A; 2^K, b) = 2^{K+h}/2^{K−1} + O(2^{L/2} L²) uniformly. The main term 2^{h+1} exceeds the error by a factor ≥ L² since h ≥ L/2 + 4 log2 L. Prime powers p^k, k ≥ 2, in [2^{L−1}, 2^L) number ≪ 2^{L/2}, negligible against the main term 2^{h+1}/L of any piece. Pass from ψ to π by partial summation inside each piece (log m = L log 2 + O(1) on [2^{L−1}, 2^L)). Sum over pieces. ∎
Generalization (PROVED, same input). Let [K, K+h) be any contiguous free block and F_below the number of free positions below K, in any pattern. If h + F_below/2 ≥ L/2 + 3 log2 L + C, the asymptotic still holds. Fix the bits above K + h (free ones enumerated). The residues mod 2^K allowed by the cylinder form a set B' of odd classes with |B'| = 2^{F_below}. Write the piece-family count as Σ_{b∈B'} ψ(I; 2^K, b) = |B'|·|I|/2^{K−1} + (1/φ(2^K)) Σ_{χ≠χ0} B̂'(χ̄) E_χ(I) with |E_χ(I)| ≪ 2^{L/2}L² (GRH). Cauchy–Schwarz and Parseval (Σ_χ |B̂'(χ)|² = φ(2^K)|B'|) give error ≪ 2^{L/2}L²·|B'|^{1/2}, against the main term |B'|·2^{h+1}. Free bits below the block count half; free bits above it count nothing. The ones cap is unchanged: maximizing L − (h + F_below)/2 under h + F_below/2 ≥ L/2 gives F_below = 0, h = L/2, 75%.
Consequences: (i) primes with ones fraction 3/4 − o(1) (prescribe ones outside the block); (ii) by the §3 transfer lemma with two runs, every n has primes p with n − p zero outside one block of length L/2 + O(log L): f(n) ≤ L/4 + O(sqrt(L log L)), the same as RH windows. (iii) Swaenepoel's 0.21% becomes ≈ 50% for block-shaped patterns. Spread free sets with no long block are not covered: decomposing into interval-class pieces leaves pieces with fewer than 2^{L/2} elements, and the circle-method route under GRH pays the Gauss-sum factor 2^{k/2} at each dyadic level k. Parseval: any cylinder with r prescribed bits has normalized Fourier ℓ¹ ≥ 2^r, so r ≥ L/2 is beyond square-root cancellation for any method of this type.

### 0.4 Digit large deviations in short blocks (target after the G2 split)
Setting: aligned windows [x, x+y), y = 2^h = X^θ, weight w on the low h bits, ŵ(0) = 1. A lower bound for Σ Λ(m) w(m mod y) in all but X^{γ} disjoint windows gives f(n) ≤ (λθ + (1−θ)h(γ/(1−θ)) + o(1))L when w concentrates on weight λh (Hoeffding tail as in §3).
(a) DEAD END, GRH: each dyadic frequency a/2^k costs rms error 2^{k/2}·sqrt(y)·L after Cauchy–Schwarz over characters (Gauss sums). For the product tilt w_q, |ŵ_q| at level k carries the factor |1−2q| ≠ 0 and Σ_k 2^{k(r(q)+1/2)} dominates, so the deficient measure is ≥ X^{1+2r(q)θ}: no information for any q ≠ 1/2.
(b) DEAD END even with a hypothetical diagonal bound per frequency (rms sqrt(y)·L for every a/2^k): measure X^{1−θ+2r(q)θ}, where r(q) is the tilt's ℓ¹ rate (table below). Optimum over θ, q is at q = 1/2, value 0.2368378 (`calc/diag_hyp.py`). The ℓ¹ cost r(q) grows far faster than the weight saving (1/2 − q)θ: r(0.51) ≈ 0.108 against a saving of 0.01.
(c) What would work: an L² (variance) bound. If Var_x(Σ Λ(m)w(m mod y)) ≪ X^{κ+ε}·y·E[w²] (diagonal times X^κ), the coefficient drops toward 0; the optimizer pushes θ → 1, i.e. the statement becomes a large-deviation prime count #{p ≤ X : s_2(p) ≈ λL} ≍ binom(L, λL)/L at λ ≈ 0.37κ (`calc/dv_loss.py`). So the digit-side frontier is exactly a **large-deviation Drmota–Mauduit–Rivat theorem at λ < 0.2368** (for f: uniformly for s_2(n−p)). DMR's theorem is asymptotic only for |λ − 1/2| ≪ sqrt(log L / L). Minor-arc bounds of the form sup|S|·‖μ̂_q‖₁ cannot reach it: the product tilt's ℓ¹ rate exceeds 1/2 for q > 0.67966 (32% minority digit), and the needed λ is 0.237. This bars that bound type only (referee (5c)); Mauduit–Rivat/DMR carry truncation and Type I/II are not ruled out (§0.8). A proof needs Type I/II (dispersion) estimates for primes weighted by a digit tilt, on sets of density X^{H(0.237)−1} = X^{−0.21}; Maynard's large-base sets have comparable density but tiny Fourier ℓ¹, which digit tilts do not.

Tilt ℓ¹ rates r(q) = lim log2(Σ_t |μ̂_q(t)|)/L (CHECKED, `fourier/tilt_rates.json`): 0.51: 0.108, 0.52: 0.155, 0.55: 0.245, 0.60: 0.355, 0.65: 0.448, 0.68: 0.501, 0.70: 0.535, 0.742: 0.601, 0.76: 0.633, 0.80: 0.697 (r(q) = r(1−q)).

### 0.5 PROVED (given RH): fixed-budget exceptional sets E_k(X) ≪ X (log X)³ 2^{−k}, uniformly in k
If (n − 2^k, n] contains a prime p then s_2(n − p) ≤ k, since n − p < 2^k. An n with no such prime lies in [p_j + 2^k, p_{j+1}) for a prime gap g_j = p_{j+1} − p_j > 2^k; such a gap holds fewer than g_j of them. Hence E_k(X) ≤ Σ_{p_j ≤ X, g_j > 2^k} g_j ≤ 2^{−k} Σ_{p_j ≤ X} g_j² ≪ X (log X)³ 2^{−k} by Selberg's theorem under RH (Σ_{p_j ≤ x} g_j² ≪ x log³ x). Compare A02 claim 9 (unconditional before RH): X·e^{−k/200} = X·2^{−k/138.6}. The RH bound is better once k ≥ 3.02·log2 log X. It is still far from the polylog target of F1: at fixed k it saves only 2^{−k}, and block amplification does not convert it. Relay to F1.

### 0.6 PROVED (given RH): large-deviation counts of primes with few ones (or few zeros)
For every fixed λ ∈ (0.2368378, 1/2] and ε > 0, #{p < X : s_2(p) ≤ λ log2 X} ≥ X^{e_RH(λ) − ε} for large X, where
e_RH(λ) = max over θ ∈ (0, 1/2] of θ + (1−θ)H((λ − θ/2)/(1−θ)), subject to (1−θ)H((λ−θ/2)/(1−θ)) > 1 − 2θ.
Proof: windows [a_u, a_u + a_u^θ] with a_u = 2^{L−1} + B·u, u of weight (λ − θ/2 − ε)L in the top (1−θ)L − 1 positions; RH (§0.1) leaves at most X^{1−2θ+ε} of them deficient, the constraint makes these a negligible fraction, and each good window holds ≫ X^θ/L primes, all but o(1) of them with low-block weight ≤ (θ/2 + ε)L (Hoeffding). The same holds for zeros (n = 2^L − 1 side). `calc/ldev.py`:

| λ | truth H(λ) | e_RH(λ) | Järviniemi only | GRH pieces only |
|---|---|---|---|---|
| 0.237 | 0.790 | 0.621 | — | — |
| 0.25 | 0.811 | 0.728 | — | 0.500 |
| 0.26 | 0.827 | 0.766 | 0.638 | 0.571 |
| 0.30 | 0.881 | 0.861 | 0.766 | 0.735 |
| 0.33 | 0.915 | 0.906 | 0.837 | 0.817 |
| 0.40 | 0.971 | 0.970 | 0.946 | 0.941 |
| 0.45 | 0.993 | 0.993 | 0.987 | 0.986 |

So for λ ≥ 0.33 the RH lower bound is within X^{0.01} of the trivial upper bound X^{H(λ)}. DMR's local law is asymptotic only in the central window |λ − 1/2| ≪ sqrt(log L/L); these are exponent-level lower bounds, not asymptotics.

### 0.7 Square-root caps for every digit method: 75% ones (PROVED as arithmetic; the barrier itself is a heuristic metric)
- Prescribed bits (Bourgain, Swaenepoel; §0.3 under GRH): ones fraction (1 + c)/2 with c the prescribed proportion. Parseval puts c ≥ 1/2 beyond square-root cancellation, so the cap is 75%. GRH reaches it up to o(1) for block-shaped patterns.
- Maynard-type digit-interval sets in base q = 2^b (G2's former input, now F2's): digits in [q − q^η, q) give ones fraction 1 − η/2 + o(1). Maynard's large-base theorem needs η ≥ 4/5 + ε (60% ones); the square-root barrier |D| ≥ q^{1/2} caps it at 75%. GRH improves major arcs, not the Type II / minor-arc bottleneck that sets 4/5.
- Product-tilted weights (DMR-type large deviations): ℓ¹ rate 1/2 at q* = 0.67966, so arguments bounding minor arcs by sup|S|·‖μ̂‖₁ cap at 67.97% even with square-root minor arcs (§4). Type I/II arguments are not covered by this cap (§0.8).
- The RH route reaches 76.316% only because it mixes an exceptional-set count with prefix entropy: many candidate windows, one good one. No digit method above has an exceptional-set version that beats this, and §0.4 shows that large deviations inside the windows are invisible to GRH second moments.

### 0.8 Toward a large-deviation DMR law by Mauduit–Rivat / Type I–II (requirement analysis; HYPOTHESIS-level, numerics CHECKED)
Goal: Σ_{x/2<p≤x} w_q(p) ≫ π(x)·E[w_q] for the product tilt w_q (each bit 1 with probability q; w_q = (q/(1−q))^{s_2(m)} up to normalization). A lower bound suffices: numbers with s_2 > (q+ε)L carry a 2^{−cL} share of the w_q-mass and each is counted once, so the bound gives primes in (x/2, x] with ≤ (q+ε)L ones (exact length). Beating 76.316% ones needs q < 0.23684. A Heath-Brown/Harman decomposition needs:
- (I) Type I at level x^{θ_I}: Σ_{d≤x^{θ_I}} |Σ_{n: dn∈(x/2,x]} w_q(dn) − main| ≪ x^{1−δ}E[w_q].
- (II) Type II for N ∈ [x^{α}, x^{1−α}]: |Σ_{m,n} a_m b_n (w_q(mn) − main)| ≪ x^{1−δ}E[w_q] for divisor-bounded a, b.
- Major arcs a/2^k: GRH (a theorem now) covers 2^k ≤ x^{1/2−ε}.

1. **Type II diagonal (exact).** After Cauchy–Schwarz over m, the diagonal n = n' costs E[w_q²]/(N·E[w_q]²) = 2^{L·s(q)}/N with s(q) = log2(2(q² + (1−q)²)). So α ≥ s(q): s = 0.0566 (q = 0.4), 0.2141 (0.3), 0.3219 (0.25), **0.3528 (q = 0.23684)**. The off-diagonal (Mauduit–Rivat carry truncation plus short-block Fourier analysis for tilted weights) is the open core and is not analysed here.
2. **Type I level (CHECKED `typeI/exact_ap_dyadic.py`).** Exact weighted counts of multiples of d in (2^{L−1}, 2^L] for random odd d ≈ 2^{τL}, L = 40 and 48, 12 values of d per point: the median relative error follows the random model 2^{L(τ + s(q) − 1)/2} (for q = 0.24 the median is −0.053·L at τ = 0.6 and −0.027·L at τ = 0.65, against −0.027 and −0.002 predicted). So the empirical Type I level is θ_I ≈ 1 − s(q): 0.647 at q = 0.23684. The complete-sum bound Σ_a |ŵ(a/d)| (`typeI/l1decay.py`) gives only 1 − r(q) ≈ 0.354; the gap is real cancellation, not available from absolute values. A first run over [0, 2^L) looked far worse, but the m = 0 term alone produced that.
3. **Sieve feasibility under idealized inputs** (θ_I = 1 − s, Type II on [s, 1−s]): every factorization has a sub-product in [s, 1−s] unless it has three parts all < s with s > 1/3, or rarer 4-part shapes. So an asymptotic holds iff s(q) < 1/3 ⇔ q > 0.2451 (75.49% ones). For a Harman lower bound, the discarded Buchstab mass (`calc/harman3.py`, `calc/harman4.py`, smallest prime ≥ x^{0.005}) is 0.0081 + 0.0048 at q = 0.23684, 0.077 + 0.115 at q = 0.22, 0.27 + 0.64 at q = 0.20. **If (I) and (II) held at these idealized strengths, the sieve would give primes with ≥ 78% ones (q ≈ 0.22), beating 76.316%.**
4. **Type II off-diagonal structure (CHECKED `typeII/offdiag*.py`).** After Cauchy–Schwarz over m the off-diagonal is C(n,n') = Σ_m w_q(mn)w_q(mn'), normalized to mean 1. A naive i.i.d. model predicts |C − 1| ≈ 2^{sL}/sqrt(M) and fails badly: for q = 0.24, |C − 1| ≈ 4–12 and grows with M. Two structured main terms are responsible:
   - 2-adic: the lowest ≈ log2 M bits of mn and mn' are images of m mod 2^k under the fixed dilation u = n'n^{−1} mod 2^k. This gives a positive-definite function G_2(n'/n mod 2^k).
   - archimedean: the top bits of mn and mn' are smooth functions of m/M along a line of slope n'/n. This gives G_∞(n'/n).
   Dropping the lowest log2 M (+0, +2) bits and the top 4 bits, the middle-bit correlations match the random model 2^{s·(#middle bits)}/sqrt(M) to within about one binary order, across M, N ∈ {2^14, 2^18} and q ∈ {0.24, 0.3, 0.4}. Dropping only the low bits leaves a residual (2^{−2.3} at q = 0.24) that does not decay with M: that is the archimedean term.
   The structured terms are harmless for Λ/μ-type Type II coefficients under GRH (a theorem now). G_2 positive-definite gives Σ b_n b̄_n' G_2(n'/n) = Σ_χ Ĝ_2(χ)|Σ_n b_n χ(n)|² with Ĝ_2 ≥ 0 and Σ_χ Ĝ_2 = G_2(1) = 2^{sk}; GRH bounds the non-principal part by N^{1+ε}2^{sk}, which needs only N ≥ x^{s/(1+s)}. G_∞ is treated the same way with n^{it} twists. Without removing them, a naive pointwise Type II range is [x^s, x^{1−2s}]; then Harman's sieve fails below q ≈ 0.275 (total loss 1.37 at q = 0.27, 13 at q = 0.24; `calc/harmanW.py`), i.e. about 72.5% ones.
   So the refined requirement (II) is: middle-digit decorrelation of tilted weights along dilations, at random-model strength, for N ∈ [x^{0.353}, x^{0.647}]. In the Mauduit–Rivat chain (van der Corput then carry truncation), tilts add one new layer. The high parts of mn and m(n+r) coincide off rare carries, so their product w_high(mn)² does not cancel. It stays as a positive weight with mean 2^{s(L−μ2)}, and must be shown equidistributed against the mid-window Fourier phases. That is a Type I-like statement for the squared tilt, which the Type I numerics in item 2 make plausible.
5. **Can a Mauduit–Rivat chain close at q = 0.2368? (heuristic accounting; rows 2–3 superseded by item 6, which shows the chain fails for every tilt).** After van der Corput, the high digits contribute an uncancelled factor E[w_high²] = 2^{s(q)·(L−μ2)}, i.e. s per high bit. The mid window of length ℓ must save more than that. For tilts Σ_h |F_ℓ(h)|² = 2^{sℓ} (not 1, as for unimodular f), so the typical size of a nonzero-frequency coefficient is 2^{−ℓ(1−s)/2}. The uniform L∞ decay outside dyadic major arcs is far weaker: about 0.08 bits per bit at q = 0.24 from orbit points at distance ≥ 1/8 from 0. So the chain must use averaged decay ((1−s)/2 per bit). Resulting Type II window and Harman total loss (`calc/harmanW.py`, `calc/harmanLW.py`):

| scenario for the M–R window | Type II range | closes for | ones reached |
|---|---|---|---|
| naive: no 2-adic/archimedean removal | [s, 1−2s] | q ≳ 0.275 | ≈ 72.5% |
| window ≈ high part (ℓ ≈ L − μ2) | asymptotic iff s < 1/3 | q > 0.2451 | 75.49% |
| window uses all ≈ log2 M low bits | [s, (1−s)/(1+s)] ∪ mirror | loss 0.61 at q = 0.2368, 1.67 at q = 0.23 | ≈ 76.6% (q ≈ 0.234) |
| full random-model range | [s, 1−s] | loss 0.013 at q = 0.2368, 0.19 at q = 0.22 | ≈ 78% |

Only the last two rows beat 76.316%, and the third only by about 0.3 points. The decisive technical question is therefore how long a digit window a tilted Mauduit–Rivat truncation can afford, relative to log2 M, before the geometric sums over m and the carry losses break.
6. **DEAD END (method): the standard Mauduit–Rivat Type II chain cannot handle any tilt q ≠ 1/2** (structural computation; numerics CHECKED `typeII/g2.py`). M–R and Menon (arXiv 2611.37382, Lemma "Type II") apply Cauchy–Schwarz in the short variable m, van der Corput in the long variable n with shift r ≤ R, truncate to the low λ digits (2^λ ≍ MR²), then remove the coefficients b_n by the triangle inequality. Two things break for tilted weights:
   - High-digit duplication: off the carry set, the digits of m(n+r) and mn above λ coincide. For unimodular g, g_high(m(n+r))·ḡ_high(mn) = |g_high|² = 1. For the error part of a tilt the factor is (w_high − E w_high)² ≥ 0, with mean Var(w_high) ≍ 2^{s(q)(L−λ)}. It never cancels, so the chain's bound is no better than trivial.
   - Low-digit 2-adic correlation: summing over m on Z/2^λ gives the complete correlation G_2(u_n) = E_y w(y)w(u_n y), u_n = (n+r)/n. M–R need E_n |G_2(u_n) − 1| → 0. For tilts, E_u |G_2(u) − 1| = 0.42 (q = 0.24), 0.22 (0.3), 0.05 (0.4) at λ = 12 and again 0.42, 0.22, 0.05 at λ = 16. It is Θ(1), against 0 for q = 1/2.
   This explains why no large-deviation analogue of Drmota–Mauduit–Rivat follows from their machinery.
7. **What remains possible: direct Cauchy–Schwarz without van der Corput.** Keep all pairs (n, n'). The true off-diagonal C(n,n') = G_2(n'/n)·G_∞(n'/n)·C_mid(n,n'): the two structured factors are GRH-controlled for Λ/μ-type coefficients (item 4), and C_mid is random-like (item 4 numerics). A pointwise bound |C_mid(n,n') − 1| ≪ 2^{s·#mid}/M^{1/2−ε} for all but few pairs would give Type II on [x^s, x^{1/(1+2s)}] ∪ mirror = [0.353, 0.647] at q = 0.2368, the full idealized range (Harman loss ≈ 0.013). Proving such bilinear middle-digit decorrelation by Fourier analysis in m loses the tilt's ℓ¹ norm (rate r(q) ≈ 0.6 at q = 0.24), so it needs a new idea. This is the exact point where the digit route to > 76.316% ones is stuck.
Conclusion: no barrier found here blocks the digit route, but the standard Mauduit–Rivat Type II chain is dead for tilts (item 6). Given GRH, the route reduces to two statements about tilted digit weights, both supported numerically and neither proved: (I) a level of distribution x^{0.647}, and (II) pointwise bilinear middle-digit decorrelation C_mid(n,n') for N ∈ [x^{0.353}, x^{0.647}] (item 7). With them, Harman's sieve gives ≈ 78% ones. If the structured 2-adic and archimedean terms are not removed, the route stops near 72.5%.

## 1. Ledger: input → statement for n − p → coefficient

Coefficient = best c with f(n) <= (c+o(1))L for every large n (equivalently, via G2, primes with >= (1−c)L ones in every dyadic range, for the Mersenne case).

| input (status) | sparse-pattern statement it gives for every n | coefficient |
|---|---|---|
| PNT + binomial tail (classical) | n − p uniform in a long range | 1/2 |
| DMR 2009 Thm 1.1 (G2's input) | only at Mersenne targets, central window | 1/2 − (1/2−ε)sqrt(log L / L) |
| Bourgain II, arXiv 1307.0398 (published) | n − p has a prescribed run of (c_B L − 3) bits anywhere (§3, PROVED transfer) | (1 − c_B)/2, c_B unspecified |
| Swaenepoel PLMS 121 (2020), c(2) = 0.0021 | same with explicit c | 0.49895 |
| Maynard large base (G2's input; A05) | at Mersenne targets: top b/5 bits of each 2^b-digit forced | 0.4 |
| Huxley 7/12 (published) | n − p < n^{7/12+ε} | 0.29167 |
| Chen–Gupta–Li 2507.08296 Cor 1.5 (preprint) | n − p in {r0} + 2^a[0, n^{17/30+ε}), any a (A09) | 17/60 = 0.28333 |
| Banks–Shparlinski 0.4736 (A09, scope unverified for base 2) | AP mod 2^m, full interval | 0.2632 |
| Baker–Harman–Pintz 2001 (published) | n − p < n^{0.525}, ≫ n^{0.525}/log n primes | 0.2625 |
| Li, 2308.04458v8 (preprint) | n − p < n^{0.52} | 0.26 |
| 2610.18923 (preprint): [x − x^{0.52−c}, x] | n − p < n^{0.52−c}, c computable, unspecified | 0.26 − c/2; beats α* iff c > 0.004048 |
| Gafni–Tao 2505.24017 (preprint) μ(θ) + A05 entropy | disjoint deficient intervals ≤ X^{μ(θ)−θ} | 17/60 pointwise (θ > 17/30, μ = −∞); with exceptional sets ≥ 0.3075 for θ < 17/30 (0.3173 at θ = 0.5) |
| Järviniemi 2212.10965 Thm "many" (θ, γ) = (0.5, 0.07) | prefix-sparse union of windows | 0.25987 |
| Järviniemi (0.45, 0.18) — record before RH | prefix-sparse union of windows (A05) | α* = 0.2579761 |
| **RH (theorem since 11/2026; A04 R2, §0.1) — new record** | (θ, γ) = (θ, 1−2θ), optimum θ = 0.39225 | **0.2368378** |
| RH single window / GRH cylinders (§0.3) | n − p < n^{1/2+ε}; or n − p zero outside one block of length L/2 + O(log L) | 1/4 |
| Cramér-type gaps ≪ log² | n − p < log² n | 2·log_2 log n / L → 0, f(n) = O(log log n) |

Proof of each row (PROVED): a positive-proportion prime count in (n − n^θ, n] gives θ/2 by the Hoeffding argument of A09 §1 (abundance refinement); a (θ, γ) disjoint-deficiency bound gives θ/2 + (1−θ)h(γ/(1−θ)) by A05 ENTROPY.md (its proof never uses more than the stated count). Gafni–Tao's μ(θ) (Lebesgue measure of x with PNT failing in [x, x+x^θ]) converts to a disjoint-deficiency bound with γ = μ(θ) − θ: N disjoint deficient intervals of length a^θ give measure ≥ N·a^θ/2 of x whose half-length interval fails (threshold doubled). Gafni–Tao numbers from their Theorem 1.3 with their Table 1 (my implementation, `calc/mu_gt.py`; agrees with A04's 0.88 at θ = 0.40 and 0.785 at 0.50; their refined bound with μ_4 is somewhat stronger; reaching α* at θ = 0.45 would need μ(0.45) < 0.63, against 0.825 from Theorem 1.3, and Järviniemi's Harman-sieve input already gives 0.63 there).

## 2. Break-even targets (PROVED formula, CHECKED numerics `calc/breakeven.py`)

From A05's ENTROPY.md, a (θ, γ) input gives coefficient c(θ, γ) = θ/2 + (1−θ)h(γ/(1−θ)); since h is increasing, c(θ, γ) < α* iff γ < g*(θ) := (1−θ)·H((α* − θ/2)/(1−θ)) for θ < 2α*. For θ ≥ 2α* = 0.5159523 nothing short of a pointwise (γ = −∞) statement helps, and a pointwise positive-proportion statement at θ helps iff θ < 0.5159523.

| θ | g*(θ) needed | Järviniemi chord 0.18 − 2.2(θ−0.45) | c on chord | RH γ = 1−2θ |
|---|---|---|---|---|
| 0.40 | 0.2749 | — | — | 0.20 |
| 0.44 | 0.2003 | — | — | 0.12 |
| 0.45 | 0.1800 | 0.1800 (proved) | 0.257976 | 0.10 |
| 0.46 | 0.1588 | 0.1580 | 0.257790 | 0.08 |
| 0.47 | 0.1365 | 0.1360 | 0.257881 | 0.06 |
| 0.48 | 0.1127 | 0.1140 | 0.258241 | 0.04 |
| 0.50 | 0.0590 | 0.0700 (proved) | 0.259872 | 0.00 |
| 0.515 | 0.0054 | — | — | — |

Reading: Järviniemi remarks (2212.10965 §1) that his method gives bounds for every c in (0.45, 0.5). Even if those bounds lay on the chord, the record would move only to ≈ 0.25779. The trivial monotonicity γ(θ') ≤ γ(θ) − (θ'−θ) (split a deficient long interval into short ones; PROVED, one line) gives 0.2635 at θ' = 0.47: useless. A real improvement needs either a short-interval exponent below 0.51595 or new large-value input (Guth–Maynard / Chen–Gupta–Li) fed into Järviniemi's Harman-sieve computation; the latter is a full paper, not attempted.

## 3. PROVED: Bourgain / Swaenepoel transfer to differences n − p

**Lemma (cost one bit per run).** Let c > 0 be an admissible proportion for prescribed-digit primes in base 2 (Bourgain II with c_B, or Swaenepoel with c(2) = 0.0021 and her hypotheses: positions 0 and top prescribed, digit 0 odd, top digit 1). Let 2^{L−1} <= n < 2^L, and T ⊂ [1, L−3] a union of ρ maximal runs with |T| + ρ + 2 <= c(L−1). For any values (v_i)_{i∈T} there are (1+o(1))·2^{L−1−|T|−ρ−2}·2/log(2^{L−1}) primes p ∈ [2^{L−2}, 2^{L−1}) (constant adjusted by one bit if a run starts at position 1) such that the binary digits of r = n − p satisfy r_i = v_i for all i ∈ T. Uniform in n, T, v.

Proof. Write b_i for the borrow into bit i of n − p (b_0 = 0). From A05 BORROWS.md: r_i = n_i ⊕ p_i ⊕ b_i and b_{i+1} = b_i if n_i = p_i, else p_i. Prescribe p as follows: p_0 = 1, p_{L−2} = 1 (top bit of an (L−1)-bit integer), so p ∈ [2^{L−2}, 2^{L−1}) ⊂ (0, n). For each maximal run [s, e] ⊂ T with s >= 2 prescribe p_{s−1} = 1 − n_{s−1}; then b_s = p_{s−1} is determined. If s = 1, b_1 = [n_0 < p_0] = 1 − n_0 is already determined. Inside the run, for k = s, ..., e in increasing order, set p_k = n_k ⊕ v_k ⊕ b_k; then r_k = v_k, and b_{k+1} is determined by n_k, p_k, b_k. The prescribed positions s−1 lie outside T by maximality, are distinct for distinct runs, and are <= L−4, so no position is prescribed twice. The resulting cylinder has |T| + ρ + 2 prescribed bits (one fewer if a run starts at 1), and its primes all have the required pattern. Apply Bourgain II / Swaenepoel Theorem 1 in length L−1. ∎

**Consequence (exact reach of these inputs for f).** Take one run T of length t = ⌊c(L−1)⌋ − 3 and v = 0. On the free positions F of the cylinder, the map p ↦ (r_i)_{i∈F} is a bijection (A05 BORROWS.md, projection lemma), so r restricted to F is uniform over the cylinder. Positions outside T ∪ F number <= 4. By Hoeffding, all but a fraction L^{−2} of the cylinder has s_2(r) <= |F|/2 + sqrt(|F| log L) + 4; the primes form a fraction ≍ 1/L, so some prime p <= n has s_2(n−p) <= (L − t)/2 + O(sqrt(L log L)). Hence f(n) <= ((1−c)/2 + o(1))L for every n: 0.49895 with Swaenepoel's c(2). The run may be placed anywhere, so "n − p has a run of cL − O(1) zeros at any prescribed location" holds for every n. Spread patterns cost up to a factor 2 (one helper bit per isolated position).

## 4. Prescribed bits vs the 74.2% frontier

**PROVED (counting).** A cylinder statement giving primes with prescribed ones on a fraction c of positions and uniform remaining bits yields (1 + c)/2·L ones; 74.2% needs c >= 2(0.742) − 1 = 0.484 globally.

**PROVED (H1 implication).** Suppose for some θ, c' ∈ (0,1): every large x has ≫ x^θ/log x primes in (x − x^θ, x] whose digits on an arbitrary set S of runs of total length c'θL inside [1, θL) take arbitrary prescribed values, with O(1) runs. Then, by the lemma of §3 applied inside the window (the window is a top-block cylinder), f(n) <= (θ(1−c')/2 + o(1))L. This beats α* iff c' > 1 − 2α*/θ: 0.00778 (θ = 0.52), 0.01723 (θ = 0.525), 0.0619 (θ = 0.55), 0.0895 (θ = 17/30). HYPOTHESIS H1 at θ = 0.52 with c' = 0.0078 would be the smallest known sufficient "prescribed digits in short intervals" statement. Status: no prescribed-digit theorem in short intervals is known to me. Bourgain's major arcs need asymptotics in progressions mod 2^k inside the window (Chen–Gupta–Li supply these only for windows ≥ x^{17/30}); BHP/Li use Harman-sieve lower bounds whose Type I/II information has not been established for cylinders.

**DEAD END (bottom-block prescriptions).** Prescribing the lowest δL bits (an AP mod 2^{δL}) as ones inside a window x^θ near 2^L, with asymptotics needing θ − δ > 17/30 (CGL), gives a ones fraction (1−θ) + δ + (θ−δ)/2 = 1 − (θ−δ)/2 < 1 − 17/60, independent of how θ and δ are split: coefficient 17/60, as A09 found. Under any "conductor-scaling" input (mod-2^m window x^θ behaves like a plain window x^{θ−δ}), adding the residue class strictly worsens the entropy term, because x ↦ x·h(γ/x) is decreasing (h convex with h(0) = 0, so h(y) <= y·h'(y)).

**Fourier ℓ¹ barrier for sup×ℓ¹ minor-arc bounds only (PROVED lower bound, CHECKED exact rates; `fourier/l1.py`, `fourier/rates.py`). Not a barrier for Type I/II methods.** For the product measure μ_q with each bit 1 independently with probability q on Z/2^L:

| q (ones fraction) | log_2 Σ_t |μ̂_q(t)| / L |
|---|---|
| 0.55 | 0.245 |
| 0.60 | 0.355 |
| 0.6797 | 0.500 |
| 0.70 | 0.535 |
| 0.742 | 0.604 (A05's rigorous lower bound: 0.569) |

A minor-arc bound of the form (minor-arc contribution) <= sup_minor|S(α)| · ||μ̂||_1 against a main term N/log N needs sup|S| <= N^{1−rate}: square-root minor arcs stop at 67.97% ones, Vinogradov N^{4/5} at 53.3%. For cylinders with r prescribed bits, Parseval gives ||Ĉ/|C|||_1 >= 2^r with near-equality (up to log) for a top block; spread prescriptions measured at 1.33 (density 1/2), 1.59 (1/3), 1.80 (1/4) bits of ℓ¹ per prescribed bit. So within Bourgain-type circle methods the most efficient prescription is the top block, i.e. a short interval; prescribing digits cannot reach the frontier in a way short intervals do not.

## 5. PROVED: power-saving exceptional sets at budget cL

Let E_k(X) = #{n <= X : f(n) > k}. For fixed c > 0 and any θ < 2c:

E_{cL}(X) ≪ X^{μ(θ)+ε},  and, from Järviniemi (θ,γ) ∈ {(0.45, 0.18), (0.5, 0.07)} with c > θ/2, E_{cL}(X) ≪ X^{θ+γ+ε}.

Proof. If n is large and PNT holds in [x, x+x^θ] with x = n − n^θ up to factor 1/3 (x ∉ E_{1/3}(X, θ) of Gafni–Tao), the interval holds ≥ x^θ/(4 log x) primes (higher prime powers in it number ≪ x^{θ−1/2} + log x, each of weight ≤ log 3x), and the Hoeffding argument gives f(n) <= θL/2 + O(sqrt(L log L)) < cL. Shifting x by <= 1 changes the Λ-sum by O(log x), so integers n with x(n) ∈ E_{1/3} number ≪ |E_{1/4}(X, θ)| + 1 ≪ X^{μ(θ)+ε}. For the Järviniemi form, choose a maximal disjoint subfamily of the deficient windows (n − n^θ, n]; every deficient window meets a chosen one, so deficient n lie within 3X^θ of the <= CX^{γ+ν} chosen starts. ∎

Values (μ from Gafni–Tao Theorem 1.3 + Table 1, my implementation): c = 0.07: X^{0.9954}; 0.08: X^{0.9815}; 0.1: X^{0.9538}; 0.125: X^{0.9219}; 0.15: X^{0.910}; 0.2: X^{0.880}; c > 0.225: X^{0.63}; c > 0.25: X^{0.57}; c > α*: E = 0 eventually; under RH X^{1−2c}. Compare A02 claim 9: X·e^{−k/200} = X^{1 − c/138.6} at k = cL; the new bound is better for c > 0.0670, A02 remains the only power-type bound for bounded or slowly growing k. For F1: this does not touch the fixed-k polylog target.

## 6. CHECKED: primes with few zeros / few ones, every length L <= 6000 (code A and code B agree: 5998 witnesses re-verified, full rescans for L <= 2500, 0 mismatches)

Codes: `sparse/sparse_primes.py` (A: gmpy2 BPSW + 10 MR, trial division to 2000) and `sparse/crosscheck_B.py` (B: pure CPython big integers, own strong base-2 MR + strong Lucas (Selfridge A), own trial division; re-verifies every witness, and fully re-scans all smaller-weight candidates for L <= FULLMAX). Compositeness claims are rigorous (an MR/Lucas failure or a small factor is a certificate); prime witnesses are BPSW probable primes (no counterexample to BPSW is known; not proved prime).

Results (L = 3..6000, all 5998 lengths):
- z(L) ∈ {0, 1, 2} for every L: z = 0 at the 19 Mersenne exponents ≤ 6000 (exactly the known list 3, 5, ..., 4253, 4423), z = 1 at 5200 lengths, z = 2 at 779 (13.0%). z ≥ 2 is concentrated at L ≡ 3 mod 4 (660 of 1500), the class where 3 and 5 kill many 1-zero candidates.
- w(L) ∈ {2, 3, 4}: w = 2 exactly at the Fermat primes 5, 17, 257, 65537; w = 3 at 5173 lengths; w = 4 at 821 (13.7%), concentrated at L ≡ 1 mod 4 (590 of 1499).
- Totals: 23,021 primes with exactly one zero and 17,507 with exactly three ones.
- Model (Cramér with local factors at odd primes < 2000): predicted 23,454 one-zero primes (observed −1.8%), 17,794 three-one primes (−1.6%), 748.6 lengths with z ≥ 2 (observed 779) and 803.5 with w ≥ 4 (observed 821). Agreement in every dyadic bin (`sparse/SUMMARY.md`).

Consequence: by f(2^L − 1) = min_m (L−m) + z(m) <= z(L) and f(2^L) = f(2^L−1) + 1, the Mersenne-type targets have f <= 2 (odd) and f <= 3 (even) throughout L <= 6000. The YES-side necessary condition Y4 (A10) holds with K = 2 in range; this family is not a NO mechanism.

## 7. itsdavis technique leads (read, judged)

- ge-le-essential-components (deterministic + polynomial pages): polylog-size sets H containing all powers of 2 with A + H gaining density for every A of density α, via a triangular coordinate change that makes shifts sparse so a Hamming ball barely moves. Judgment: this is the same mechanism as A05/A10's deletion barriers (Hamming balls nearly invariant under sparse shifts), not a prime input. It explains why density-type information cannot see bounded budgets; it gives nothing toward primes with sparse digits. No F2 use.
- erdos-ruzsa-prime-covers: missing-prime lower sieve beyond sqrt for bounded reciprocal cost. Relevant to F1/F3 (covering side), not to digit patterns.

## 8. What would move F2's frontier (ranked by plausibility)

1. 2610.18923's computable c in [x − x^{0.52−c}, x] with c > 0.00405 (needs Li's Harman-sieve computation rerun with γ*(θ); numerical, plausible). Gives α < α*.
2. Järviniemi's computation at θ ∈ (0.45, 0.5) with Guth–Maynard/CGL large values, landing below g*(θ) (table §2).
3. H1: prescribed digits inside x^{0.52} windows at c' > 0.0078 (no method known).
4. Anything that reaches the YES side: primes in polylog-size digit-structured sets for every n. No known technique; every input here needs sets of size ≥ n^{0.52}.

## Files

- `calc/breakeven.py`, `calc/B.py` (entropy formulas), `calc/mu_gt.py` (Gafni–Tao Theorem 1.3 with Table 1).
- `fourier/l1.py`, `fourier/rates.py` (exact ℓ¹ sums of digit weights).
- `sparse/sparse_primes.py` (code A), `sparse/crosscheck_B.py` (code B), `sparse/model.py`, `sparse/run_A.jsonl` (raw), `sparse/SUMMARY.md`.
- `src/` arXiv sources consulted: 2505.24017 (Gafni–Tao), 2212.10965v2 (Järviniemi), 2610.18923, 1307.0398 (Bourgain II), 1105.3895 (Bourgain I).

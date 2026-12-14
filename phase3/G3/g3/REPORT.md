# G3 (red team) report v6: NO-side mechanisms beyond congruences, Erdős #10

v6 applies the referee verdicts on v4 (restart/referee/phase3-G3-v4.md, an internal note): S3, C5, SQ(i) SOUND; fixes to the F1 range, the Lemma P uncovered set, SQ(i) wording, and the C5/C6 labels. v4 applied the referee verdicts on milestones 2–3 (restart/referee/phase3-G3-m2-m3.md, an internal note): C1, C2, K1, S2 SOUND. Fixes: K2 wording, S3 proof extended, C3 counts, F1 range and hypothesis, Lemma P consequence (a), Q2 excludes complete-period pairs, SQ(i) top-prime accounting.

[agent]. Labels: PROVED (hand proof, needs referee), CHECKED (reproducible exact computation), HYPOTHESIS, DEAD END.
Notation: H = bit length of n; E_K(H) = K-subsets (or ordered K-tuples) of [0,H); s(A) = Σ 2^a; q an odd prime, d = d_q = ord_q 2, G = <2> mod q;
G_H = {2^a mod q : a < H}; r_2(c) = #{(x,y) ∈ G² : x + y = c}; R_2(q) = max_{c≠0} r_2(c); R_2^{(H)}(q) is the same with x, y ∈ G_H;
M_3(q) = max_β #{(x,y,z) ∈ G³ : x+y+z = β}/d³; T_q^{(K)} = max_β #{a ∈ [0,H)^K ordered : Σ 2^{a_i} ≡ β (q)}.
CRT budget: a covering construction (Crocker/Pan/DSZ type) uses W ≤ n^A, i.e. Σ_{q|W} log_2 q ≤ A·H.

## Summary

| # | Result | Label |
|---|---|---|
| S1 | Full-rank exponent families: n − Σ 2^{α_i} Y^{m_i} is absolutely irreducible for k ≥ 2 | PROVED (F3 has the same theorem independently; with referee) |
| S2 | Rank-2 conic families at k = 3 factor iff α+γ = 2β−2, and for odd n only if n is a square | PROVED |
| S3 | Parallelogram rank-2 families never factor (Kummer + sign obstruction; any edge vectors) | PROVED (v4 proof) |
| C1 | M_3(q) ≤ (1 + R_2(q))/d² | PROVED |
| C2 | If d_q ≥ 2H: T_q^{(K)} ≤ H^{K−2}·R_2^{(H)}(q) ≤ H^{K−2}·min(H, R_2(q)) | PROVED |
| C3 | Exact R_2 for all 1049 primitive factors of Φ_d(2), 8 ≤ d ≤ 400 (my run: 968; the referee completed the 20 missing d and 6 primes > 2^256, maxima unchanged); exact M_3 for 419 with d ≤ 200 | CHECKED (two codes) |
| C4 | R_2(q) ≤ C(d²/q + log q) (Poisson model) | HYPOTHESIS (data: ≤ 17 for q ≥ d², ≤ 11 for q ≥ d⁴) |
| F1 | FGKMT-type "large primes repair many survivors": no boost over natural density under C4-inc; unconditionally excluded for q > 2^{H+1}, and for d ≥ 2H with 8(t^{1/3}+1)² ≤ cH and q ≥ 4t(t^{1/3}+1) | PROVED (conditional part labelled) |
| F2 | Exhaustive T_q for all primes q ≤ 1.4·10⁶ at H = 32, 48, 64: large primes reach only O(H), via sparse multiples of q | CHECKED |
| K1 | Korobov for any modulus: \|Σ_{a<N} e(t2^a/m)\| ≤ (N/T + 1 + log m)·√m, gcd(t,m)=1, T = ord_m 2 | PROVED (classical; proof included) |
| K2 | K-fold power sums mod m: Fourier error ≤ max\|φ\|^{K−2}/H; Korobov gives level ≥ H^{2−2/K−ε} (what the method certifies, not an upper bound on the true level) | PROVED |
| SQ | Square-root coincidence: certifying "no covering" by a lower-bound sieve needs level H^{2+η+o(1)} (SOUND as a necessary level); Korobov stops below H²; under square-root GP cancellation the level is H^{K/2}, so budget ≥ 5 | PROVED (i, ii) / HYPOTHESIS → implication (iii) |
| P | Pairs (q, q'): joint GP sum ≤ H^{1−η} when d ≤ H^η; when d ≤ H^{1/2−2η}/(√A log H) and gcd(d,d') is small; or when √(AH)H^{2η}log H ≤ d ≤ H^{1−2η} with d'' ≥ H^{2η}. Uncovered: (i) H^η < d below the √H window with large gcd; (ii) the √H window at any gcd; (iii) (b)-range with d'' < H^{2η}, which is complete-period | PROVED ((a), (b), consequence (b) SOUND; consequence (a) restated in v4) |
| Q2 | Two-prime short GP sums for non-complete-period pairs (lcm(d,d') ≥ H^{1−ε}), orders outside Lemma P's range: \|Σ_{a<H} e(t2^a/q + t'2^a/q')\| ≤ H^{1−η} | HYPOTHESIS: the minimal open input; CHECKED numerically ≈ 3√H |
| Q3 | Triple moduli m ≈ H^{2.3–2.5}: generic max\|Σ\| ≈ 3.3–4.2√H | CHECKED |
| Ω | ω of the primitive part of Φ_d(2) ≤ 1.38·log d for d ≤ 400; Σ_d #{q ≥ d^{4/3} of order d}/d² converges (dyadic blocks halve) | CHECKED (evidence for Omega on average) |
| C5 | Adversarial (local-search) residues for all primes ≤ 2H leave ≈ 0.13–0.17 of E_3(H) uncovered (H ≤ 90); gain over random ≈ 1.6, flat in H | CHECKED (local-search bound, not a certificate) |
| C6 | Primes up to 32H: at fixed bits/H the uncovered fraction is flat in H (≈0.085 at Y = 8H for H = 40, 60, 80); adversarial gain grows only with bits/H | CHECKED (local-search bound) |
| D | Dead ends and what each would need | DEAD END list |

Bottom line (details in §7). No non-congruence NO mechanism survives.
- Algebraic identities are dead on full-rank families (S1). Lower-rank families are thin, O(H^{k−1}) members each.
- Moduli growing with n split two ways:
  - Large-order primes: individually weak (F3 Theorem B, C1, C2, C4). Relative to the small-prime survivors they still have to be sieved, not union-bounded (SQ(i)).
  - Small primes ≤ A·H: these must cooperate like a covering system. Showing they cannot is exactly a sieve problem with level beyond H², i.e. beyond Korobov's √m for geometric progressions (SQ).
- FGKMT-style probabilistic repair gives no boost over natural density under C4-inc. Primes q ≥ H² with d_q ≥ 2H cover O(A·H^{K−1}) in total (F1, F2). Large primes of small order (d < 2H) belong to the head.
- A NO answer through coverings therefore needs short geometric progressions mod m ≈ H² to be badly non-equidistributed. The YES side needs the opposite and much more (see §5).

## 1. Algebraic and Schinzel-type obstructions

S1 (PROVED; F3 Theorem A independently).
Statement: fix n ≠ 0, k ≥ 2, a0 ∈ Z^k and an integer k×k matrix M with det M ≠ 0. Put Y_j = 2^{u_j}. Then P(Y) = n − Σ_i 2^{a0_i} Y^{m_i} (rows m_i of M) is irreducible in C[Y^{±1}] up to monomial units.
Proof:
1. Put W_i = Y^{m_i}. V = {Σ c_i W_i = n} ⊂ G_m^k is irreducible, with function field C(W_1..W_{k−1}).
2. In the UFD C[W_1..W_{k−1}], the elements W_1, ..., W_{k−1} and W_k = (n − Σ_{i<k} c_i W_i)/c_k are pairwise non-associate primes. W_k is a non-monomial linear form because n ≠ 0 and k ≥ 2.
3. So Π W_i^{e_i} is an N-th power in C(V) only if N divides every e_i. Hence Y ↦ W adjoins a Kummer extension of full degree |det M|.
4. The preimage of V is therefore irreducible, and so is P.
Meaning: on any positive-density family (full rank), simultaneous compositeness can only come from fixed divisors, i.e. congruences. The k = 1 Sierpiński mechanism "partial algebraic factorization + covering" (k·2^n + 1 with k a square or fourth power) does not lift to k ≥ 2.

S2 (PROVED). Take the rank-2 family a = (2u+α, u+v+β, 2v+γ) at k = 3, so P = n − 2^α X² − 2^β XY − 2^γ Y².
- P is reducible over C iff the ternary form [[2^α, 2^{β−1}, 0], [2^{β−1}, 2^γ, 0], [0, 0, −n]] is degenerate, i.e. n(2^{α+γ} − 2^{2β−2}) = 0, i.e. α + γ = 2β − 2.
- Then P = n − 2^α(X + 2^{(γ−α)/2}Y)². For odd n this is reducible over Q iff α is even and n is a perfect square.
- Example: (2^a + 2^b)² = 4^a + 2^{a+b+1} + 4^b with n = z².

S3 (PROVED; v4 proof covers non-primitive edge vectors). Take a family whose Newton polygon is the parallelogram 0, m1, m2, m1+m2, with m1, m2 independent (not necessarily primitive).
1. Put Y1 = X^{m1}, Y2 = X^{m2}, so P = P̃(Y1,Y2) with P̃ = (n − c2Y2) − Y1(c1 + c3Y2).
2. P̃ is linear in Y1, so it is irreducible in C[Y1,Y2] unless n − c2Y2 and c1 + c3Y2 share a root. That needs n/c2 = −c1/c3, impossible since all are positive.
3. V = {P̃ = 0} has function field C(Y2), with Y1 = (n − c2Y2)/(c1 + c3Y2). In C[Y2] the elements Y2, n − c2Y2 and c1 + c3Y2 are pairwise non-associate primes (n, c1 ≠ 0).
4. So Y1^{e1}Y2^{e2} is an N-th power in C(V) only if N | e1, e2. As in S1, the Kummer extension for X ↦ (X^{m1}, X^{m2}) has full degree |det(m1,m2)|, so P(X) is irreducible.
(For primitive edges the direct form (aX^{m1}+b)(cX^{m2}+e) with ac = −c3, ae = −c1, bc = −c2, be = n gives c1c2 = −c3n < 0 at once; step 4 handles the general case.)
- Ostrowski (Newt(FG) = Newt(F) + Newt(G)) reduces the full rank-2 classification at k = 3 to Minkowski-decomposable 4-point polygons: k·T0 triangles (conic, S2), parallelograms (S3), trapezoids and triangle+triangle quadrilaterals (left to F3).
Cyclotomic and Aurifeuillian factors are fixed-divisor (congruence) phenomena. They are covered by A01 Thm 3 (densities 1, 1/4, 3/7) and A10 N5, and are not repeated here.

## 2. Per-prime capacity of growing moduli

C1 (PROVED). r_3(β) = Σ_{z∈G} r_2(β − z). The term β − z = 0 occurs at most once and r_2(0) ≤ d, so r_3(β) ≤ d + (d−1)R_2(q). Hence M_3(q) ≤ (1 + R_2(q))/d².
Consequence: the d^{-4/3} bound (A01 Lemma 1(d)) is exactly Shkredov–Vyugin's R_2 ≪ d^{2/3}. F3's middle range [H^{1/2}, H^{3/4}] closes under any bound R_2 ≪ d^{2/3−δ} for q ≥ d^{4/3}.

C2 (PROVED). Let d_q ≥ 2H. Then 2^a + 2^b ≢ 0 for a, b < H, since that would need b − a ≡ d/2 (mod d) with |b − a| < H ≤ d/2. Fix the last K−2 exponents; the first two satisfy 2^{a1} + 2^{a2} ≡ γ ≠ 0. So T_q^{(K)} ≤ H^{K−2}·R_2^{(H)}(q).

C3 (CHECKED). Programs exp/cap3.c and exp/cap2.c: exact 256-bit residue counting; reproduces A01's counts 3, 13, 33, 597.
- My run: 968 primitive prime factors of Φ_d(2), d ≤ 400 (A01's json lacks 20 values of d; 6 primes above 2^256 were dropped). The referee completed the set to all 1049 primitive factors with an independent code; the maxima below are unchanged.

| range | primes | max R_2 | note |
|---|---|---|---|
| q < d^{4/3} | 107 | 387 (q = 389, d = 388) | Gauss-period regime; M_3 − 1/q ≤ 0.53·√q/d² |
| d^{4/3} ≤ q < d² | 143 | 56 (q = 2969, d = 371; √q = 54.5) | R_2 ≤ 1.34·d^{2/3} |
| d² ≤ q < d⁴ | 284 | 17 | |
| q ≥ d⁴ | 434 | 11 | histogram 2:245, 4:106, 6:40, 9:32, 11:11 |

- Exact M_3 for the 419 primitive factors with d ≤ 200: for q ≥ d⁴ the maximal ordered count is exactly 9d for even d (from x + (−x) = 0) and 6 for odd d. So M_3 − 1/q ≤ 9/d² there. Over q ≥ d^{4/3}, max (M_3 − 1/q)·d^{4/3} = 0.68, at q ≈ 20d.

C4 (HYPOTHESIS). R_2(q) ≤ C(d²/q + log q), the Poisson model for a random d-set in F_q, consistent with all data above.
Omega data (CHECKED, same factorizations): max_d ω_prim(Φ_d(2))/log d = 1.38 (d = 333); average ω over (D/2, D] = 1.64, 2.02, 2.52, 3.11 for D = 50, 100, 200, 400 (≈ 0.5·log d). Σ_{d≤D} #{q ≥ d^{4/3}, ord d}/d² = 0.270, 0.287, 0.298, 0.304, with dyadic increments 0.026, 0.016, 0.011, 0.006.
Under C4, the structured capacity per prime is ≤ C·log q/d². Summed under the bit budget, Σ_q log q/d_q² ≤ A·H/D² over primes with d ≥ D. That is o(1) for D = H^{1/2+δ}. Below H^{1/2} one still needs Omega on average (F3's option b).


C5 (CHECKED as a local-search bound, not a certificate: coordinate ascent finds good residues, not provably optimal ones; exp/adv_cover.py, the CRT regime itself): primes q ≤ c·H with c = 1, 2 (bit cost 1.05–2.6·H), adversarial residues, distinct-exponent triples E_3(H):

| H | primes ≤ | uncovered, optimized | uncovered, random | Π(1−1/q) | random/optimized |
|---|---|---|---|---|---|
| 30 | 30 / 60 | 0.199 / 0.148 | 0.326 / 0.272 | 0.316 / 0.268 | 1.64 / 1.84 |
| 45 | 45 / 90 | 0.171 / 0.136 | 0.283 / 0.234 | 0.283 / 0.243 | 1.66 / 1.72 |
| 60 | 60 / 120 | 0.173 / 0.138 | 0.271 / 0.239 | 0.268 / 0.230 | 1.56 / 1.73 |
| 90 | 90 / 180 | 0.153 / 0.127 | 0.235 / 0.210 | 0.243 / 0.213 | 1.53 / 1.66 |

Adversarial residues beat independence by a bounded factor of about 1.6 (A01 6c saw 1.3–1.7 at other parameters). The optimized leftover is about 0.15·|E_3| ≈ H³/40, far above the c·H that a CD construction needs. There is no covering-system phenomenon in the CRT regime at budget 3.

C6 (CHECKED as a local-search bound, not a certificate; exp/adv_cover2.py; incremental coordinate ascent, 3–4 sweeps): moduli growing past H. All primes q ≤ Y with Y/H ∈ {1, 2, 4, 8, 16, 32}. Optimized uncovered fraction of E_3(H):

| Y/H (bits/H) | H = 40 | H = 60 | H = 80 | gain over random |
|---|---|---|---|---|
| 1 (≈1.0–1.3) | 0.193 | 0.174 | 0.160 | 1.3–1.6 |
| 2 (≈2.5) | 0.147 | 0.138 | 0.131 | 1.5 |
| 4 (≈5.2) | 0.112 | 0.111 | 0.106 | 1.8–2.1 |
| 8 (≈10.8) | 0.083 | 0.085 | 0.086 | 2.2–2.4 |
| 16 (≈22) | 0.051 | 0.061 | — | 3.3–3.7 |
| 32 (≈44) | 0.020 | — | — | 6.7 |

At fixed bit ratio the uncovered fraction is flat in H, and |U|/H grows like H² (e.g. Y = 8H: 20.6, 48.6, 88.2). The adversary's gain grows only with the bit budget: large primes then kill survivors nearly one by one, the trivial-certificate regime. This matches A01's greedy (bits/H ≈ H^{1.55} needed to leave ≤ H uncovered). Under the CRT budget (bits ≤ A·H) nothing approaches the c·H threshold.

## 3. Probabilistic constructions conditioned on primes (FGKMT-type repair)

In the large-gaps method (Ford–Green–Konyagin–Maynard–Tao), primes beyond the sieving range choose their classes so that each one hits many survivors at once, using positive information about primes. Here is the analogue.

F1 (PROVED, with the conditional part labelled).
1. A covering of E_K(H) leaving ≤ cH elements uses ≤ A·H bits.
2. A prime with d_q ≥ 2H covers ≤ H^{K−2}·R_2^{(H)}(q) elements (C2) at cost log_2 q ≥ log_2 H.
3. So all such primes together cover ≤ A·H^{K−1}·max_q R_2^{(H)}(q)/log_2 H.
Consequences (v4; the referee's counterexample q = 44963, H = 22481 shows the S–V range needs its size condition):
- FGKMT repair means a boost B_q := T_q·q/H^K ≫ 1 over natural density. The natural share H^K/q of primes q ∈ (A·H, H²) is part of the sieve, not of the repair. These primes cannot be union-bounded away: by the exchange argument their reciprocal mass in W is O(1/log H), the same order as the survivor density. See SQ(i).
- C4-inc (HYPOTHESIS, the incomplete analogue of C4): R_2^{(H)}(q) ≤ (1+o(1))H²/q + C log q. Under it B_q ≤ 1 + o(1) + C·q log q/H². So there is no boost for q ≤ H^{2−δ}, and primes with q ≥ H² and d_q ≥ 2H cover ≤ C·H^{K−2}·log q each, i.e. O(A·H^{K−1}) in total under the bit budget, a vanishing fraction. F2's data (boost ≤ 7 for q < H²; O(H) counts for q ≥ H³/8) fits C4-inc.
- Unconditional exclusions:
  - q > 2^{H+1}: R_2^{(H)} ≤ 2, because the sums 2^a + 2^b are distinct integers < q.
  - d ≥ 2H with 8(t^{1/3}+1)² ≤ cH, AND q ≥ 4t(t^{1/3}+1) (t = d for even d, 2d for odd d): R_2^{(H)} ≤ R_2 ≤ 8(t^{1/3}+1)² ≤ cH by Shkredov–Vyugin. (v6: d ≤ (cH/8)^{3/2} is not enough at the top of the range; e.g. H = 10⁶ gives 453803 > 450000.) Without the size condition the claim is false: q = 44963, H = 22481, R_2^{(H)} = 11350 > 0.45H. Such small q have natural density ≈ H²/q ≍ H and belong to the sieve.
  - The aggregate conclusion survives by the trivial bound: primes beyond the sieve range number ≤ A·H/log q under the bit budget.
  - Open: d > H^{3/2} with H^{2+δ} ≤ q ≤ 2^{H+1}. This needs C4-inc there.

F2 (CHECKED, exp/r2inc.c, exp/t3boost.c). Exhaustive over all primes q ≤ 1.4·10⁶ with d_q ≥ H, for H = 32, 48, 64:
- Boost T_q·q/H³ ≤ 7 for q < H².
- For q ≥ H³/8 the counts are O(H): at most 90, 234, 330 for H = 32, 48, 64.
- The extremes are primes with sparse multiples: 133121 = 2^17+2^11+1 (6·15 = 90), 1065089 = 2^20+2^14+2^7+1 (330 = 6·55), 523777 = 2^19−2^9+1. Each sparse multiple of q gives a one-parameter family, the integer-lifting picture.
- Random large primes give T_q ≈ 18 (q ≈ 10⁶, H = 60). No two-dimensional concentration was found.

## 4. Cooperation of small primes: the square-root coincidence

K1 (PROVED; Korobov's orbit argument, valid for every modulus).
1. Let gcd(t, m) = 1, T = ord_m 2, and S_h(t) = Σ_{y<T} e(t2^y/m + hy/T).
2. Replacing t by t·2^z permutes the orbit {t·2^z} (size T) and changes only the phase. So T·|S_h(t)|² ≤ Σ_{b mod m} |S_h(b)|² = m·T, giving |S_h| ≤ √m.
3. Completing Σ_{a<N} through the T-periodic expansion gives |Σ_{a<N} e(t2^a/m)| ≤ (⌊N/T⌋ + 1 + log T)·√m.

K2 (PROVED). Let a_1..a_K be iid uniform on [0,H), S = Σ 2^{a_i}, φ(t) = H^{-1} Σ_{a<H} e(t2^a/m).
- P(S ≡ r mod m) = m^{-1} Σ_t φ(t)^K e(−tr/m).
- Parseval gives Σ_t |φ(t)|² = m·#{a,a' < H : 2^a ≡ 2^{a'}}/H² = m/H when T ≥ H.
- So |P(S ≡ r) − m^{-1}Σ_{t ∈ 𝒮} φ^K e(·)| ≤ max_{t∉𝒮} |φ(t)|^{K−2}/H, for any set 𝒮 of "structured" frequencies kept in the main term.
- With K1, max_{t∉𝒮} |φ| ≤ (1 + 2 log m)·√m/H for unstructured denominators (ord ≥ H). So Korobov certifies level ≥ H^{2−2/K−ε}. That is what the method gives; it is not an upper bound on the true level of E_K(H).
- Under square-root cancellation (|φ| ≤ H^{−1/2+ε}, the Parseval-typical size), the error is H^{−K/2+ε}: level H^{K/2−ε}.

SQ (statement and status).
(i) Sieve requirement (standard sharpness of the linear sieve at s = 2, Selberg's example):
- A lower-bound sieve with level D certifies survivors against arbitrary classes at all primes ≤ z only if D ≥ z^{2+η}.
- A CRT covering with W ≤ n^A may contain every prime ≤ A·H·ln2, or a block of primes just above any Y0. Even primes in W above Y0 = 2(A+1)H have total reciprocal mass ≤ A·H/(Y0·log Y0) ≍ 1/log H by the bit budget. That is the same order as the survivor density V(Y0) ≍ 1/log H, so they cannot be union-bounded away and must be sieved too.
- So refuting such coverings by a sieve needs level H^{2+η+o(1)}. (The cutoff c_A·H with c_A = 2(A+1) + A·ln2 is a lower bound on the largest relevant prime, not a canonical constant.)
- Adding the primes in (D^{1/2−η}, D^{1/2}] by a union bound loses F(1)·2η = 4e^γη. That is exactly the gain f(2+4η) = 4e^γη to first order, so there is no slack at the square root.
(ii) Korobov (K1, K2) certifies only level H^{2−2/K−ε} < H² at every budget. The gap is a power H^{η}, not a log, because z^{2+η} is needed.
(iii) HYPOTHESIS → implication (sketch, not a referee-ready proof). Assume GP½: |Σ_{a<H} e(t2^a/m)| ≤ H^{1/2+ε} for squarefree m ≤ H^{3} whose divisors m' | m with t's reduced denominator have ord_{m'} 2 ≥ H.
- Then K-fold sums have level H^{K/2−ε}. For K ≥ 5 that exceeds H^{2+η+o(1)}.
- Non-multiplicative local densities go into the remainders, except for a head of primes of order ≤ T0 and "sparse" primes with d < q^ε:
  - mixed coefficients for pairs of dense primes are small by Bourgain's arbitrary-modulus subgroup bound (the report's two-prime bound);
  - the head is handled exactly in the complete model, where the report's uniform congruence avoidance gives positive density at large budget;
  - sparse primes have total atom mass Σ_d d·d^{−A} (report, eq. 2).
- Conclusion under GP½: no CRT/covering construction blocks some fixed budget K ≤ max(5, K_0). Since NO needs every budget, covering-type NO constructions are impossible.
- At budget 3 even GP½ gives level only H^{3/2}. So no sieve argument can refute budget-3 coverings by primes ≤ A·H; budget 3 needs combinatorial (non-sieve) covering arguments.
(G1's correction, accepted: this level is necessary but not sufficient for YES. Sieve depth never yields a prime in a polylog set; that needs Type II information.)

## 4b. Where exactly the wall sits: pairs of primes of size ≍ H

At budget 3 even pairs of primes q, q' ≍ H are beyond reach. qq' ≍ A²H² exceeds the budget-3 level H^{3/2}, so the joint law of s(A) mod qq' is not determined by Fourier data: Σ_{t,t'}|φ|³ ≤ max|φ|·qq'/H ≈ A²H^{1/2} ≫ 1 even under square-root cancellation. For the NO question budget 3 is irrelevant: a NO construction must block every budget, so refuting coverings at one fixed K suffices. At large K, the only analytic input missing is GP sums of length H modulo m ≤ H^{2+η} built from primes ≤ A·H.

Lemma P (PROVED; partial removal of the wall).
Setup: q ≠ q' odd primes, d = ord_q 2 ≤ H, d' = ord_{q'} 2, g = 2^d mod q', d'' = ord_{q'} g = d'/gcd(d,d'), J = ⌈H/d⌉, q' ∤ t'. Put Σ = Σ_{a<H} e(t2^a/q + t'2^a/q').
(a) |Σ| ≤ d·(J/d'' + 1 + log q')·√q'.
(b) |Σ|² ≤ d·[H + d(J²/d'' + J) + J²(d/d' + 1 + log q')√q'].
Proof.
1. Write a = r + dj with r < d and j < J_r = ⌈(H−r)/d⌉. Then e(t2^a/q) = e(t2^r/q), and Σ = Σ_r e(t2^r/q)·S_r with S_r = Σ_{j<J_r} e(t'2^r g^j/q').
2. (a): apply K1 to S_r (ratio g, order d''). K1's orbit argument works for any generator.
3. (b): Cauchy–Schwarz gives |Σ|² ≤ d·Σ_r|S_r|². Expand and swap: the diagonal contributes Σ_r J_r = H.
4. Off-diagonal pairs (j, j') with g^j = g^{j'}: at most J²/d'' + J of them, each contributing ≤ d.
5. The other off-diagonal pairs give Σ_{r<r_0} e(t'2^r(g^j − g^{j'})/q'). J_r is non-increasing in r, so {r : J_r > max(j,j')} is an initial segment [0, r_0). This is an incomplete GP sum mod q' of length ≤ d, bounded by K1 by (d/d' + 1 + log q')√q'. QED.
Consequence (v4, corrected per referee), for q' ≤ A·H and d' ≥ √q'·H^{2η}:
- (a) gives |Σ| ≤ H^{1−η} when d'' ≥ 2√q'·H^η and d ≤ H^{1/2−2η}/(√A·log H). Since d'' ≥ d'/d, this holds automatically for d ≤ H^η. For H^η < d it needs gcd(d,d') ≤ d'/(2√q'H^η).
- (b) gives |Σ| ≤ H^{1−η} when √(AH)·H^{2η}·log H ≤ d ≤ H^{1−2η} and d'' ≥ H^{2η}. (SOUND)
- Uncovered by Lemma P (v6, complete list):
  - (i) H^η < d ≤ H^{1/2−2η}/(√A·log H) with gcd(d,d') large (d'' < 2√q'H^η);
  - (ii) the √H window H^{1/2−2η}/(√A·log H) < d < √(AH)·H^{2η}·log H, at any gcd, because neither (a) nor (b) applies there;
  - (iii) (b)-range pairs (√(AH)H^{2η}log H ≤ d ≤ H^{1−2η}) with d'' < H^{2η}, i.e. lcm(d,d') = d·d'' < H. These are complete joint periods and are handled by the complete model.
  Q2's formal scope covers (i) and (ii).
- Meaning for Q2: in case (i), lcm(d,d') = d·d'' ≲ √(AH)H^{2η}log H·2√q'H^η ≍ A·H^{1+3η}log H. Pairs with lcm(d,d') ≤ H^{1−ε} are complete joint periods: (2^a mod q, 2^a mod q') is then uniform up to O(lcm/H) on the subgroup <(2,2)>, and the complete model applies exactly. The genuinely open pairs (v6) are:
  - case (i) with lcm(d,d') ∈ [H^{1−ε}, A·H^{1+3η}log H];
  - case (ii), the √H window at any gcd, whenever lcm ≥ H^{1−ε};
  - the generic pairs with both orders ≥ H^{1−2η}.
  Case (iii) is complete-period. G1's split (below) assigns (i) and (ii) to Q2-mixed, given Bourgain's short-orbit theorem, and leaves Q2-core. The irreducible core is:

Q2 (HYPOTHESIS; the minimal open input; v4 excludes complete-period pairs). For primes q, q' ≤ A·H with lcm(d,d') ≥ H^{1−ε}, outside the ranges where Lemma P applies (in particular both orders ≥ H^{1−2η}, or one order in the uncovered range with large gcd), and t, t' nonzero: |Σ_{a<H} e(t2^a/q + t'2^a/q')| ≤ H^{1−η}. The same is needed for moduli m ≤ H^{2+η} with ≥ 3 smaller prime factors.
- Gauss-sum form (when 2 is a primitive root mod q and q'): F̂(h) = χ_h(t)τ(χ̄_h)/(q−1). So Σ = Σ_{h,k} F̂(h)Ĝ(k)·D_H(h/d + k/d') with D_H the Dirichlet kernel. Q2 asks for cancellation in a bilinear sum of Gauss sums mod q and mod q' along the Beatty-type resonance h/d + k/d' ≈ 0 (mod 1/H). Absolute values give exactly Korobov's √(qq').
- CHECKED (exp/q2fft.py, exact 2D FFT over all (t,t') for 400 random pairs, primes in [H/2, 4H)):
  - H = 128: median max|Σ| = 2.95√H, max 4.4√H for generic orders; the outliers 6.9√H and 6.6√H are pairs with orders 7, 21 and 15, 30 (complete-model territory).
  - H = 256: median 3.06√H, max 4.38√H.
  - Referee re-run (independent code): medians 2.91 / 3.06·√H, maxima 4.46 / 5.30·√H. The 5.30 is a pair with lcm(d,d') < H, a complete joint period, which v4's Q2 excludes; it is handled by the complete model.
  - So Q2 holds numerically with square-root cancellation (|Σ| ≈ 3√H, against the √(2 log qq')·√H ≈ 5√H random benchmark).

Split of Q2 (adopted from G1 milestone 6, under referee). With T = ord_q 2 and T' = ord_{q'} 2:
- Q2-complete: lcm(T,T') ≤ H^{1−ε}, handled by the complete model.
- Q2-mixed: T ≤ H^{1−2ε} with T'/gcd(T,T') ≥ H^ε, handled given Bourgain's short-orbit theorem plus BGK. This covers the referee's uncovered range of Lemma P.
- Q2-core (OPEN): both orders > H^{1−2ε} and lcm(T,T') > H^{1−ε}. This needs an arbitrary-modulus (N = qq') short-orbit sum–product estimate at orbit length ≈ N^{1/2}.
For the NO side, Q2-core is the only place a covering construction could live.

Beyond pairs (CHECKED, exp/q3fft.py, exact 3D FFT over all frequencies): for triples of primes with m = q1q2q3 ≈ H^{2.3}–H^{2.5}:
- H = 256 (primes in [64,128), 60 triples): generic triples (lcm of orders ≥ H) have max|Σ| over frequencies with all three components nonzero of median 3.26√H, max 3.64√H.
- H = 1024 (primes in [180,300), 25 triples): median 3.58√H, max 4.16√H.
- Frequencies with only two nonzero components reach 6.7–8.5√H only through sub-pairs with complete joint period (lcm < H).
So square-root cancellation persists for moduli well beyond H². This supports GP(η, θ) for θ > 2, the level needed in SQ.

## 5. What this implies for the YES side (for G1, G2)

1. Local obstructions are the only obstructions on full-rank families (S1). A YES proof can take admissibility from local densities alone: ≥ 0.68 at budget 3 for odd n (A10). No hidden algebraic factorization can kill a positive proportion of shifts.
2. Primes q ≥ H² with d_q ≥ 2H in a certificate are irrelevant: they cover O(A·H^{K−1}) under C4-inc (large primes of small order belong to the head), and FGKMT-style alignment gives no boost (F1, F2). Primes in (A·H, H²) act with their natural density and belong to the sieve. A YES proof needs no prime-by-prime control beyond the moduli ≤ A·log n, plus the small-order head, where the report already has full control in the complete model.
3. The exact analytic input that separates "no covering exists" from current technology: GP sums Σ_{a<H} e(t2^a/m) with m ≈ H^{2+η}, beating Korobov by a power at the square root, on average over moduli m composed of primes ≤ A·H. Any YES proof implies the weaker statement "no covering at budget K", so it implicitly contains at least this sieve depth (or a non-sieve covering argument). Per G1, it also needs Type II input for actual primes.
4. Practical target for G1/G2: prove the covering-free statement at some fixed budget (refute all CRT covers with W ≤ n^A). It is strictly weaker than YES, is the natural intermediate theorem, and is the first place the GP-equidistribution wall appears.

5. Schinzel-type reading for the YES side. S1 says full-rank exponential families have no reducibility obstruction, and the report's uniform congruence avoidance A(K) says local obstructions vanish at budget K. So the exact analogue of Schinzel's Hypothesis H applies: an "exponential Bateman–Horn principle at polylog scale" (every locally admissible full-rank family of n − Σ_{i≤K} 2^{a_i}, a ∈ [0,H)^K, contains a prime) is equivalent to YES at budget K. Every conceivable obstruction has been classified as local or as thin lower-rank. What is left is pure prime detection in sets of size (log n)^K, with no hidden structure to exploit or to fear.

## 6. Dead ends (precise)

- Algebraic NO mechanisms on full-rank families: impossible (S1).
- FGKMT repair: impossible under C4; unconditional except d > H^{3/2}, H^{2+δ} ≤ q ≤ 2^{H+1} (F1).
- The Erdős–Ruzsa missing-prime estimate (itsdavis): needs missing primes below √N. A CRT cover can include all primes ≤ A·H, so M = 0 in its bound (1) and it gives nothing here. It would help only against covers with a positive log-mass of missing primes in [H^{1−η}, A·H].
- Erdős 467 two-colour covers: interval-specific (level N for intervals). For E_K(H) we can only certify level H^{2−2/K−ε} unconditionally (K2), so the interval technology does not transfer.
- Average-over-moduli (Bombieri–Vinogradov) for GP sums: the moment identity Σ_{m≤D} m^{-1}Σ_t |φ_m|^{2j} = E[τ_D(V)], with V a signed 2j-fold power sum, is exact and circular. Evaluating E[τ_D(V)] needs the same equidistribution. The divisor-counting bound overshoots by a factor H (max ω_M(V) ≤ H/log M).

- Erdős–Rankin smoothness: in the large-gaps method the gain over random comes from the shifts h ≤ x being smooth, with Dickman-density savings. Here the odd parts 1 + 2^u + 2^v of the shifts have size up to n. Putting n ≡ 0 mod every q ≤ y leaves exactly the A whose odd part is y-rough, density ≍ 1/log y. Smoothness saves only on the O(H·log²H) shifts with gaps ≤ C·log H, a vanishing fraction.
- Moment method for Q2 on average over pairs: Σ_{q,q'~Q} Σ_{t,t'} |Σ|^{2j} = Σ qq'·N_j(qq'), and the nontrivial part is bounded by E[ω_{~Q}(V)²]·H^{2j}. With only single-prime input, E[ω²] ≤ max ω·E[ω] loses exactly the factor H/log H (the number of prime factors ≍ H an integer of size 2^H can have). The bad-pair count then exceeds the number of pairs. Pair-correlation of divisibility of sparse V is the same problem as Q2.
- Non-multiplicativity of local densities (G1's bottleneck), made precise:
  - Every frequency t with T_{m_t} > H^{1−ε} has |φ|, |μ̂^{cm}| ≤ H^{ε−η/2} by K1, for m ≤ H^{2−η}.
  - Every t with T_{m_t} ≤ H^{1−ε} has |φ − μ̂^{cm}| ≤ 2H^{−ε}.
  - The additive comparison fails only because structured frequencies must be compared multiplicatively, through the marginal on a modulus m_s of small order, and structured denominators are not closed under lcm.
  - A sieve for dependent (complete-model) local densities with level H^{2−η} would give unconditionally: fixed budget K, n − s free of all primes ≤ (log n)^{1−ε}. That would improve the report's (log log n)^B by a power of log. Inputs: K1, Bourgain's two-prime bound for dense pairs, and the report's complete-model avoidance for the head. Gap: the aggregation step. Not done.

## 7. Verdict (red team)

- NO through coverings of any kind (congruences with fixed or growing moduli, cyclotomic/Aurifeuillian, partial algebraic factorizations, FGKMT-style repair) is refuted conditionally on Q2-type equidistribution of short geometric progressions modulo few-prime moduli ≤ (log n)^{2+η}, together with the aggregation step above. Q2 holds numerically with square-root cancellation.
- Unconditionally refuted:
  - algebraic identities on full-rank families (S1);
  - any single prime, or any bit-budget-limited family of primes with q > 2^{H+1}, has a negligible effect (C2, F1); large-order primes are individually weak (F3 Theorem B). Their joint effect against survivors needs the sieve;
  - any fixed-modulus covering (report, A10 N1).
- A NO answer would therefore need either:
  - (a) gross failure of short-GP equidistribution mod q·q' for many prime pairs ≈ log n, contradicting all data (|Σ| ≈ 3√H); or
  - (b) a non-local "prime conspiracy" in polylog-size sets. This is consistent with every density theorem (A10 Y1, N7), but no mechanism produces it.
- The heuristic count (A10, A12) predicts finitely many odd 3-bad n. The truth is almost certainly YES with eventual budget 4.

## Files

exp/cap3.c, exp/cap2.c (complete-subgroup M_3, R_2; 256-bit), exp/inc_cap.c, exp/r2inc.c, exp/t3boost.c (incomplete GP capacities),
exp/complete.out, exp/r2.out (raw data), exp/jobs_complete.txt, exp/jobs2.txt (prime lists from A01 phi_factors_400.json).
Compile: `python3 -m ziglang cc -O3 -o cap3 cap3.c`; run: `./cap3 <q> <E>` prints q, E, max ordered count, distinct residues, Σ count².

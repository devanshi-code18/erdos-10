# G1 phase 5, milestone 1: the Bourgain 2005 statement, and what it does to class B

## 1. Bourgain, J. Anal. Math. 97 (2005): exact statement found (open access)
Source: J. Bourgain, "Sum–product theorems and exponential sum bounds in residue classes for general modulus", C. R. Acad. Sci. Paris Ser. I 344 (2007) 349–352, doi:10.1016/j.crma.2007.01.019. Open access at http://archive.numdam.org/item/10.1016/j.crma.2007.01.019.pdf (fetched and read). Remark (2) there:
"The result from [2] (= J. Anal. Math. 97 (2005)) states that if H < Z_q^* (q arbitrary) is any subgroup such that |H| > q^ε, then max_{ξ ∈ Z_q^*} |Σ_{x∈H} e_q(ξx)| < q^{-δ}|H|, where δ = δ(ε) > 0."
For subgroups there is NO projection or non-concentration hypothesis and NO bound on the number of prime factors. The same note gives Theorem 2 (multilinear sums, arbitrary q, non-concentration on divisors q1 > q^ε) and shows such hypotheses are necessary for non-subgroups (q = p^2, H = {1 + pt : t < sqrt p}).
=> The phase-4 "many prime factors" HYPOTHESIS is now RESOLVED (cited theorem; statement read from Bourgain's own restatement, not from the 2005 paper itself).

## 2. Consequence: correlations of UNBOUNDED order are controlled for spread configurations (PROVED, given Bourgain 2005)
Tail model as in milestones 5–9: m = n - Σ_{i<=R} c_i g^{j_i}, with g = 2^{M*} and j_i uniform; for a set S of tail primes, G_S = <g> mod ΠS has size lcm(t_p : p ∈ S).
Def. S is ε-spread if lcm(t_{S'}) >= (ΠS')^ε for every nonempty S' ⊂ S.
Lemma B05. Fix ε > 0, let δ = δ(ε) be Bourgain's, and take R >= 3/δ. For every ε-spread S (ANY size), every n and all cosets c_i:
  |Pr(ΠS | m) - 1/ΠS| <= (1/ΠS)·(Π_{p∈S}(1 + p^{-2}) - 1).
Proof. Fourier on Z/f, f = ΠS. A frequency with support f' | f is a unit mod f'. Bourgain 2005 on G mod f' (size >= f'^ε by spreadness) bounds each coefficient by f'^{-δ}. Hölder over the R draws gives |Pr - 1/f| <= f^{-1} Σ_{1<f'|f} φ(f') f'^{-δR}. ∎
- This bypasses barrier B1' (phase 4) for spread configurations: B1' only constrains arguments that use bounded-order information.
- Two easy facts. Pairwise-coprime t's form a spread set. If every t_p >= p^θ, every set of size < θ/ε is spread (lcm >= p_max^θ >= (ΠS)^{θ/|S|}).

## 3. Repaired cluster-lemma structure (replaces the class A/B split)
Split the tail primes p in (Y, z] by t_p:
- (T) t_p >= p^θ (θ = 1/4): sieved by Brun with Lemma B05 for spread divisors.
- (M) p^ε <= t_p < p^θ: BGK singletons; included in (T)'s sieve with the spread definition (they only weaken spreadness).
- (R1') t_p < p^ε: union bound.
(a) Spread divisors (PROVED-sketch). Brun error Σ_d g(d)·Σ_{1<f'|d} f'^{-2} << (log z/log Y)·Y^{-1} = o(V) after taking δR >= 4 (then the bound is Y^{-2}). Completeness: lcm(t_S) <= ΠS <= D <= J^{1/3}, so short j costs O(D^2/J).
(b) R1' (PROVED-sketch; one input conditional). Primes with t_p < p^ε and t_p > 1 satisfy p > Y^{1/ε} (t_p's prime factors exceed Y). Either the M-part of p - 1 is > p^{1/3}, which has reciprocal mass <~ ρ(1/(3ε)) (friable-part distribution of shifted primes), or ord_p(2) < p^{1/3+ε}, whose count up to x is <= x^{2/3+2ε} (the primes divide Π_{d<=x^{1/3+ε}}(2^d - 1)), mass <= Y^{-1/4}. The remaining large-index range (ord_p(2) in [p^{1/2-η}, p^{1-ε}) with small M-part) needs index-distribution input: GRH (reported to me as proved, Alpöge 2026; I have not verified it) gives tiny mass; unconditionally I have only density zero (Erdős–Murty). Under the head's distorted law ν, Pr_ν(p | m) <= (2/ρ_Q)·p^{o(1)}·Pr_unif(p | m) <= p^{-1+o(1)} (the density bound uses only β-coordinates; j stays uniform; BGK on the full order d_p >= p^{1/3}). So Σ_{R1'} Pr_ν(p | m) <= (2/ρ_Q)·c(ε), with c(ε) -> 0. Choose ε small enough that this is < 1/4.
(c) Non-spread configurations (R2): weight PROVED tiny, upper bound OPEN. Minimal non-spread sets have size s >= θ/ε. Rankin with 1[non-spread] <= ((ΠS)^ε/lcm)^λ and lcm(t_S) >= Π t_p/Π_{p<q} gcd(t_p, t_q) give weight <= (C Y^{-κ})^s/s!·exp(O(s^2 Y^{-1/2+o(1)})), κ = (θ - ε)λ, even with the extra factor p_min (needed for the bound Pr(d0|m) <= 2 p_min/d0, from minimality plus B05). So minimal non-spread divisors are harmless. What remains: Brun also needs non-minimal non-spread d (a minimal one times an arbitrary rest). The available bound Pr(d|m) <= 2/(largest spread divisor of d) loses the removed primes, and controlling that loss when several minimal non-spread subsets overlap is not done. This is a combinatorial statement about overlapping lcm-deficient families with Rankin weights; no analytic input is missing.
Assembly. Pr(roughness z) >= E_ν[1_head·1_{no R1'}·Pr(tail sieve | β)] >= (1/4)·V_tail·(1 - o(1)), since the tail sieve is uniform in β (Fourier bounds are uniform over cosets). This gives roughness z = E^c = (log n)^c with a FIXED budget (K head + R tail draws, R = R(ε)), conditional on (c) for non-minimal non-spread divisors and on the index input in (b).

## 4. Literature search (2023–2026), other leads
- LLL/lopsided LLL/Shearer: in the complete model (j uniform mod lcm of all t_p) the events form a genuine variable-LLL instance (variables = CRT components of j, dependency = shared ℓ | t_p), and the asymmetric LLL criterion holds with x_p = 2/p (neighbour mass Σ_{ℓ|t_p}(log log z)/ℓ << ω(t_p)/Y). The obstruction is again completeness: lcm of all t_p >> J, and no LLL is known for distributions that are only k-wise independent (B1' shows none can exist in general). Bourgain 2005 makes the LLL unnecessary for spread configurations.
- Smooth-order primes / sparse sums Σ 2^{a_i}: found nothing beyond the classical Erdős–Murty (ord_p(2) > p^{1/2+ε(p)} for almost all p) and the trivial product bound. No AI-assisted result in this area found.
Labels: §1 cited (statement read from Bourgain's restatement); §2 PROVED given §1; §3(a),(b) PROVED-sketch ((b)'s index range conditional on GRH); §3(c) OPEN (combinatorial).
# G1 phase 5, milestone 2: R2 (non-spread configurations), exact missing statement

Setting as in phase-5 m1: tail primes p in (Y, z] with t_p >= p^ε; P(m) = {tail primes dividing m}; S is ε-spread if lcm(t_{S'}) >= (ΠS')^ε for all S' ⊂ S; s0 := θ/ε is the minimal size of a non-spread set (when all t_p >= p^θ); B := {P(m) contains a non-spread set} = {P(m) contains a minimal non-spread set}.

## Proved pieces (PROVED-sketch)
- (P1) Pr(B) <= Σ_{S0 minimal non-spread} 2 p_min(S0)/ΠS0 <= (C Y^{-κ})^{s0}, κ = (θ - ε)/2 (Rankin with λ = 1/2; m1 §3(c)).
- (P2) Sieve identity avoiding non-spread divisors. For odd T, on the complement of B every subset of P(m) is spread, and 1_{P(m)=∅} >= 1_{B^c}·Σ_{S⊂P(m),|S|<=T}(-1)^{|S|} (Bonferroni on B^c; on B both sides are <= 0). Taking expectations:
  Pr(P(m) = ∅) >= Σ_{S spread, |S|<=T} (-1)^{|S|} Pr(S ⊂ P(m)) - E[1_B·N_T(m)],  N_T(m) = #{S ⊂ P(m) : |S| <= T}.
  The first sum is the Brun main term plus Lemma-B05 errors (o(V)), so Brun never touches a non-spread divisor.
- (P3) General upper bound: Pr(ΠS | m) <= 1/lcm(t_S) for every S. Proof: condition on all draws but one; the last is uniform on a coset of G_S, and at most one element hits. This is sharp in the worst case: for s > θR primes with a common t, Pr(ΠS | m) ∈ {0} ∪ [t^{-R}, 1] while Π 1/p ≈ t^{-s/θ}, so no bound C^{|S|}·g(S) holds for non-spread S.

## The exact missing statement
(R2*) Uniformly in n and in the head residues: E_j[1_B·2^{|P(m)|}] = o(V), with V ≍ log Y/log z.
(N_T <= 2^{|P(m)|}, so (R2*) plus (P2) closes the cluster lemma; combined with m1 §3(a),(b) this would give pointwise roughness (log n)^c with a fixed budget, the R1' index range conditional on GRH.)
Heuristic: |P(m)| behaves like Poisson(λ), λ = Σ_tail 1/p ≈ log log E, so E[2^{|P|}] ≈ e^λ ≈ log E; with (P1), E[1_B 2^{|P|}] ≈ (log E)^{O(1)}·Y^{-κ s0} = (log E)^{O(1) - κθ/ε}, which is o(V) once ε is small. So (R2*) is very likely true, with a large margin.
Why I cannot prove it: every route needs Pr(U ⊂ P(m)) for unions U = S0 ∪ S of a minimal non-spread set and an arbitrary set, i.e. the same non-spread configurations. Cauchy–Schwarz moves the problem to E[4^{|P(m)|}] (circular). The deterministic bound |P(m)| <= L/log Y costs 2^{L/log Y}. Divisor-moment truncations (Landreau-type τ(m) <= Σ_{d|m, d<=m^{1/k}} τ(d)^k) need d up to m^{1/k} >> J, beyond completeness. Equivalent form: a uniform bound E_j[2^{ω_tail(m)}] <= (log E)^C for m = n - Σ_i c_i g^{j_i} (or just its restriction to the event B). This is an UPPER-bound divisor-moment statement for the sparse random set, not an asymptotic one, but it must hold for every n.
Closest known results: Bourgain 2005 (all spread configurations); the trivial bound (P3); B1' (phase 4) shows no argument using only bounded-order correlations can give it. Literature search (2023–2026) found no divisor-moment bound for sums of a fixed number of powers of 2 (or of elements of a small multiplicative subgroup) modulo smooth-order primes.

## Status of the cluster lemma after phase 5
- Spread configurations, any order: PROVED (Bourgain 2005, statement read in CRAS 344 (2007) Remark 2).
- R1' (t_p < p^ε): union bound, PROVED-sketch; the large-index range needs GRH.
- Non-spread: minimal ones PROVED tiny (P1); the full sieve reduces EXACTLY to (R2*) via (P2); (R2*) is OPEN (heuristically true with margin).
- Erdős #10: untouched (this line gives roughness, not primes).
# G1 phase 5, milestone 3: R2 closed by a decreasing-prime tree with stops; R1' unconditional; the last residual is tiny-order primes

## A. R2 (non-spread divisors): CLOSED, PROVED-sketch. Technique: Buchstab tree with stops, as in the OpenAI Jacobsthal preprint §3 and §10
Setting: phase-5 m1/m2. P = tail primes in (Y, z] with t_p >= p^ε; g(d) = 1/d; V = Π_P(1 - 1/p); B05 gives |Pr(d|m) - 1/d| <= (1/d)(Π_{p|d}(1+p^{-2}) - 1) for every ε-spread d <= D (D <= J^{1/3}: complete moduli).
Construction. Run the beta-sieve's Buchstab expansion in decreasing prime order: S(A_d, w) = |A_d| - Σ_{p<w, p∈P} S(A_{dp}, p), d = p_1 > p_2 > ... . Add one stopping rule: stop at the first node d = d'·p_r (p_r = smallest prime) that is NOT ε-spread. There, use S(A_d, w) <= |A_d| if ω(d) is odd and S(A_d, w) >= 0 if it is even. This is a pointwise inequality for every m:
  1_{(m, P(z)) = 1} >= Σ_{d ∈ supp, d spread} λ_d 1_{d|m} - Σ_{d stopped, ω(d) odd} 1_{d|m}.
1. Stopped nodes cost little. d' is spread (otherwise we would have stopped earlier), so Pr(d|m) <= Pr(d'|m) <= 2/d' = 2p_r/d. Every non-spread subset of d contains p_r (d' is spread), so d ⊃ S0 with S0 minimal non-spread and p_r = p_min(S0). Fix a choice S0(d); the map d ↦ (S0, d \ S0) is injective. Hence
  Σ_stopped Pr(d|m) <= 2·Σ_{S0} (p_min(S0)/ΠS0)·Π_P(1 + 1/p) <= 2 (C Y^{-κ})^{s0}·(log z/log Y)  [by (P1)],
  which is o(V), V ≍ log Y/log z, once κ s0 = (θ-ε)θ/(2ε) is large (choose ε small).
2. Main term. Under the independent model the full beta-sieve sum is V(1 + O(e^{-s})). Removing the subtrees below stopped nodes changes it by at most Σ_stopped g(d)·O(Π(1+1/p)), the same bound.
3. Spread remainders. Σ_{spread d in supp} |r_d| <= Σ_d g(d) Σ_{1<f|d} f^{-2} << (log z/log Y)·Y^{-1}, plus O(D^2/J) for short j. This is o(V) after strengthening B05 to δR >= 5 (the bound becomes Y^{-3}).
So the tail sieve over P gives Pr((m, P) = 1 | β) >= V(1 - o(1)) uniformly in β and n. This replaces the open statement (R2*) of milestone 2; no divisor-moment bound is needed.

## B. R1' (t_p < p^ε) is unconditional, no GRH. Correction to m1 §3(b)
Let F(p) be the M-part of p - 1 (its largest divisor dividing M). gcd(d_p, M) | F(p), so d_p <= F(p)·t_p.
- If F(p) > p^{1/3}: Brun–Titchmarsh plus Rankin with λ = c/log Y gives Pr(F > Y^v) <= C e^{-cv}, uniformly. Since t_p > 1 forces p > Y^{1/ε}, the mass is <= C' e^{-c/(3ε)}. The Poisson–Dirichlet law (OpenAI 011) is not needed: only upper bounds are used.
- If F(p) <= p^{1/3}: d_p < p^{1/3+ε}. Count <= x^{2/3+2ε} (product bound), mass <= Y^{-1/4}.
Correction: m1 used "Pr_ν(p|m) <= p^{-1+o(1)}" for all of R1'. That needs BGK on the full order, i.e. d_p >= p^{ε'}. It holds for R1' primes with d_p >= p^{ε'} (union bound OK, total < 1/4 for ε small). It FAILS for primes with d_p < p^{ε'}: these are the residual below (they were the "T2 primes" of milestone 5).

## C. The last residual: tiny-order tail primes R1'' = {p in (Y, z] : Y < d_p < p^{ε'}, d_p ∤ M}
They need Σ_{p∈R1''} max_n Pr_unif(p|m) <= 1/8 (the head's density factor is p^{o(1)}). Pr_unif(p|m) = r_{R'}(n)/d^{R'}, where r_{R'} counts representations by R' = K + R elements of H = <2> mod p, |H| = d.
- d < log2 p - log2 R': binary uniqueness gives r <= C_{R'}, so Pr <= C d^{-R'}. Summable.
- log2 p <= d < p^{ε'}: the best known energy bounds (Heath-Brown–Konyagin E(H) << d^{5/2}; Shkredov-type T_k(H) << d^{2k-2+2^{1-k}}) give Pr <= d^{-2+2^{1-k}}. With the trivial count #{p : d_p = d} <= d/log2 Y, the sum behaves like Σ_{d<=z^{ε'}} d^{-1+2^{1-k}}, about E^{cε' 2^{1-k}}: divergent, but only by an arbitrarily small power.
Exact missing statement (either suffices):
- (E*) max_n r_{R'}(n) <= C d^{R'-2-η} for H = <2> mod p with log2 p <= d <= p^{ε'} (an energy bound T_k(H) <= d^{2k-2-η}, just beyond the known 2k-2+2^{1-k}); or
- (N*) #{p : ord_p(2) <= X, p > X^{1/ε'}} << X^{2-γ} (beating the trivial X^2 count of primes of small order).
Heuristically both hold with room (the expected number of prime factors of Φ_d(2) in (Y, z] is about log log z).

## D. Cost estimate and split (new rule)
- Piece 1: referee-ready write-up of A (stopping tree + B05 + Rankin (P1)) and B. About 3–4 h. STARTED: A above is the proof skeleton; next is to write (P1)'s Rankin estimate in full (overlap factor Π gcd^λ, s up to Y^{1/2}) and the main-term subtree bound.
- Piece 2: (E*) in the range d ∈ [log2 p, (log p)^{A}] via an integer-lift argument (p | Σ±2^{a_i} with |Σ| < R' 2^d; count signed binary representations). Estimated 1 day; feasible for d <= (1 + o(1)) log2 p, unclear beyond.
- Piece 3: (E*) or (N*) for d ∈ [(log p)^A, p^{ε'}]. Research-level (energy of small multiplicative subgroups beyond Shkredov; or average counts of small-order primes). Open-ended; needs a dedicated agent.
- Piece 4: assembly into "pointwise roughness (log n)^c with a fixed budget". About 2 h after pieces 1–3.
Status: the cluster lemma is reduced to (E*) or (N*) for tiny-order primes. Everything else is PROVED-sketch, unconditional, using Bourgain 2005 (CRAS 344 restatement).
# G1 phase 5, milestone 4: fixes for referee phase5-G1-m1 (3b), (3c)

## Citation (1), B05 scope (2): accepted
Bourgain 2005 is cited as RESTATED in CRAS 344 (2007), Remark (2), not proved there. B05 holds in the complete model; for the actual j-law it requires lcm(t_S) <= J^{1-ε}. All uses below have ΠS <= D <= J^{1/3}, and lcm(t_S) <= ΠS.

## (3b) R1' fixed (unconditional)
- Small-prime-power excess (t_p contains ℓ^k with ℓ <= Y): mass << log log z/(sqrt(Y) log Y) (referee's bound). Union bound, with Pr_ν(p|m) <= p^{-1+o(1)} from BGK on the full order d_p when d_p >= p^{ε'}.
- Case F(p) > p^{1/3} (F = M-part of p - 1). Brun–Titchmarsh gives #{p <= x : s | p - 1} <= 2x/(φ(s) log(x/s)) for s <= x^{1/2}. Rankin with λ = c/log Y gives E[F^λ] <= exp(Σ_{ℓ<=Y}(ℓ^λ - 1)/(ℓ - 1)·2) <= e^{O(c e^c)}, hence #{p in (x, 2x] : F(p) > x^{1/3}} << (x/log x)·exp(-c log x/(3 log Y) + O(ce^c)). Reciprocal mass over p > Y^A is <= C e^{-cA/3}; over p <= Y^A, t_p > 1 already forces t_p >= Y >= p^{1/A}.
- Case F(p) <= p^{1/3}: d_p <= F t_p < p^{1/3+ε1}; count <= x^{2/3+2ε1}, mass <= Y^{-1/4}.
No GRH anywhere (the dichotomy is exhaustive).

## (3c) Non-spread configurations: re-parameterised, then closed by a stopping tree (PROVED-sketch)
Decouple the thresholds. P := tail primes with t_p >= p^{ε1} and ω(t_p) <= W := Y^{1/2}/(log log E)^2. Bourgain's ε := ε1^2/8 (R = R(ε) fixed). Everything else goes to the union bound UB (mass c(ε1) + o(1), small for small ε1, except the tiny orders, §R1'').
- The (M)-prime pairs disappear. Any S ⊂ P with |S| < s0 := ε1/ε = 8/ε1 is spread, because lcm(t_S) >= max t_p >= p_max^{ε1} >= (ΠS)^{ε1/|S|}. In particular pairs and triples are spread.
- Tree. Decreasing-prime Buchstab expansion with three stop rules: (i) beta-sieve size rules; (ii) the first non-spread node; (iii) ω(d) = s_max := e^2·log log E. Stop (iii) costs Σ_{ω(d)=s_max, d spread} 2g(d) <= 2(Σ_P 1/p)^{s_max}/s_max! <= (log E)^{-e^2} = o(V). So every node has ω <= s_max.
- Stop (ii) at d = d'p_r: d' is spread, so Pr(d|m) <= 2/d'. d contains a minimal non-spread S0 ∋ p_r = p_min(S0) with s0 <= |S0| <= s_max. The map d ↦ (S0, d \ S0) is injective, so the cost is <= 2 Σ_{S0} p_min(S0)/ΠS0 · Π_P(1 + 1/p).
- (P1') Sequential Rankin (replaces the pair expansion). Order S0 decreasingly; then lcm(t_S) = Π_i t_{p_i}/gcd(t_{p_i}, L_{i-1}). With λ = 1/2, 1[non-spread] <= ((ΠS)^ε/lcm)^λ and p_min <= (ΠS)^{1/s}. The i-th step costs
  Σ_p p^{-1-κ+1/s} gcd(t_p, L)^{1/2} <= C log log z·Y^{-κ+1/s}·Σ_{g|L} g^{1/2}/φ(g) <= C' log log z·Y^{-κ+1/s}·exp(3ω(L)Y^{-1/2}),
  with κ = (ε1 - ε)/2. Since ω(L) <= s_max·W <= Y^{1/2}, the exp factor is <= e^3. Because 1/s <= 1/s0 = ε1/8 < κ/2, each step is <= (log E)^{-κ/3}. Hence Σ_{S0} p_min/ΠS0 <= Σ_{s>=s0}(log E)^{-κ s/3} << (log E)^{-κ s0/3}, while Π_P(1+1/p)/V << (log E/log log E)^2. Constants: we need κ s0/3 > 2. With Bourgain's ε := ε1^2/40 we get s0 = ε1/ε = 40/ε1 and κ ≈ ε1/2, so κ s0/3 ≈ 20/3 > 2, and 1/s0 = ε1/40 < κ/2 holds. So the stop-(ii) cost is o(V). (The ε = ε1^2/8 above is replaced by ε1^2/40 throughout.)
- Primes with ω(t_p) > W: mass <= (log log z)·(log log E)^W/W!, negligible; union bound.
- UB interaction. To subtract UB primes we need Pr(p | m, (m, P) = 1) << p^{-1+o(1)}·V. This comes from an upper-bound sieve on A_p over P' = {q ∈ P : gcd(t_q, t_p) = 1}: complete-model independence by CRT, and Π_{P \ P'}(1 - 1/q)^{-1} = 1 + o(1). Total UB loss <= c(ε1)·V·(1 + o(1)) < V/4.
Result (PROVED-sketch): the cluster lemma holds for all tail primes EXCEPT the tiny-order class R1''.

## R1'' (tiny orders, Y < d_p < p^{ε'}): the one remaining input
Needed: Σ_{p∈R1''} max_n Pr_unif(p | m) << c·V-relative, i.e. a per-prime bound Pr_unif(p|m) <= C/p + C d_p^{-2-η} (then Σ_d N(d) d^{-2-η} with N(d) <= d/log2 Y converges, to Y^{-η}).
CHECKED (exact convolutions, R' = number of draws): for H = <2> mod p with (d, p) = (26, 2731), (29, 1103), (34, 43691), (38, 174763):
- max_n r_4(n) ≈ d^{2.0–2.37}, too big at R' = 4 (≈ d^{R'/2+0.3}; n ≡ 0 gets the ± pairs when -1 ∈ H);
- max_n r_6(n) ≈ d^{3.86–3.96}, which equals d^6/p within a factor 1.x (the equidistributed regime), so Pr ≈ C/p.
Only 3–4 small primes; weak evidence, but consistent with (E*) at R' >= 6.
Open statement: (E*) for d ∈ [log2 p, p^{ε'}] and some fixed R'. Binary uniqueness covers d < log2 p - log2 R'.

## Cost and split
- Piece 1 (started; skeleton above): referee-ready write-up of the tree with three stop rules plus (P1'). About 4 h.
- Piece 2: (E*) for log2 p <= d <= C log2 p by integer lifting. p divides a signed sum of R' powers 2^{a_i} with |sum| < R'2^d <= p^{C+o(1)}; count signed binary representations with R' terms. About 1 day.
- Piece 3: (E*) for C log2 p < d < p^{ε'}. Research-level (energy of small multiplicative subgroups beyond Heath-Brown–Konyagin and Shkredov, or an average count of small-order primes). Needs a dedicated agent and an extensive numerical survey first (cheap: exact convolutions for all p < 10^7 with d <= 60).
- Piece 4: assembly. About 2 h.

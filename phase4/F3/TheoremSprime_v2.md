# Theorem S′: no covering with a small-order head and a large-order tail blocks a fixed budget

F3, Erdős #10 phase 4. Private. Version 2: built-in fix from referee note phase4-F3-TheoremSprime-tq (transfer accounting; c′ < 1/3).

Source labels:
- [R] refereed SOUND in this project;
- [E] paper proof in the earlier private report (report.md), listed as established in the phase-3 brief, not re-refereed in phase 3;
- [C] cited literature;
- [P] proved here.

## 0. Notation
- n ∈ [2^{H−1}, 2^H).
- E := H − 3 − ⌈log₂K⌉.
- t = (a_1,…,a_K) uniform on [0,E)^K (the "box law"); s(t) = Σ_i 2^{a_i}.
- d_q := ord_q 2.
- For a set P of odd primes and residues (r_q)_{q∈P}: A_q := {s(t) ≡ r_q (mod q)}, A_T := ∩_{q∈T} A_q, N_T := Π_{q∈T} q.
- M_K(q) := max_r #{c ∈ (ℤ/d_q)^K : Σ 2^{c_i} ≡ r (mod q)} / d_q^K.

## 1. Statement
**Theorem S′.** For every A ≥ 1 and η ∈ (0,1) there are an even K = K(η) and c′ = c′(η) > 0, and for every such c′ an H_0(A, η, c′), with the following property. Let H ≥ H_0 and Z_1 := exp((log H)^{c′}). Let P be a set of odd primes with Π_{q∈P} q ≤ 2^{AH} such that every q ∈ P satisfies

  d_q ≤ Z_1  (head)  or  d_q ≥ H^η  (tail).

Then for every choice of residues r_q,

  #{t ∈ [0,E)^K : t ∉ A_q for all q ∈ P} ≥ (η/2)·δ_0·E^K,  where δ_0 := (log 3Z_1)^{−C_0}

and C_0 = C_0(K) is the constant of bound (5) [E].

**Corollary.** Take r_q = n mod q. At least (η/3)·δ_0·E^K/K! distinct integers n − s(t) ∈ [n/2, n] are coprime to every q ∈ P. Hence no CRT covering with such a prime set and W = ΠP ≤ n^A makes every n − (sum of at most K powers of 2) composite.

Proof of the corollary from the theorem:
- s(t) ≤ K·2^{E−1} < n/2.
- Tuples with a repeated exponent number ≤ K²E^{K−1} = o(δ_0 η E^K).
- For distinct exponents, s determines the exponent set, so at most K! tuples give each value.
- A value coprime to W is not divisible by any q ∈ P, so in particular it is not equal to any q ∈ P.

**Parameters (explicit dependence).**
- r = r(η): the least odd integer with (log(1/η)+1)^{r+1}/(r+1)! ≤ η/8.
- ε_BC := ε(η/(2r), r+1) and ε_1 := ε(η/6, 2), from Bourgain–Chang Cor 4.5.
- K(η): the least even integer ≥ max( K_univ, K_atom(3/η), 2(r+2)/ε_BC, 3/ε_1 ). Here K_univ is the budget of uniform congruence avoidance and of (5) [E]; K_atom(A*) is the budget of the subgroup atom lemma with exponent A* [R]. K does not depend on A; only H_0 does.
- **c′(η): any number in (0, min(1/3, 1/C_0(K))).**
  - c′ < 1/3 is needed for the box transfer and for t_q ≥ H^{η−o(1)} (§3).
  - c′ < 1/C_0 is needed to beat the losses of order 1/log H (§5).
- Fixed auxiliary constants: A′ = 2, L = 3.
- K is ineffective: ε_BC, ε_1, K_univ and K_atom come from sum-product theorems with unspecified constants.

## 2. Inputs
1. **(5) [E]** (report, "Probability of survival in the complete residue model"). Let 𝒫 be any set of odd primes with d_p ≤ Z, with arbitrary forbidden residues, and let U be the independent uniform law on the prime-power coordinates of the K exponent residues (the complete model), K ≥ K_univ even. Then U(avoid all) ≥ (log 3Z)^{−C_0}.
2. **Coding and box transfer [E]** (report, "Encoding the congruences by Boolean formulas" and "Transferring survival to short exponents"; the transfer condition there is log E ≥ C_1(log 3Z)³).
3. **Sandwiching polynomials [C] via [E].**
   - Bazzi–Razborov (L. Bazzi, SIAM J. Comput. 38 (2009); A. Razborov, Inform. Process. Lett. 109 (2009)): k-wise independent fair bits fool CNFs of size S to error ε when k ≥ C·log²(S/ε).
   - Finite LP duality, exactly as in the report for the lower side, gives both sandwiching polynomials (§3).
   - An explicit alternative is Razborov's J with P_− = 1 − (2J − J² + (1−J)²ΣA_i) and P_+ = (1−J)². The referee checked this sandwich.
4. **Subgroup atom lemma [R]:** for even K ≥ K_atom(A*), M_K(q) ≤ 1/q + C_{A*}·d_q^{−A*}.
5. **Bourgain–Chang [C]** (GAFA 16 (2006), Cor. 4.5; CRAS 339 (2004), Thm 2.5). Let N have few prime factors (Σν_α < C_0), θ ∈ ℤ_N^* with ord_p θ > N^δ for every p | N, and t > N^δ. Then max_{ξ ∈ ℤ_N^*} |Σ_{s=1}^{t} e_N(ξθ^s)| < t^{1−ε(δ, C_0)}. The use matches the Q2 verdict (phase3-G1-m7-Q2.md).
6. Mertens' theorem, and the Bonferroni inequalities.

Not used: Bourgain's arbitrary-modulus [B3], lemma PS, Korobov.

## 3. Step 1: the head, a two-sided polynomial sandwich
Let P_h := {q ∈ P : d_q ≤ Z_1}; |P_h| ≤ Σ_{d≤Z_1} d ≤ Z_1². Let G be the event that t avoids A_q for every q ∈ P_h; ρ := Pr_box(G).

**Coding [E].**
- For each order prime ℓ dividing a head order and each exponent i there is one coordinate a_i mod D, D = ℓ^{v_ℓ} ≤ Z_1. There are m_c ≤ K·Z_1 coordinates.
- Each coordinate is read from b = ⌈log₂(8 m_c D)⌉ fair bits as ⌊Du/2^b⌋, which stores the reversed ℓ-adic digits. So "coordinate ≡ x (mod ℓ^j)" is a union of ≤ 2b+1 dyadic prefix conditions.
- There are N = O_K(Z_1 log 3Z_1) bits in total. V is the fair law on them.
- R is U lifted (uniformly within each preimage), with dR/dV ≤ (1 − 1/(8m_c))^{−m_c} ≤ 2. R_E is the same lift applied to the box law.
- F, the indicator of avoiding all head residues as a function of the bits, is a CNF of size S = Z_1^{O_K(1)}, and E_R F = U(G).

**Sandwich [C][E].**
- Lower side: minimize E_D F over probability measures D on {0,1}^N whose moments agree with V's up to degree k. By Bazzi–Razborov the minimum is ≥ E_V F − ε. Finite LP duality turns this into a real polynomial P_− of degree ≤ k with P_− ≤ F on the cube and E_V(F − P_−) ≤ ε.
- Upper side: maximize E_D F over the same measures, and dualize the same way. This gives P_+ of degree ≤ k with P_+ ≥ F and E_V(P_+ − F) ≤ ε.
- Degree: k = C·log²(S/ε).
- Coefficients in the ±1 Fourier basis: each is ≤ E_V|P_±| ≤ 1 + ε. For P_+ use P_+ ≥ F ≥ 0. For P_− use |P_−| ≤ F + (F − P_−).

**Monomials.**
- A monomial χ_S on ≤ k bits touches ≤ k coordinates.
- Hence E[χ_S | t] = f_S(a_1 mod M_1, …, a_K mod M_K) with |f_S| ≤ 1 and **M_i ≤ Z_1^k** (lcm of the touched moduli of exponent i).
- There are ≤ (N+1)^k monomials.

**Transfer [E].**
- |E_{R_E} χ_S − E_R χ_S| ≤ TV((a_i mod M_i)_i) ≤ Σ_i M_i/E ≤ K·Z_1^k/E.
- Hence |E_{R_E} P_± − E_R P_±| ≤ (1 + ε)·(N+1)^k·K·Z_1^k/E = exp(O_K(k·log 3Z_1))/E.

**Choice of ε and the c′ < 1/3 constraint.**
- ε := δ_0·η²/80.
- log(S/ε) = O_K(log 3Z_1) + C_0·log log 3Z_1 + 2 log(1/η) + O(1), so k = O_{K,η}((log 3Z_1)²) = O((log H)^{2c′}).
- Hence k·log 3Z_1 = O_{K,η}((log H)^{3c′}).
- Since c′ < 1/3, exp(O(k log 3Z_1)) = H^{o(1)} ≤ ε·E/10 for H ≥ H_0, and every M_i ≤ Z_1^k = H^{o(1)}.
- For c′ ∈ [1/3, 1/2) both the transfer and the relative-order bound below fail. That regime is HS again.

**Consequences.**
- (H1) ρ ≥ E_{R_E} P_− ≥ E_R P_− − ε/10 ≥ U(G) − 2ε − ε/10 ≥ δ_0 − 3ε. This uses dR/dV ≤ 2 and F − P_− ≥ 0, then (5).
- (H2) E_{R_E}(P_+ − P_−) ≤ E_R(P_+ − P_−) + ε/5 ≤ 2ε + 2ε + ε/5 ≤ 5ε. Hence E_{R_E} P_− ≥ ρ − 5ε and E_{R_E} P_+ ≤ ρ + 5ε.
- (H3) every M_i ≤ H^{o(1)}.

**Remark (not used).** The report's refined block coding ("Encoding the order constraints", "Controlling which moduli occur in the polynomial") uses digit blocks with endpoints 1, 2, 4, …, linear maps with large row weight, and kernel averaging (which preserves P_+ ≥ F as well). It gives Σ_i log₂ M_i ≤ k and 2^{O_K(k)} surviving monomials. If the referee accepts that section, the same proof gives S′ with c′ < min(1/2, 1/C_0). The theorem is stated with 1/3.

## 4. Step 2: the tail of size ≤ A′H, by a fixed-depth Bonferroni sandwich
Let T_1 := {q ∈ P : d_q ≥ H^η, q ≤ A′H} and X := Σ_{q∈T_1} 1_{A_q}.
- Every q ∈ T_1 exceeds H^η, so M := Σ_{T_1} 1/q ≤ Σ_{H^η<p≤A′H} 1/p = log(1/η) + o(1).
- Hence Π_{T_1}(1 − 1/q) ≥ η(1 − o(1)) and Π_{T_1}(1 + 1/q) ≤ (1 + o(1))/η.

**Lemma T (one set T).** For T ⊂ T_1 with |T| ≤ r,

  (ρ − 5ε)/N_T − H^{−ε_BC·K/2 + o(1)} ≤ Pr_box(G ∩ A_T) ≤ (ρ + 5ε)/N_T + H^{−ε_BC·K/2 + o(1)}.

Proof.
1. By P_− ≤ 1_G ≤ P_+ (pointwise on bits, with A_T depending on t only), E[P_− 1_{A_T}] ≤ Pr(G ∩ A_T) ≤ E[P_+ 1_{A_T}] under R_E.
2. For each monomial, E[χ_S 1_{A_T}] = Σ_b f_S(b)·Pr(t ≡ b)·Pr(A_T | t ≡ b), with b ∈ Π_i ℤ/M_i. Conditionally each a_i is uniform on {a < E : a ≡ b_i (mod M_i)}, of length E_{b_i} ∈ [E/M_i − 1, E/M_i + 1].
3. Fourier mod N_T: Pr(A_T | b) = N_T^{−1} Σ_{ξ mod N_T} Π_i φ_i(ξ)·e(−ξ r_T/N_T), with φ_i(ξ) = E_{b_i}^{−1} Σ_{a ≡ b_i (M_i), a<E} e(ξ 2^a/N_T).
4. For ξ ≢ 0, let N′ := N_T/gcd(ξ, N_T) > 1 and ξ′ := ξ/gcd(ξ, N_T), a unit mod N′. Writing a = b_i + M_i·j gives Σ_{j<E_{b_i}} e_{N′}(ξ′ 2^{b_i} θ^j) with θ := 2^{M_i}. After one index shift this is a Bourgain–Chang sum with the unit coefficient ξ′2^{b_i}θ^{−1}.
5. Checking Cor 4.5's hypotheses with δ = η/(2r) and C_0 = r + 1:
   - N′ is squarefree with ≤ r prime factors, so Σν ≤ r < C_0;
   - by (H3), ord_q θ = d_q/gcd(d_q, M_i) ≥ H^η/M_i ≥ H^{η−o(1)} > (A′H)^{η/2} ≥ N′^δ; this is the relative-order (t_q) check;
   - the length E_{b_i} ≥ H^{1−o(1)} > N′^δ.
   Therefore |φ_i(ξ)| ≤ E_{b_i}^{−ε_BC} ≤ H^{−ε_BC/2}.
6. Hence |Pr(A_T | b) − 1/N_T| ≤ max_{ξ≢0} Π_i |φ_i(ξ)| ≤ H^{−ε_BC·K/2}, uniformly in b. So E[χ_S 1_{A_T}] = E[χ_S]/N_T + O(H^{−ε_BC·K/2}).
7. Sum over the ≤ (N+1)^k = H^{o(1)} monomials (coefficients ≤ 1 + ε) and apply (H2). ∎

**Bonferroni.** For odd r, 1_{X=0} ≥ Σ_{j≤r} (−1)^j·C(X, j). Multiply by 1_G and take box expectations. Apply Lemma T's lower bound at even j and its upper bound at odd j. With σ_j := e_j((1/q)_{q∈T_1}):

  Pr(G, X = 0) ≥ ρ·Σ_{j≤r} (−1)^j σ_j − 5ε·Σ_j σ_j − (r+1)(A′H)^r·H^{−ε_BC·K/2 + o(1)}.

- The Bonferroni partial sums alternate around the product, so Σ_{j≤r} (−1)^j σ_j ≥ Π_{T_1}(1 − 1/q) − σ_{r+1} ≥ η(1 − o(1)) − M^{r+1}/(r+1)! ≥ η(7/8 − o(1)), by the choice of r.
- Σ_j σ_j ≤ (1 + o(1))/η.
- K ≥ 2(r+2)/ε_BC makes the last term ≤ H^{−2+o(1)}.
- With ε = δ_0η²/80 and (H1):

  Pr(G, X = 0) ≥ δ_0(1 − 3η²/80)·η·(7/8 − o(1)) − δ_0·η/16·(1 + o(1)) − H^{−2+o(1)} ≥ 0.75·δ_0·η.

## 5. Step 3: the tail above A′H, by absolute union bounds
Let T_2 := {q ∈ P : d_q ≥ H^η, q > A′H}. Since Π P ≤ 2^{AH}, T_2 has ≤ AH/log₂(A′H) elements, and ≤ AH/(L·log₂H) of them exceed H^L.
- **(a) A′H < q ≤ H^L.** Use Cor 4.5 with one prime (N = q, C_0 = 2, θ = 2, δ = η/(2L) = η/6, t = E): q^δ ≤ H^{η/2} < d_q and E > q^δ. So max_{ξ≢0} |φ(ξ)| ≤ E^{−ε_1}, and Pr(A_q) ≤ 1/q + E^{−ε_1·K}. Total ≤ A/(A′·log₂(A′H)) + AH·E^{−3}.
- **(b) q > H^L, d_q ≥ H.** Given a_2, …, a_K the residue 2^{a_1} mod q is fixed, and a_1 < E ≤ d_q, so at most one a_1 works: Pr(A_q) ≤ 1/E. Total ≤ 2A/(L·log₂H).
- **(c) q > H^L, H^η ≤ d_q < H.** Box counting gives Pr(A_q) ≤ (1 + d_q/E)^K·M_K(q) ≤ 3^K·(1/q + C·d_q^{−3/η}) by the atom lemma [R]. This is ≤ 3^K·(1 + C)·H^{−3}. Total ≤ 3^K·(1 + C)·A·H^{−2}.
- Sum: ≤ (A/A′ + 2A/L)/log₂H + O_{A,K}(H^{−2}).
- Since δ_0 ≥ (2(log H)^{c′})^{−C_0} and c′·C_0 < 1, the sum is ≤ 0.25·δ_0·η for H ≥ H_0(A, η, c′).

## 6. Conclusion
- Every q ∈ P lies in P_h, T_1 or T_2.
- Survival ≥ Pr(G, X = 0) − Σ_{T_2} Pr(A_q) ≥ (0.75 − 0.25)·δ_0·η = (η/2)·δ_0, as a fraction of E^K. ∎

## 7. Relation to earlier results
- Theorem S (milestone 1, with referee [agent]) is the special case where the head orders share one period Q and the tail starts at H^{1−ε′}, as long as c ≤ c′.
- S′ needs no common period. The head may contain cliques of primes sharing an order, Fermat-engine primes up to level (log H)^{c′}, and head-smooth primes. This is because the polynomial sandwich replaces conditioning on cells mod Q.
- The relative order t_q = d_q/gcd(d_q, M_i) enters only in Lemma T step 5, where it costs H^{o(1)} because c′ < 1/3.

## 8. What S′ does not cover
- Primes with Z_1 < d_q < H^{o(1)} (the middle range). Their reciprocal mass can be ~(1 − c′)·log log H. That forces Bonferroni depth r → ∞, hence C_0 = r + 1 → ∞ in Bourgain–Chang, whose ε(δ, C_0) has no uniform lower bound.
- Closing the middle range needs complete-model Fourier decay (or multi-prime upper bounds) for moduli built from middle primes relative to ⟨2^M⟩, cliques included. These are the open cores CL and HS.

## 9. Referee checklist
1. (5) and the coding and transfer are [E]. Check that (5) holds for every even K ≥ K_univ, and whether C_0 depends on K: c′ depends on η only through C_0(K(η)).
2. The sandwich: the upper side is the same LP duality as the report's lower side (or the explicit P_+ = (1−J)², already checked).
3. The transfer accounting is as in the report's "Transferring survival to short exponents": M_i ≤ Z_1^k, (N+1)^k monomials, log E ≥ C_1(log 3Z_1)³. Hence c′ < 1/3.
4. Lemma T uses Cor 4.5 with a unit coefficient after an index shift; the progression version is the same as G1's Q2_r.
5. The atom lemma is used only in §5(c), at exponent 3/η.

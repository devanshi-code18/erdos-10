# G1 phase 5: assembled cluster-lemma write-up (answers referee [internal] items (i)–(iv))

## 0. (E3) is UNCONDITIONAL; (T3) not needed
The REFEREED subgroup atom lemma (report.md (2); atom-lemma.md: SOUND, uniform in p and d, constants effective) states: for every A > 2 there are an even K_A and a constant C_A such that, for even R' >= K_A and independent draws uniform on cosets of a size-d subgroup of F_p^*, every atom is <= 1/p + C_A d^{-A}. No lower bound on d relative to p is needed (p >= d^{2A+2}: flattening; p < d^{2A+2}: BGK). Hence, for p with Y < d_p < p^{ε'}:
  max_n Pr_unif(p | m) <= 1/p + C_A d_p^{-A},
and the sum over these primes is <= C Y^{-1+2ε'} + C_A Σ_{d>Y} d^{1-A} = o(1). (At most d primes have order d. In (x,2x] at most x^{2ε'} primes have d_p < p^{ε'}.)
(T3) ⇒ (E3) holds too, by Cauchy–Schwarz: max_n r_6(n) <= T_3. But it is moot: the best published bound is T_3 <~ d^{4.25} (Shkredov–Vyugin type), and the survey conjecture T_3 <~ 20(d^3 + d^6/p) stays open and is not needed.
Why milestone 5 missed this: conditional on β, a tiny-order prime sees only t_p-randomness. Averaged over β, it sees the full order d_p. The cost is the head-density factor (§3).

## 1. Theorem R (PROVED-sketch)
There are fixed K* and c > 0 such that every large odd n has n - Σ_{i<=K*} 2^{a_i} (a_i >= 1, shift <= n/2) with no prime factor <= (log n)^c. Even n: apply to n - 1 and add 2^0. This improves the prior exp(c sqrt(log log n)).

## 2. Parameters, in order
- E = floor(log2(n/(4K*))), Y = (1/3) log E, M = lcm(1..Y) <= E^{0.347}, J = E/M >= E^{0.653}, D = J^{1/3} >= E^{0.217}, z = E^c.
- Fix Q (head) ⇒ ρ_Q, K_Q.
- Then ε1 with (2/ρ_Q) C_U ε1 e^{-1/(4ε1)} <= 1/100.
- Then ε = ε1^2/40, δ = δ(ε) (Bourgain), A = 6, and R' = K* even with R' >= max(K_Q, K_A, 5/δ).
- c <= 1/100; σ = log D/log z >= 0.217/c.
- a_i = β_i + M j_i, β ~ ν on (Z/M)^{R'} with representatives in [1, M], j_i iid uniform on [0, J).

## 3. Head (item ii)
H = {odd q : d_q | M}, finite; G = {q ∤ m for all q ∈ H}, which depends on β only. ν is the distorted law of report.md (uniform congruence proof). A refereed re-proof is A02 LOWER_TAIL.md (SOUND). Apply it with K := R' (monotone in even K), extended uniformly to (Z/M)^{R'}.
- (H1) ν(G) >= 1/2.
- (H2) If f >= 0 depends only on the ℓ-coordinates of β for ℓ | g (g | M), then E_ν f <= (2/ρ_Q) θ(g) E_unif f, with θ(g) = Π_{ℓ|g, ℓ>Q}(1 - ℓ^{-1/4})^{-1} <= g^{η_Q}, η_Q = 2Q^{-1/4}/log Q.

## 4. Tail sieve (piece 1, referee SOUND, slips fixed) + upper-bound sieve on A_p (item i)
P = tail primes p ∈ (Y, z] with t_p >= p^{ε1}, every prime factor of t_p > Y, and ω(t_p) <= W = Y^{1/2}(log log E)^{-2}.
Piece 1 with the referee's fixes: per-divisor error (1/d)Σ_{1<f|d} f^{-4}; remainder O(1/log E)·V; σ >= 0.217/c; J >= E^{0.653}. Result: Pr((m,P) = 1 | β) >= V(1 - O(e^{-σ}) - O(1/log E)), uniformly in β and n.
Upper-bound sieve on A_p, for p ∉ P. Put P'_p = {q ∈ P : gcd(t_q, t_p) = 1}.
- Given (β, j mod t_p), the event p | m is determined.
- For spread d | P'_p(z) with d <= D: gcd(lcm t_d, t_p) = 1, so j_i mod lcm t_d is conditionally uniform up to TV <= D z/J <= E^{-0.43+c}. This is CRT: the joint level is free exactly in this case, as the referee noted.
- Lemma 1 therefore holds conditionally. The stopping tree with flipped signs gives Pr((m, P'_p) = 1 | β, j mod t_p) <= V'_p(1 + O(e^{-σ}) + O(1/log E)).
- mass(P \ P'_p) <= Σ_{ℓ|t_p} C log log z/ℓ <= 3cC log log z/log Y = O(c), so V'_p <= e^{O(c)} V.
- Hence Pr(p | m, (m,P) = 1 | β) <= e^{O(c)} V Pr(p | m | β)(1 + o(1)).

## 5. Union-bound primes with the ν-density factor (items iii, iv)
UB = tail primes not in P (all have d_p > Y). Put g_p = gcd(d_p, M) | F(p) := gcd(p - 1, M), and w_p = θ(F(p)) >= θ(g_p). By (H2) and the atom lemma (a_i uniform mod d_p under uniform β, up to TV <= d_p/E):
  E_ν Pr(p|m|β) <= (2/ρ_Q) θ(g_p)(1/p + C_A d_p^{-A} + R' d_p/E).
(E3') Σ_{UB} θ(g_p)(1/p + C_A d_p^{-A} + R' d_p/E) <= C_U ε1 e^{-1/(4ε1)} + o(1), via U1–U6:
- U1 (R1' Dickman mass, item iv): 1 < t_p < p^{ε1}, no excess, d_p >= p^{1/3}.
  - Then p > Y^{1/ε1} and F(p) >= d_p/t_p >= p^{1/4} (ε1 <= 1/12).
  - For p ∈ (x, 2x] with F = Π ℓ^{f_ℓ}: let ℓ* be the least prime with Π_{ℓ<=ℓ*} ℓ^{f_ℓ} > x^{1/4}, and g = Π_{ℓ<ℓ*} ℓ^{f_ℓ} ∈ (x^{1/4}/Y, x^{1/4}]. The pair (g, ℓ*) is determined by p.
  - Selberg upper sieve (dimension <= 2, modulus g ℓ* <= x^{1/3}, sifting up to x^{1/10} >= Y) for: p prime, p ≡ 1 mod g ℓ*, exact valuations at ℓ | g, p ≢ 1 mod ℓ for ℓ < ℓ* with ℓ ∤ g. Expand θ over primes > ℓ* (factor O(1)).
  - Merge Rankin (σ = 1/log ℓ*) prime-by-prime with the sieve factors: Π_{ℓ<ℓ*}[1 + (θ(ℓ)ℓ^σ - 1)/(ℓ-1) + O(ℓ^{2σ-2})] <= B, an absolute constant.
  - Weighted count <= C (x/log x) Σ_{ℓ*<=Y} (θ(ℓ*)/ℓ*) exp(-(u/4-1)/t) <= C' (x/log x) e^{-(u/4-1)}, where u = log x/log Y and t = log ℓ*/log Y.
  - Dyadic sum over u >= 1/ε1: Σ_{U1} w_p/p <= C_U ε1 e^{-1/(4ε1)}. No GRH and no log Y loss: the sieve's Π(1-1/ℓ) cancels the Rankin product.
- U2 (excess, ℓ^{v_ℓ(M)+1} | p-1): expand w_p = Σ_{a|F(p)} h(a), h(ℓ) <= 2ℓ^{-1/4}. Then Σ <= C log log z Σ_ℓ 1/φ(q_ℓ) << log log z/(sqrt(Y) log Y).
- U3 (ω(t_p) > W): Rankin 2^{ω(p-1)-W} gives Σ <= 2^{-W}(log z)^{O(1)} = o(1).
- U4 (d_p < p^{1/3}, 1/p part): θ <= d_p^{η_Q}, count <= (2x)^{2/3}, so Σ << Y^{-1/4}.
- U5 (atom part): Σ_{d_p>=p^{1/3}} p^{η_Q - A/3} << Y^{-1}; Σ_{d>Y} d^{1+η_Q-A} << Y^{-3}.
- U6 (TV part): R' z^2/E = o(1).

## 6. Assembly
Pr_ν[G ∩ (m, P ∪ UB) = 1] >= E_ν[1_G Pr((m,P)=1|β)] - Σ_{UB} E_ν Pr(p|m, (m,P'_p)=1|β) >= (1/2)V(1-o(1)) - e^{O(c)} V (2/ρ_Q)(C_U ε1 e^{-1/(4ε1)} + o(1)) >= V/4.
Every prime <= z is a head prime (d_q < Y), in P, or in UB; p = 2 is handled by parity. ∎
Inputs:
- head ν: report.md paper proof; A02 LOWER_TAIL.md, refereed SOUND.
- atom lemma: refereed SOUND.
- Bourgain, J. Anal. Math. 97 (2005), restated in CRAS 344 (2007) Remark (2).
- piece 1: refereed SOUND, with fixes.
New here, PROVED-sketch: §0, §4 conditional sieve on A_p, §5 U1–U6. U1 cites Selberg's upper bound (Halberstam–Richert).
Erdős #10: untouched. This gives roughness (log n)^c, not primes, within the cube's ℓ¹ level cap (log n)^{O(k)}.

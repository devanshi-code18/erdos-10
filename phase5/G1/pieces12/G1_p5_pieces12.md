# G1 phase 5, piece 1 (referee-ready draft): the tail sieve with non-spread stops

Notation. E ≍ log n is the exponent range. Head modulus M = lcm(1..Y), Y = (1/3)log E, J = E/M >= E^{2/3}, D = J^{1/3}, z = E^c. Tail draws a_i = β_i + M j_i, i <= R, with j_i iid uniform on [0, J). For a prime p: d_p = ord_p 2 and t_p = d_p/gcd(d_p, M). P is the set of primes p in (Y, z] with t_p >= p^{ε1}, every prime factor of t_p > Y, and ω(t_p) <= W := Y^{1/2}(log log E)^{-2}. Fix ε := ε1^2/40, let δ = δ(ε) be Bourgain's exponent, and take R with δR >= 4. g(d) = 1/d, V = Π_P(1 - 1/p). Spread: lcm(t_{S'}) >= (ΠS')^ε for all nonempty S' ⊂ S. All bounds below are uniform in n and in β.

Input B (Bourgain, J. Anal. Math. 97 (2005), as restated in Bourgain, CRAS 344 (2007) Remark (2)). For any q and any subgroup H < Z_q^* with |H| > q^ε: max_{ξ∈Z_q^*} |Σ_{x∈H} e_q(ξx)| < q^{-δ}|H|.

Lemma 1 (spread divisors). For spread d | P(z), d <= D: |Pr(d | m) - 1/d| <= (1/d)·Σ_{1<f|d} f^{-3} + 2R·D/J.
Proof. Complete model first (j_i uniform mod lcm(t_p : p | d) <= d): Fourier on Z/d. A frequency of support f is a unit mod f. Since lcm(t_{f}) = |<2^M> mod f| >= f^ε, input B gives each coefficient <= f^{-δ}. Hölder over i, and multiplying by cosets c_i permutes support classes, so |Pr - 1/d| <= d^{-1}Σ_{1<f|d} φ(f) f^{-δR}. Short j changes each draw's law mod lcm(t) <= D by total variation <= D/J. ∎

Lemma 2 (small sets are spread). If S ⊂ P and |S| < s0 := ε1/ε = 40/ε1, then S is spread: lcm(t_{S'}) >= max_{p∈S'} t_p >= p_max^{ε1} >= (ΠS')^{ε1/|S'|} >= (ΠS')^ε.

Lemma 3 (minimal non-spread sets are rare). Let s_max := e^2 log log E. For large E, Σ_{S0} p_min(S0)/ΠS0 <= 2(log E)^{-9}, summed over minimal non-spread S0 ⊂ P with |S0| <= s_max.
Proof. Write s = |S0| >= s0 and order S0 as p_1 > ... > p_s. Put L_i = lcm(t_{p_1}, ..., t_{p_i}); then lcm(t_{S0}) = Π_i t_{p_i}/gcd(t_{p_i}, L_{i-1}). Non-spread gives 1 <= ((ΠS0)^ε/lcm)^{1/2}, and p_min <= (ΠS0)^{1/s}. Hence
  p_min/ΠS0 <= Π_i p_i^{-1+ε/2+1/s} t_{p_i}^{-1/2} gcd(t_{p_i}, L_{i-1})^{1/2} <= Π_i p_i^{-1-κ} gcd(t_{p_i}, L_{i-1})^{1/2},
with κ := ε1/2 - ε/2 - ε1/40 >= 0.47 ε1 (using t_p >= p^{ε1} and 1/s <= ε1/40). Sum over the decreasing sequences one prime at a time. With L any lcm of at most s_max values t_q (so ω(L) <= s_max W <= Y^{1/2}, and every prime factor of L exceeds Y):
  Σ_{p∈P} p^{-1-κ} gcd(t_p, L)^{1/2} <= Σ_{g|L} g^{1/2} Σ_{p>Y, p≡1 (g)} p^{-1-κ}
    <= Y^{-κ}[2/(κ log Y) + C log log z·Σ_{g|L, g>1} g^{1/2}/φ(g)]   (Mertens; Brun–Titchmarsh with partial summation)
    <= Y^{-κ}[2/(κ log Y) + C log log z·(exp(4ω(L)Y^{-1/2}) - 1)] <= C' log log E·(log E)^{-κ} <= (log E)^{-κ/2}.
(Here gcd^{1/2} <= Σ_{g|gcd} g^{1/2}, and Σ_{k>=1} ℓ^{k/2}/φ(ℓ^k) <= 4ℓ^{-1/2} for ℓ > Y.) So the size-s sum is <= (log E)^{-κ s/2}, and Σ_{s>=s0} <= 2(log E)^{-κ s0/2} <= 2(log E)^{-9.4}. ∎

Tree. Expand S(A, z) in decreasing primes, S(A_d, w) = |A_d| - Σ_{p<w, p∈P} S(A_{dp}, p), with the beta-sieve (level D, β = beta-sieve parameter) stopping rules, plus two more stops:
- (ii) stop at the first non-spread node;
- (iii) stop when ω(d) = s_max.
At every stop use S(A_d, w) >= 0 if the sign (-1)^{ω(d)} is +, and S(A_d, w) <= |A_d| if it is -. This gives weights λ' with 1_{(m,P)=1} >= Σ_d λ'_d 1_{d|m} for every m. The support supp' consists of spread d <= D with ω(d) <= s_max, and λ'_d = -1 at odd (ii)/(iii) stops.

Lemma 4 (cost of the new stops). Σ_{(ii) stops} Pr(d|m) <= (log E)^{-8} and Σ_{(iii) stops} Pr(d|m) <= 3(log E)^{-e^2}. The same bounds hold with g(d) in place of Pr(d|m).
Proof. (ii): d = d'p_r with d' spread and d' <= D, so Pr(d|m) <= Pr(d'|m) <= 2/d' (Lemma 1). Every non-spread subset of d contains p_r, so d ⊃ S0 minimal non-spread with p_min(S0) = p_r, and |S0| <= s_max because ω(d) <= s_max. Fixing a choice S0(d) makes d ↦ (S0, d \ S0) injective, so the sum is <= 2 Σ_{S0} (p_min/ΠS0)·Π_P(1 + 1/p) <= 4(log E)^{-9.4}·C log z/log Y. Then use Lemma 3. (iii): the nodes are spread, so Pr <= 2g(d), and Σ_{ω(d)=s} g(d) <= (Σ_P 1/p)^s/s! <= (e log log E/s)^s with s = s_max. ∎

Theorem (tail sieve). Uniformly in n and β:
  Pr((m, P) = 1) >= V(1 - O(e^{-σ}) - O((log E)^{-1})),  where σ = log D/log z ≍ 1/(18c).
Proof. Expectation of the pointwise inequality: Σ_{supp'} λ_d Pr(d|m) - Σ_{odd stops} Pr(d|m).
- Remainders: Σ_{supp'} |Pr(d|m) - g(d)| <= Π_P(1 + 1/p)·Σ_{p>Y} 2p^{-3} + 2R D^2/J << (log E)·Y^{-2} + E^{-1/9} = O((log E)^{-1})·V.
- Main term: under the independent model, the full beta sieve gives Σ λ^-_d g(d) >= V(1 - O(e^{-σ})). Removing the subtrees below the (ii)/(iii) stops changes this by at most Σ_{stops} g(d)·Π_P(1 + 1/p) <= (log E)^{-6}. The odd stops add at most another (log E)^{-8} (Lemma 4).
- V >= c' log Y/log z >> (log E)^{-1}.
Combine. ∎

Remarks for the referee. (a) Only spread d <= D enter Lemma 1, so the referee's lcm(t_S) <= J^{1-ε} condition holds. (b) Primes excluded from P (t_p < p^{ε1}; small-prime-power excess; ω(t_p) > W; tiny orders) are handled outside this piece. All except the tiny orders are done by the union bound of milestone 4 (masses written there, unconditional).
# G1 phase 5, piece 2: (E*) for d <= C log2 p. The case is VACUOUS. Integer lifting covers only d <= log2 p + O(R log2 log2 p)

Claim (PROVED). Fix C >= 1 and take the roughness exponent c < log 2/(3C), so z = E^c. Then no tail prime p <= z has d_p <= C log2 p. All such primes are head primes.
Proof. Every d <= Y divides M = lcm(1..Y), so tail primes have d_p > Y = (1/3) log E. For p <= z, C log2 p <= C c log E/log 2 < (1/3) log E = Y. ∎
So piece 2 needs no work. The tiny-order class is exactly R1'' = {p <= E^c : Y < d_p < p^{ε'}}, on which d_p >= log p/(3c): subgroups of size between a large constant times log p and p^{ε'}.

What integer lifting gives (PROVED, for the record). Let r(n) = #{(a_i) ∈ [0,d)^R : Σ 2^{a_i} ≡ n (mod p)}. Each integer N has at most K_R ordered representations as a sum of R powers of 2 (K_R depends only on R: the multiset is a binary splitting tree with R leaves). The integers ≡ n (mod p) in [R, R 2^d) number <= R 2^d/p + 1. Hence
  max_n Pr_unif(p | m) <= K_R (R 2^d/p + 1)/d^R.
This is <= 2K_R d^{-2-η} only when 2^d <= p·d^{R-3}, i.e. d <= log2 p + (R - 3) log2 d. The signed version (2k-term relations, T_k <= K d^k (1 + 2k 2^d/p)) stops at the same place. Cyclotomic lifting (norm of a 2k-term sum of d-th roots of unity <= (2k)^{φ(d)}) needs φ(d) log(2k) < log p, which fails on R1'' because φ(d) >> log p there. So lifting methods cannot reach R1''.

The exact remaining input (piece 3)
(E3) For some fixed R', uniformly in n:
  Σ_{p <= E^c, Y < d_p < p^{ε'}} max_n Pr_unif(Σ_{i<=R'} 2^{a_i} ≡ n (mod p)) <= 1/16,  a_i iid uniform mod d_p.
Then the upper-bound sieve on A_p (milestone 4) turns this into a loss <= V/16, and the cluster lemma closes: pointwise roughness (log n)^c with a fixed budget.
Sufficient conditions (either):
- (E*) T_k(<2> mod p) <= d^{2k-2-η} for d ∈ [log p/(3c), p^{ε'}]. The known bound is d^{2k-2+2^{1-k}} (Shkredov-type). Heuristic truth: k! d^k + d^{2k}/p.
- (N*) Σ_{d<=X} #{p <= z : d_p = d} << X^{2-γ}, a power saving over the trivial X^2 count of primes of order <= X.
With only the known bounds, the sum in (E3) is about E^{cε' 2^{1-k}}·2^k: divergent, but only by an arbitrarily small power of E.
Numerical status: a separate agent is running the survey. My 4-prime check (milestone 4) has max r_6 ≈ d^6/p, consistent with (E*) at R' = 6.

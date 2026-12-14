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

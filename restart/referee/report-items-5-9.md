# Referee verdicts: report.md items (1)–(5)

Independent hostile referee, 2026-12-13. Source: context an internal note (erdos-10/report.md).

**All five items: SOUND.** Nothing FALSE, no substantive GAP. Minor presentation points are listed per item.

## (1) Pointwise sieve with pairwise coprime remainders: SOUND
This verdict depends on the distortion lemmas of the uniform-congruence proof (ν(G) ≥ 1/2, head density 2/ρ_Q, marginal domination by θ). I did not re-referee that proof here.

- **Survival bound (5).** The conditional density ≤ 1/(1−min(α_q,δ_q)) gives conditional KL ≤ 2α_q. Brun–Titchmarsh plus the p ≤ 2a term gives Σ_{p≡1 (a), p≤x} 1/p ≪ (1+log log 3x)/φ(a). The sum Σ g(a)/φ(a) converges. The two-outcome bound D(ν‖U) ≥ ν(G)·log(1/U(G)) − log 2 then gives U(G) ≥ (log 3Z)^{−C0}.
- **Switching lemma.** τ = 1/(64w). Each query is recorded by its position (≤ w), its path value and an end-of-block bit, so there are ≤ (4w)^s records, with probability ratio (2τ/(1−τ))^s. Hence Pr(depth ≥ t) ≤ Σ_{s=t}^{t+w−1} (8wτ/(1−τ))^s ≤ 2·4^{−t}. The decoding order is correct: earlier terms are falsified by fixed bits or by restored path values, and the selected term is the first satisfied one. Path lengths are sums of complete blocks.
- **Fourier tail.** E_ρ Σ_{|S|≥t} |B̂_ρ(S)|² = Σ_T B̂(T)²·Pr(|T∩I| ≥ t). Chebyshev handles |T| > 4t/τ, so the tail above degree ⌈4t/τ⌉ is ≤ 4·4^{−t}.
- **One-sided polynomial.** This is Razborov's proof of Bazzi's theorem.
  - Identity: B = Σ A_i(1−B_{<i}), and E(J−B)² ≤ ε/m.
  - Q = 2J − J² + (1−J)²·ΣA_i equals B where B = 0. Where B = 1, Q − B = (ΣA_i − 1)(1−J)² ≥ 0.
  - E(Q−B) ≤ m·E(J−B)² ≤ ε, and deg Q ≤ 3w + 2d.
- **Encoding.**
  - Random codes: E 2^{−W} = (3/4)^L, union bound over fewer than 2^b combinations. This gives full rank and minimum weight ≥ L/4 ≥ T_h·log₂q.
  - Each prime's event uses O_K(log d(p)) bits, since block endpoints sum to less than 4j. Width is O_K(log 3Z) and the number of terms is Z^{O_K(1)}.
  - R/V ≤ Π(1−η)^{−1} ≤ 2, since Ση ≈ 0.03.
- **Kernel averaging.** F and V are invariant under translations by the kernel, so the averaged polynomial P̄ satisfies P̄ ≤ F and E_V(F−P̄) ≤ ε.
  - Surviving characters lie blockwise in the row space, and each used block costs ≥ T_h·log₂q in degree. Hence Σ_i log₂M_i ≤ k and there are 2^{O_K(k)} monomials.
  - |P̂(S)| ≤ E_V|P̄| ≤ 1+ε, because F − P̄ ≥ 0. Short-interval total variation is O_K(2^k/E).
  - So E_{R_E}F ≥ δ0 − 3ε ≥ δ0/2 once log E ≥ C1·(log 3Z)². That is k = O_K((log Z)²), with Z = exp(c·√(log log n)).
- **Counting.** The block of Z consecutive exponents, the identity gcd(m−2^a, m−2^b) = gcd(m−2^a, 2^{b−a}−1) (rechecked on 9,947 random cases), and the short window with O(log n) perfect powers all check. K ≥ 3 suffices for the window.
- **Minor.** When the last exponent varies, exclude the K−1 fixed exponents. That is O(1) choices and negligible.

## (2) Comparable-prime criterion: SOUND
- Take L = (h+1)(h+2)+h. Either wt(q) ≥ h+2, and a = 0 works, or the L low positions hold at most h ones, so there is a zero run of length ≥ h+2. Then a = 2^j with j ≤ L−h−2 gives wt(q−a) ≥ h+2 and wt(q−a−1) ≥ h+1.
  - I checked every q for h = 1, 2, 3, and 200k sparse random q for each of h = 4, 5, 6. No failure.
- If p < B then ⌊t/B⌋ ∈ {q−a, q−a−1}. Both have weight > h, while ⌊t/B⌋ has weight ≤ wt(t) ≤ h, a contradiction. So p ≥ B > 2^{−L−1}·n, at budget h+1, with c_h = 2^{−(h+1)(h+2)−h−1}.
- The follow-up paragraphs on separated primes and the local pattern also check: O_h(m^h) values of a per interval, and d distinct powers in [a,b) give distinct remainders ≡ n (mod 2^a).
- Novelty: elementary.

## (3) CRT composite-block construction: SOUND
- Bertrand gives one prime in each of the 2L doubling intervals (2^{L+i}, 2^{L+i+1}]. None divides M0.
- m − 2^a ≡ p_a (mod p_a²) and ≡ 0 (mod q_a). So each remainder is composite and divisible by p_a exactly once.
- Each remainder is coprime to M0, and the remainders are pairwise coprime by the order argument.
- The shifts s0 + 2^a have weight exactly K and are ≤ 2^{L+K} ≤ exp(√(log n)), since log n ≈ 16L²·log 2.
- I rebuilt the construction explicitly for L = 2..6 and K ∈ {1, 3, 6}; all assertions hold.
- Minor: oddness of m needs the extra congruence m ≡ 1 (mod 2) in the CRT system. The modulus bound 2^{16L²} still holds.
- Novelty: elementary (Jacobsthal/CRT style).

## (4) Sparse deletion: SOUND
- Stage i deletes at most Σ_{r≤i} C(L_i, r) ≤ (L_i+1)^i primes, each ≥ 2^{L_i−i} − 1.
- Stages active up to X have i ≤ log₂log₂X + O(1), so the total is exp(O((log log X)²)) = X^{o(1)}.
- n_i fails at budget i, so every fixed budget has infinitely many failures in the modified prime set.
- What survives the deletion:
  - each deleted prime changes at most O_h((log X)^h) covered inputs;
  - Bombieri–Vinogradov-type sums change by at most Q·X^{o(1)}·log X ≤ X^{1/2+o(1)};
  - additive exponential sums change by X^{o(1)}.
- The statement is correctly limited to estimates with power-size or Bombieri–Vinogradov-strength error envelopes.
- Novelty: a known type of observation.

## (5) Independent lower-budget construction (Fermat factors and quadratic residues): SOUND
- ℓ ≡ −1 (mod A), A = 8·Π(1+2^t). Then 2 is a quadratic residue and (ℓ−1)/2 is odd, so ord_ℓ(2) is odd. Jacobi reciprocity gives ((1+2^t)/ℓ) = 1. D ≡ 1 (mod d_ℓ) gives 2^D ≡ 2.
- If D ∤ h, then 2^{2^r}+1 divides both W0 and 1+2^h, because h/2^r is odd. So a prime remainder must divide W; these cost O((log X)³) inputs.
- The remaining shifts 2^a and 2^a(1+2^{tD}) are nonzero quadratic residues mod every ℓ. Each ℓ therefore hits with probability exactly 2/(ℓ−1).
- These shifts are automatically coprime to 32·W0, since 1+2^{tD} ≡ 2 mod each prime factor of W0.
- Remaining estimates:
  - Brun–Titchmarsh applies, with W ≤ X^{1/3};
  - W0/φ(W0) is bounded;
  - the factor 1 − (ℓ+1)/(ℓ−1)² ≤ 1 − 1/ℓ, so the product tends to 0.
- The even successor needs at least 4 powers: with an odd prime, drop the unit bit; with p = 2, n−1 ≡ 30 (mod 32) has weight ≥ 4.
- I rechecked the quadratic-residue and order facts numerically for b = 4, 5, 6, and the Fermat-factor divisibility for j ≤ 6.
- Minor: effectively t ≤ b−1 (because a ≥ 1); the larger range used is a harmless superset. X runs over the sparse sequence 2^{b·2^j}, which is consistent with "arbitrarily large X".
- Novelty: Crocker's Fermat-factor device plus a quadratic-residue filter. Independent of, and weaker than, Ding–Sun–Zhao's X^{1−o(1)}.

## Reproducible checks
The script paper_checks.py on the referee node covers:
- the item (2) lemma: exhaustive for h ≤ 3, sparse random for h = 4..6;
- the item (3) CRT rebuild;
- the item (4) deletion counts;
- the item (5) quadratic-residue, order and Fermat-factor facts;
- the item (1) gcd identity.

All pass. These checks are finite only.

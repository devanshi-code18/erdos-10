# Referee verdicts: F1 milestone 1 (F1_REPORT.md v1), 13 Dec 2026

Summary: T1 SOUND (one overstated remark); T2 SOUND (two minor write-up gaps); T3(1) SOUND modulo the definition of S_Q; T3(2) GAP (fixable: the construction is described, not written, and the density formula is off). No FALSE items.

## T1: Theorem 1 with Lemma 1: SOUND
- **Lemma 1** (P(q | s-s') <= C_k min(L, log2 q)^(-k), odd squarefree q):
  - Proof correct. P = (1/q) sum_t |phi(t)|^(2k); Jensen over blocks of length in [B/2, B], B = floor(log2(q/(2k))).
  - Inside a block both sums are < q/2, so congruence means equality, with probability <= C_k/l^k (O_k(1) ordered representations).
  - The profinite version follows the same way, since ord_q(2) >= log2 q.
  - Own exact Fourier check (primes q < 3000 plus several products, L = 5..80): max of P*min(L, log2 q)^k is 2.25 (k=2) and 7.07 (k=3). Bounded, as claimed.
- **Consequences:**
  - E[1_{s != s'} S(s-s')] = O(1): the diagonal must be excluded, since S(0) = infinity. Divisors q > 2^L need |h| <= k 2^(L+1), contributing O(L^(-k)).
  - tau_k(z) -> 0 uniformly in L: the tail is about (log z)^(1-k)/(k-1).
- **Step 1:**
  - A, B, C are correct: B is the truncated singular series by Siegel–Walfisz mod a fixed P_z, and C has error O(P_z^2).
  - The diagonal contributes O(N X log X) = o(X N^2) because N = L^k >> log X for k >= 2.
  - |S - S_z| splits correctly, giving Var_z <= X N^2 (tau_k(z) + o(1)).
- **Step 2:** the Chebyshev step is correct. Restricting shifts to [1,L]^k and ignoring prime powers and the prime 2 only enlarges the failure set, so the upper bound stands.
- **Step 3 (martingale):** correct. For fixed a, the new prime factor averages to 1 over r mod p, independently by CRT. E D_z^2 = (1/2) E S_z(s-s'), which is uniformly bounded by the profinite Lemma 1. So D_z is an L^2-bounded martingale and D_z -> D_inf a.s. and in L^2. limsup_z P(D_z < 3 eps) <= P(D_inf <= 3 eps) -> P(D_inf = 0).
- **(a) unconditional lower bound:** correct. D_y(r) = 0 forces every exactly-k sum (any positive exponents) to meet a prime <= y. j < k powers reduce to k powers mod P_y (2^c = 2^(c-1) + 2^(c-1); 2 = 2^T + 2^T). Remainders exceed y.
  - Small omission: the j = 0 remainder (n itself) is not covered when 0 is not a k-sum mod P_y (e.g. k = 2 at p = 7, where -1 is not in <2>). Harmless: primes have density 0.
- **(c), (d):** correct. D^(k+1)(r) = E_c D^(k)(r - 2^c) passes to the L^1 limit; pi_cov(k) <= P(D_inf = 0); even n reduce to n-1 with budget k-1.
- **GAP (remark only, not (a)–(d)):** "Under HL, density 1 at budget k <=> P(D_inf^(k) = 0) = 0" overstates the result.
  - Only <= is proved: the proved lower bound is pi_cov(k), not P(D_inf = 0).
  - A residue class with D_inf = 0 but no finite covering is not shown to fail at positive density.
  - The two derived "needs" (no finite covering for two/three powers) are fine, since they use only (a).

## T2: Theorem 2: SOUND, two minor gaps
- **Identity:**
  - integral |T|^2 |G|^2 = N^2 integral_0^1 2 eta mu_T(H(eta)) d eta is exact (layer cake with |G| <= N, Fubini). G = conj(U)^k exactly.
  - Var_z = sum_n (R - R_z)^2 is <= that integral (Parseval over all n, restricted to the range), not "=". The brief's "Var = ..." should read "<=".
- **Lemma 2 (McDiarmid):** correct.
  - Flipping binary digit i changes U by c_i <= 2 pi sum_{j<i, j<=L} 2^(j-i).
  - I computed sum_i c_i^2 <= 4 pi^2 [L - 2 + 2/3 + o(1)] < 4 pi^2 L. With E U = 0 and level lambda L/sqrt(2) on Re and Im, this gives 4 exp(-lambda^2 L/(4 pi^2)). Countably many digits are handled by truncation.
  - Monte Carlo (L = 20, 40, 80; 40,000 alphas each): every empirical tail is below the bound, which is very loose.
- **(a) sufficiency:** correct.
  - The split at eta_1^2 = theta/log X with theta^(1/k) = 8 pi^2 c(1+delta)(ln 2)^(1/k) makes the high part's exponent -2c delta L^(1-1/k).
  - The low part is <= eta_1^2 ||t||^2 = O(theta X), using ||t||^2 << X log X (lambda_Q has L^2 norm ~ X log Q).
- **(b) necessity:** correct.
  - Excess failure density delta forces sum (R - R_z)^2 >= delta' eps^2 X N^2, by restricting to failing n with D_z >= 2 eps, which has density >= delta/2 for small eps and large z.
  - Transfer to R - R_Q for large z via tau'_k.
  - Some eta >= eta_1 ~ (log X)^(-1/2) has mu_T(H(eta)) >> X; Lemma 2 then gives sup|S - S_Q| >= sqrt(X) exp(c_delta (log X)^(1-1/k)).
  - So the scale sqrt(X) exp(Theta((log X)^(1-1/k))) holds in both directions, with non-matching constants (c -> 0 suffices; c_delta is forced).
  - "Polylog loss suffices / X^eps does not" is correct; the second half rests on A02's masking model.
- **Gap 1:** the major-arc step z < q <= Q is only "flagged".
  - It does hold: R_Q - R_z has frequencies a/q with P+(q) > z. By the large sieve with Q^2 <= X, ||R_Q - R_z||^2 << X N^2 sum q phi(q)^(-2) P(q | s-s').
  - By Lemma 1 this is << X N^2 [sum_{P+(q)>z} q phi(q)^(-2)(log q)^(-k) + L^(1-k)] -> 0.
  - It should be written out.
- **Gap 2:** the "L^2 form" equivalence "Var = o(X N^2) <=> integral 2 eta mu_T d eta = o(X)" holds only in the direction <=. Targets near the ends of the range appear in the full-line Parseval sum.

## T3: Theorem 3
- **(1) SOUND, modulo the definition of S_Q.**
  - The GRH formula |S(a/q+beta) - mu(q) v(beta)/phi(q)| << sqrt(qX)(1+|beta|X)^(1/2) log^2 X is the standard Hardy–Littlewood form. At Dirichlet scale Q = sqrt(X) it gives X^(3/4) log^2 X.
  - This bounds sup|S - S_Q| only if S_Q is the localized approximant (one rational's term on its Dirichlet arc).
  - With the sharp Ramanujan-sum approximant lambda_Q used in T2, the v-tails of the other rationals q' <= Q are not O(X^(3/4)) in general (crudely up to Q^2 = X).
  - Fix: use one smoothed or localized S_Q in both T2 and T3. The conclusion "short of the critical scale by X^(1/4-o(1)); Vaughan gives X^(4/5)" is unaffected.
- **(2) GAP (fixable; the construction is described, not carried out).** I checked A02 MASKING.md §1–6 against the proposed change.
  - **What works:** take scale-dependent alpha_0(x), c_0(x) -> 0 with c_0 log(1/c_0) <~ alpha_0. Then B_x = x^(o(1)), so (1) holds at x^(1/2+o(1)).
  - **What works:** A02 §6 then gives L_b = L exp(F) with F holomorphic and zero-free on Re s > 1/2 + xi for every xi, hence on Re s > 1/2. So the zeros in Re s > 1/2 are those of L.
  - **What works:** the inner-ball count still dominates its martingale deviation if c_0 -> 0 slowly, with c_0 L -> infinity and r > k. Exceptions are then >= rho(X) X for any prescribed rho -> 0.
  - **Correction needed:** A02's density is (1/2)|I| mu_k e^(-Dk) with D > 4 alpha_0 log 2/c_0 ~ log(1/c_0), i.e. ~ 2^(-k) mu_k c_0^(O(k)). That is not F1's "(c_0/2)^k mu_k". The qualitative conclusion is the same.
  - **Scope:** "keeps GRH" means only the zero locations of L_b in Re s > 1/2. The model has no functional equation and no exact Euler product (A02 §6). So "GRH gives no rate" applies to arguments that use GRH through zeros or x^(1/2+eps) error terms, which is the intended sense.
  - To close: write the scale-dependent version (a short appendix) and correct the density formula.

## Computations (own code)
- Exact collision probabilities for Lemma 1 and Monte Carlo level sets for Lemma 2, as above.
- The F1 Monte Carlo table (local densities) was not re-run; it is not part of T1–T3.

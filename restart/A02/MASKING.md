# A02 — a dense-exception countermodel for power-accurate prime statistics

**PROVED.** Fix \(0<\xi<1/16\). There is a subset \(\mathcal P'\) of the actual primes and a bounded nonnegative weighting \(b(p)\) supported exactly on \(\mathcal P'\) such that:

1. Uniformly in real \(\alpha\),
   \[
   \left|\sum_{p\le x}(b(p)-1)(\log p)e(\alpha p)\right|\ll_\xi x^{1/2+\xi}.\tag{1}
   \]
   The same bound holds uniformly for Dirichlet character twists with modulus at most \(x\).
2. The corresponding discrepancy in arithmetic progressions, summed over **all** \(q\le x^{1/2}\), is
   \[
   \sum_{q\le x^{1/2}}\max_{a\bmod q}\max_{y\le x}
     \left|\sum_{\substack{p\le y\\p\equiv a\bmod q}}(b(p)-1)\log p\right|
   \ll_\xi x^{3/4+\xi}.\tag{2}
   \]
3. With an effective \(C_\xi>0\), for every fixed \(k\ge1\),
   \[
    \liminf_{x\to\infty} E_k^{\mathcal P'}(x)/x\ \,\gg_\xi\ e^{-C_\xi k}.\tag{3}
   \]
   Here exceptions are defined using the support, not the weights. Every positive upper sieve or positive prime-correlation upper bound is inherited up to the fixed weight bound raised to the appropriate number of factors. By scaling all \(\mu_k\) by any constant \(\omega\in(0,1]\), the weight bound can be made arbitrarily close to 1 at the expense of the positive density constant.

There is also a version in which **every retained prime receives the same weight** \(a_*^{-1}\) for a computable constant \(0<a_*<1\). That version still satisfies (1)–(2), and \(\liminf E_k^{\mathcal P'}(x)/x>0\) for every fixed \(k\), with a weaker explicit dependence on \(k\).

In particular the stated statistics, even with **power errors** and the correct leading terms after normalization, cannot by themselves prove a vanishing exceptional density at any fixed budget, let alone a log saving. This is a countermodel for estimates, not a counterexample for the actual primes. It does not preserve the exact Euler product or any discrepancy bound finer than (1)–(2).

## 1. Signed-power balls with bounded relative inner growth

Let \(N=2^L\), \(G=\mathbb Z/N\mathbb Z\). Let \(B_t\subseteq G\) be the sums of at most \(t\) generators from \(\{\pm 2^a:0\le a<L\}\). Repetitions are permitted. For any fixed small \(\alpha_0>0\), choose an effective \(c_0>0\) so small that for \(R=\lfloor c_0 L\rfloor\),
\[
  |B_R|\le \binom{2L+R}{R}\le N^{\alpha_0}\tag{4}
\]
for all sufficiently large \(L\). The first inequality counts multisets of size \(R\), adding a zero symbol; the second follows from \(\binom uv\le(eu/v)^v\) and \(c_0\log(1/c_0)\to0\). For small \(L\) for which (4) has not been assured, set \(R=0\).

Put \(F(t)=\log|B_t|\). Take an effective \(D>4\alpha_0\log 2/c_0\) and let \(r\) minimize \(F(t)-Dt\) over \(0\le t\le R\). For large \(L\), \(F(R)<DR/2\), but \(F(t)-Dt\ge-DR/2\) for \(t\le R/2\), so \(r>R/2\). For **every** \(k\le r\), minimization against \(r-k\) gives
\[
  |B_{r-k}|/|B_r|\ge e^{-Dk}.\tag{5}
\]
No signed-binary normal form or estimate on the growth of individual balls is used. The balls satisfy \(B_u+B_v\subseteq B_{u+v}\), \(-B_u=B_u\).

## 2. Randomly mask overlapping bands

Index independent masks by \((k,j)\), \(k,j\ge1\). For a given \(k\), take \(A_k=2^{2^k}\), \(R_k=2^{k+3}\), and \(N_{k,j}=A_kR_k^j\). The bands \([N_{k,j}/R_k,N_{k,j})\) partition the integers \(\ge A_k\) at that \(k\). For each such mask work in \(\mathbb Z/N_{k,j}\mathbb Z\) and use the radius \(r\) from §1 at its scale. Write \(B=|B_r|\), and choose each of the \(N_{k,j}\) possible centers independently, with probability
\[
  t_k=1-e^{-\mu_k/B},\qquad \mu_k=2^{-k-1}.
\]
Within its band, delete every integer whose residue is in a ball of radius \(r\) about some chosen center. Take the union of these deletions over all masks. Only prime survivors are in \(\mathcal P'\). Let \(Z(n)\) be the indicator of surviving all masks. For a fixed \(n\), there is one active band for each \(k\) with \(A_k\le n\), and exactly \(B\) potential centers cover it in that band. Hence
\[
  a(n):=\mathbb E Z(n)=\exp\left(-\sum_{k:A_k\le n}\mu_k\right),\qquad
  b(p):=Z(p)/a(p),\qquad 1\le a(n)^{-1}\le e^{1/2}.
\]
In particular, \(\mathbb E b(p)=1\) exactly.

For a prefix \([1,x]\), only finitely many masks matter. Every active \(k\) satisfies \(2^k\le\log_2 x\). If the band of \(N\) meets the prefix, \(N\le R_k x\le 8x\log_2 x\), so by (4) its ball cardinality is at most \(B_x=(8x\log_2 x)^{\alpha_0}\). The map from any one band into its group is injective.

## 3. Uniform power-accurate discrepancy

Fix \(x\ge4\), a set \(\mathcal U\subseteq\mathbb P\cap[1,x]\), and deterministic coefficients \(|c_p|\le\log x\) (real or complex). Expose, one at a time, the finitely many independent Bernoulli choices of potential centers in the active bands. For the Doob martingale of \(\sum_{p\in\mathcal U} c_pb(p)\), switching the decision at a center changes the terminal sum by at most \(e^{1/2}\log x\) times the number \(M_c\) of \(\mathcal U\)-elements in that center's band and radius-\(r\) ball. The same bound holds for the difference of conditional expected sums between the two possible decisions, since undisclosed decisions have an identical product law in the two conditional expectations. Thus each real or imaginary martingale increment has absolute value \(O(B_x\log x)\) and conditional variance \(O(t_k M_c^2\log^2 x)\). For one band, \(M_c\le B\), \(\sum_c M_c=B|\mathcal U\cap\text{band}|\), and \(t_k\le\mu_k/B\). Summing over centers gives
\[
 \sum_c t_k M_c^2\le \mu_k B|\mathcal U\cap\text{band}|.
\]
Bands are disjoint at each \(k\), and \(\sum_k\mu_k\le 1\). Therefore the total conditional variance is deterministically \(O(B_x|\mathcal U|\log^2 x)\).

The usual Bernstein martingale inequality (if increments have bound \(D_0\), and the predictable quadratic variation is at most \(V\), the upper tail at \(u\) is at most \(\exp[-u^2/(2(V+D_0u/3))]\)) now gives, for any chosen \(C_1\), probability \(O(x^{-C_1})\) that
\[
 \left|\sum_{p\in\mathcal U}c_p(b(p)-1)\right|
 > C_2\bigl(\sqrt{B_x|\mathcal U|}+B_x\bigr)(\log x)^2 .\tag{6}
\]
The constant \(C_2\) is effective in \(C_1\). Apply the bound to both signs and both components. For completeness, that martingale inequality follows by conditioning the estimate \(e^{ts}\le 1+ts+(e^{tD_0}-1-tD_0)s^2/D_0^2\) for \(s\le D_0\), then exponential Markov; the power-series bound \(e^v-1-v\le v^2/(2(1-v/3))\), \(0\le v<3\), gives the displayed Bernstein form.

For each integer \(x\), take all progressions modulo \(q\le x\), all prefix endpoints \(y\le x\), every additive twist in a grid of spacing at most \(x^{-4}\), and every Dirichlet character of modulus \(\le x\), also with all prefix endpoints. Only \(O(x^5)\) tests are needed, using separately the progression, additive and character families (not their Cartesian product). All additive twists follow from the grid: the derivative of any such exponential sum is \(O(x^2\log x)\), since \(|b(p)-1|\) is uniformly bounded. The union failure probability is \(O(x^{-3})\), with constants chosen large enough. For the progression tests \(|\mathcal U|\le x/q+1\), so summing (6) yields
\[
 \ll (\log x)^2\left(\sqrt{B_x}\,x^{3/4}+B_x x^{1/2}\right),
\]
using \(\sum_{q\le \sqrt x}q^{-1/2}\ll x^{1/4}\). For additive and character tests use \(|\mathcal U|\le x\). Take \(\alpha_0=\xi/2\), so all logarithmic losses are absorbed, giving (1) and (2) on successful tests. Real \(x\) then follows by rounding up, using the larger set of tests.

## 4. Positive lower density at every fixed budget

Fix \(k\). At each large scale \(N=N_{k,j}\), take \(I=[N-\lfloor N/2^{k+2}\rfloor,N)\). Select the \(n\in I\) in some **inner** ball of radius \(r-k\) about a chosen center of the \((k,j)\) mask. The expected number is
\[
  |I|\left(1-e^{-\mu_k|B_{r-k}|/|B_r|}\right)\ge \tfrac12|I|\mu_ke^{-Dk},\tag{7}
\]
uniformly for \(r\ge k\). The same martingale bound as (6), now with the smaller centre-intersection count, ball radii \(r-k\), coefficients 1 and a single mask, gives deviation \(O((\sqrt{B|I|}+B)(\log N)^2)\) outside an event of probability \(O(N^{-3})\). This is \(o_k(|I|\mu_ke^{-Dk})\) because \(B\le N^{\alpha_0}\), \(\alpha_0<1\). The failure probabilities summed over all \((k,j)\) are finite (the scales grow at least geometrically in \(j\), and \(A_k\) is doubly exponential).

Any potential representation \(n=p+s\) with at most \(k\) powers has \(s\le N-2^{L-k}=N(1-2^{-k})\) by carrying to binary (if \(k\le L\)), so \(p\ge(3/4)N2^{-k}\). In particular \(p\) is in that mask's band. Also \(s\bmod N\in B_k\); thus if \(n\) is in an inner ball, \(p=n-s\) is in the same center's outer ball and was deleted. The prime 2 is not a missing case: the size inequality excludes it at these scales. Every counted \(n\) is therefore an exception. By summability of both collections of failure probabilities, the first Borel–Cantelli lemma gives realizations in which all but finitely many tests and all but finitely many mask-deviation inequalities succeed. Alternatively, a union bound after explicit finite cutoffs gives positive probability of simultaneous success beyond those cutoffs (requiring all tests at those parameters), so cutoffs can be chosen effectively. For each sufficiently large \(x\) choose the largest \(N_{k,j}\le x\); then \(N_{k,j}>x/R_k\). Apply (7) and the deviation bound at that scale to obtain (3), with effective constants since \(|I|/N\gg2^{-k}\), \(R_k=2^{k+3}\) and \(\mu_k=2^{-k-1}\).

**Constant normalization.** Repeat with \(\mu_k=2^{-4\cdot 2^k}\), set \(a_*=\exp(-\sum_k\mu_k)\), and put \(b(p)=Z(p)/a_*\). Since the first inactive budget at \(n\ge2\) has \(2^k>\log_2 n\), \(|a(n)/a_*-1|\ll n^{-4}\). The centering error from all primes is therefore \(O(1)\) in each individual test and \(O(x^{1/2})\) after summing progression tests. The martingale proof is unchanged; (7) still gives a positive lower proportion for each fixed budget, now \(\gg \mu_k 2^{-2k}e^{-Dk}\).

## 5. Scope of the obstruction

- The countermodel's additive and character errors are near square-root size even after normalization. In particular it retains Vaughan's power bounds including their stated logarithmic factors. It also retains the usual truncated major-arc formula with the same Dirichlet zeros whenever its allowed error dominates \(x^{1/2+\xi}\). Derive this either from (1), by smooth partial summation at amplitudes comparable to \(x\), or directly from the analogous character statement with sufficient slack. It does not retain an exact explicit formula identity to arbitrary precision.
- Bounds on the circle such as a uniform absolute error of order \(x^{1/2+\xi}\) may be far too large in weighted \(L^2\) on the sparse frequencies relevant to powers of two. A successful fixed-budget argument must supply finer information, or use prime-specific facts not invariant under this masking. Improving the exponents in the ordinary zero-density theorem or in Vaughan's usual bound, **while keeping only** estimates no finer than (1)–(2), cannot prove a fixed-budget log saving. The precise hypotheses preserved here are (1)–(2) and upper bounds dominated by the prime support with a bounded multiplicative change; this is not an impossibility result for all circle methods.

## 6. The zero sets are also preserved in a half-plane

**PROVED.** The weighted Euler product \(L_b(s,\chi)=\prod_p(1-\chi(p)p^{-s})^{-b(p)}\), initially defined by its logarithm for \(\Re s>1\), has a meromorphic continuation to \(\Re s>1/2+\xi\) with exactly the same zeros and poles, including multiplicities, as the ordinary Dirichlet \(L(s,\chi)\) there. Indeed for \(\Re s>1\),
\[
 L_b(s,\chi)=L(s,\chi)\exp\left(\sum_p(b(p)-1)\chi(p)p^{-s}+
    \sum_p\sum_{m\ge2}\frac{(b(p)-1)\chi(p)^m}{m p^{ms}}\right).
\]
The double sum converges absolutely locally uniformly on \(\Re s>1/2\) because the weights are bounded. The first sum is holomorphic for \(\Re s>1/2+\xi\) by two partial summations from (1) for the character: first remove \(\log p\), and then multiply by \(p^{-s}\). For a fixed character with conductor \(q\), the finite initial range \(x<q\) is irrelevant to convergence. The exponential factor is therefore holomorphic and nonvanishing on the asserted half-plane, proving the claim. This includes the real exceptional zero and the entire zero-density family sufficiently near 1. The model still lacks the specific Euler factors with weight exactly 1 at every prime, the ordinary functional equation, and the exact arithmetic identities for \(\Lambda\).
- The construction is compatible with the growing-budget theorem: (3) decays with \(k\). The hidden constants in a true upper bound for the actual primes are not constrained by the lower bound for this different support.

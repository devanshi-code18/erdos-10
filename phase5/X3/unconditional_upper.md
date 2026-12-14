# Erdős #10: unconditional fixed-budget densities

Private research note · 14 December 2026. **PROVED** marks an argument given here, using specified published inputs; the new derivation is ready for referee review. **CHECKED** marks a source statement or verified calculation. Neither result assumes the generalized Riemann hypothesis for Dirichlet or other $L$-functions.

**PROVED.** At budget $k=10$, the upper density of unrepresented odd integers is at most **4.403053%**. The 2020 Pintz–Ruzsa II lemma alone gives **5.469187%** with the same local constants. These are fixed-budget limsup bounds; they do not supersede A02's uniform-in-$k$ theorem when $k$ grows with $X$. **CHECKED.** The exact certified local cap used at $k=10$ is $\Delta_{10}\le 7.2522426\times10^{-6}$. The table covers every $k=2,\ldots,30$; the [certificate bundle](certificate.zip) is included in this artifact.

## 1. Statement and conventions

Let $F_k^{\mathrm{odd}}$ be the upper failure density relative to odd integers for representations by a prime plus at most $k$ powers of 2. All limits below take $X\to\infty$ with $k$ fixed. Put $\rho=0.789401$ and let $\Delta_k=A_k/2-1$ be the local-series variance as in the first report. We prove

$$F_k^{\mathrm{odd}}\le\frac{\Delta_k+c\rho^{2k-2}}{1+\Delta_k+c\rho^{2k-2}},\qquad k\ge2,$$

with $c=3.25$ using the Johnston–Trudgian uniform pair sieve, or $c=4.0826$ from Pintz–Ruzsa II alone. The modern estimate also gives the distinct-shift **prefix** moment bound $\limsup_X(B_{k,[1,X]}-A_k)\le 6.50\rho^{2k-2}$. No unconditional claim about a translated dyadic moment is needed here.

## 2. Which inputs are unconditional

**CHECKED: primary source.** Pintz–Ruzsa, *On Linnik's approximation to Goldbach's problem, II*, Acta Math. Hungar. **161** (2020), 569–582 ([author manuscript](https://real.mtak.hu/124682/1/PintzRuzsa200219.pdf); [opened copy](https://fandai.donguapan.workers.dev:443/https://real.mtak.hu/124682/1/PintzRuzsa200219.pdf)). Their $r'_k(n)$ uses the logarithmic prime weight, primes above a power cutoff $X_1=X^{1-\epsilon_0}$, and ordered exponents in $[1,L]$ with $L\sim\log_2X$ and $k2^L=o(X)$. Lemma 9, equation (6.1), is explicitly unconditional:

$$\sum_{n\le X}r'_k(n)^2\le 2XL^{2k}\big(1+A_{\rm PR}(k)+4.0826\rho^{2k-2}+\varepsilon\big).$$

Their $A_{\rm PR}(k)$ in Lemma 7 is $\Delta_k$, not our $A_k$: their singular-series sum divided by $2L^{2k}$ tends to $1+A_{\rm PR}(k)$. Equation (6.6) gives the first moment $\sum_{n\le X}r'_k(n)\sim XL^k$. This directly yields the standalone column by Cauchy–Schwarz. Their Lemma 5 is the $4.0826$ bound for the one-power minor-arc seed in units of $2XL^2$; Lemmas 2 and 6 handle the exceptional large-value band. The following paragraphs explain how to sharpen the same argument rather than assume a GRH major-arc asymptotic.

**CHECKED: major arcs and zero density.** J. Pintz, [*A new explicit formula … I*, Acta Arith. 210 (2023), 53–94](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/online/115148/a-new-explicit-formula-in-the-additive-theory-of-primes-with-applications-i-the-explicit-formula-for-the-goldbach-problem-and-the-generalized-twin-prime-problem), [accessible manuscript](https://arxiv.org/pdf/1804.05561), Theorem 1, equation (2.11), gives the **difference** major-arc coefficients once $P_0\le X^{4/9-\eta}$ and an admissible $P\in[P_0X^{-\eta},P_0]$ is selected; it does not assert the pole term alone. Here $N^*(\sigma,T,Q)$ counts zeros at real part at least $\sigma$, height at most $T$, over primitive characters of conductor at most $Q$. The underlying inputs are unconditional:

- Montgomery's density bound $N^*\ll(Q^2T)^{3(1-\sigma)/(2-\sigma)}\log^9(QT)$ (Pintz Lemma 4.16). Heath-Brown's bound $N^*\ll_\varepsilon(Q^2T^{6/5})^{(20/9)(1-\sigma)+\varepsilon}$ and Jutila's log-free bound $N^*\ll_\varepsilon(Q^2T)^{(2+\varepsilon)(1-\sigma)}$ for $\sigma\ge4/5$ are Lemmas 4.17–4.18. The hybrid estimate Lemma 4.19 and Montgomery's bound control the two ranges of the discarded-zero terms in (8.10)–(8.12). The explicit-formula development also gives its auxiliary log-free density estimates in Lemmas 4.20–4.21. No density hypothesis is assumed.
- Retain the pole and the zeros with primitive conductor $r_i\le P$, $\beta_i\ge1-H/\log X$ and $|\gamma_i|\le\sqrt X$. Jutila gives $O(e^{3H})$ such zeros, with multiplicity, for each fixed $H$ (Pintz–Ruzsa II (2.15)). Indeed $(2+\varepsilon)(8/9+1/2)<3$ for small fixed $\varepsilon$. The discarded part is $O_\eta(\mathfrak S(h)X e^{-c_\eta H})+O_\eta(X^{1-\epsilon_0})$ in the explicit formula. Fix $H$ to make the first error arbitrarily small relative to $X\mathfrak S(h)$, then let $X$ tend to infinity.
- **Exceptional zeros are retained, not excluded.** The Landau–Page theorem permits at most one true Siegel zero in its narrower strip (Pintz Lemma 4.13), but the larger retained set may contain several real or complex zeros. Pintz–Ruzsa II Corollary 1, especially (2.26)–(2.32), localizes their significant corrections to gaps for which $r_i\mid b h$ for some bounded integer $b$. Equivalently, in Pintz's generalized singular-series estimate, a nonprincipal term is uniformly small relative to $\mathfrak S(h)$ if the corresponding ratio $r_i/(r_i,h)$ is large. For nonreal primitive characters the hybrid zero-free region of Iwaniec, equation (2.30) of Pintz–Ruzsa II, implies the odd radical of $r_i$ tends to infinity in this strip: its denominator contains $O(\log\operatorname{rad}(r_i))$ plus $O((\log X\log\log X)^{3/4})=o(\log X)$. For real primitive characters the conductor is an odd squarefree part times $1,4$, or $8$. Bounded conductors cannot contribute: the fixed-conductor zero-free region excludes nonexceptional zeros in the strip and a fixed real exceptional zero, if present, is strictly below 1. Their quantitative version cites Pintz and Goldfeld–Schinzel; mere growth suffices (their (2.32)). The handling here is by a weighted count on the resulting divisibility classes, not by assuming away the exceptional zero. The Deuring–Heilbronn argument in Pintz's separate exceptional-set theorem is not needed for this upper moment.

**CHECKED: other inputs.** [Johnston–Trudgian, Proposition 2 and Lemma 2](https://arxiv.org/pdf/2605.17825v2) use Lichtman's unconditional [uniform moving-residue distribution and sieve results](https://arxiv.org/abs/2309.08522) (their cited Theorems 1.2 and 1.7). Their uniform unweighted pair bound has coefficient $C_1=6.7814$ against $C_0X(\log X)^{-2}\prod_{p\mid h,p>2}(p-1)/(p-2)$, i.e. factor $C_s=3.3907$ against $X\mathfrak S(h)/(\log X)^2$. Here $C_0=\prod_{p>2}(1-(p-1)^{-2})$. This applies to every even $0<|h|<X$ with both primes at most $X$, not only fixed gaps. Their stronger Elliott–Halberstam-dependent result is not used. The [Pintz bound quoted in Tomar, §2](https://hexagonmath.org/pdf/2611.00472v2) is $C_0R_0<1.2784421041$ for $R_0=\sum_{d\text{ odd sf}}g(d)/\operatorname{ord}_d(2)$ and $g(d)=\prod_{p\mid d}(p-2)^{-1}$.

## 3. Proof of the modern prefix bound

Take $L=\lfloor\log_2(X/(\log X)^4)\rfloor$, $G(\alpha)=\sum_{a=1}^L e(2^a\alpha)$, $Z=|G|/L$, $S(\alpha)=\sum_{X_1<p\le X}(\log p)e(p\alpha)$, and $W_k(h)$ the number of ordered pairs of $k$-tuples with shift difference $h$. Let $\mathfrak M$ be the arcs $|\alpha-a/q|\le P/(qX)$, $q\le P$ and $(a,q)=1$, and $\mathfrak m$ their complement. For fixed $0<\eta<1/45$ use Pintz's choice $X^{4/9-2\eta}\le P\le X^{4/9-\eta}$; in particular $P>X^{2/5}$. Write $R_\mathfrak M(h)=\int_\mathfrak M |S|^2e(-h\alpha)d\alpha$.

### Exceptional divisibility loses negligible weight

**PROVED.** Uniformly for arbitrary odd squarefree $q=q(X)\to\infty$ and fixed $k\ge1$,

$$L^{-2k}\sum_{h\ne0,\,q\mid h}W_k(h)\mathfrak S(h)=o(1).$$

For odd $d$, fix all but one of the $2k$ exponents. Congruence modulo $[d,q]$ permits either no choice or one exponent class modulo $\operatorname{ord}_{[d,q]}(2)$, so the probability is at most $1/\operatorname{ord}_{[d,q]}(2)+1/L$. Expand $\mathfrak S(h)=2C_0\sum_{d\mid h,\,d\text{ odd sf}}g(d)$ for $h\ne0$. First drop prime factors above $Y=(\log X)^2$; the error is $O(1/\log X)$ uniformly in nonzero $|h|\le X$ (Mertens for the retained product and at most $\log X/\log Y$ omitted divisors that are prime). For fixed $D$, the $d\le D$ part tends to zero by $\operatorname{ord}_{[d,q]}(2)\ge\operatorname{ord}_q(2)\ge\log_2(q+1)$. The $d>D$ part is bounded by a constant times $\sum_{d>D}g(d)/\operatorname{ord}_d(2)+O(\log Y/L)$, since the total retained product is $O(\log Y)$. The order sum converges (Romanoff): the mass $\sum_{\operatorname{ord}_d(2)\le T}g(d)$ is $O(\log(2T))$ by bounding prime factors in $\prod_{j\le T}(2^j-1)$, whose log is $O(T^2)$; then sum over order bins. Let $D\to\infty$.

For a retained exceptional conductor $r_i$, let $d_i$ be its odd radical and choose $B$ to be the least common multiple of the finitely many possible small integers $b$ in $r_i\mid bh$. Then $q_i=d_i/(d_i,B)$ divides every exceptional $h$ for that conductor and tends to infinity. The preceding bound applies to each, uniformly over the bounded number of conductors. Each archimedean zero term in the explicit formula is $O(X)$ and each generalized singular series is $O(\mathfrak S(h))$. Outside the exceptional divisibility classes make their sum as small as needed using the conductor-ratio bound, choosing the conductor threshold after $H$. This proves, for every fixed $\eta$ and $k$, that in the normalized *off-diagonal average* the explicit formula's errors can be made arbitrarily small. The pole–pole term is $(X-|h|+O(X_1))\mathfrak S(h)$ for our shifts $|h|\le k2^L=o(X)$. The singular-series mean for the tuples is $A_k=2(1+\Delta_k)$, by the same order-sum argument as in the first report. For $k\ge2$, the diagonal of the $k$-shift major-arc moment is negligible: $W_k(0)=O_k(L^k)$ by binary carrying and $\int|S|^2\ll X\log X$. Hence the major arc term divided by $XL^{2k}$ is $A_k+o(1)$ in the sense of choosing the explicit-formula accuracy arbitrarily small before $X\to\infty$. For the seed $k=1$ we also need a *lower* bound on the diagonal term.

### The seed: an unconditional diagonal lower bound

**PROVED.** Uniformly for the allowed $P$, $R_\mathfrak M(0)\ge(1-o(1))X\log P$. For $p>X_1>P$ and $q\le P$, $c_q(p)=\mu(q)$, so the reduced-numerator sum of $S(a/q+\beta)$ is exactly $\mu(q)S(\beta)$. Cauchy–Schwarz in $a$ thus bounds the sum of squares below by $\mu(q)^2|S(\beta)|^2/\varphi(q)$. Restrict to $q\le P/J$ and $|\beta|\le J/X$ for any fixed $J\ge1$, staying inside the disjoint arcs. By the prime number theorem and partial summation, $X^{-1}S(v/X)\to\int_0^1e(vt)dt$ uniformly on $|v|\le J$. Also $\sum_{q\le P/J}\mu(q)^2/\varphi(q)=\log P+O_J(1)$ by the elementary convolution with $n^{-1}$ (local residual values $u(p)=1/[p(p-1)]$, $u(p^2)=-1/[p(p-1)]$ and zero at higher powers). The resulting factor $\int_{-J}^J|\int_0^1e(vt)dt|^2dv$ tends to 1 by Plancherel. This gives the needed log subtraction without using GRH even for the diagonal; compare Pintz–Ruzsa II's remark after (4.7).

Parseval and the uniform sieve give the total one-power seed divided by $XL^2$ at most $C_s A_1+\log 2+o(1)$, where $A_1=2C_0R_0$. Subtract the major off-diagonal contribution $A_1$ and the major diagonal contribution at least $(\log P/\log X)\log2$. In units of $2X$ for the normalized $Z^2$ integral, the minor seed is at most

$$\frac12(C_s-1)A_1+\frac{1-\log P/\log X}{2}\log 2+o(1),$$

with the explicit-formula accuracy taken as small as needed. Sending $\eta\downarrow0$ gives the upper coefficient $(3.3907-1)\cdot1.2784421041+(5/18)\log2<3.25$. This is the constant in Johnston–Trudgian (19) at the upper edge of the admissible $P$ range. No exact choice $P=X^{4/9-\eta}$ is assumed.

### The minor arcs and Cauchy–Schwarz

**PROVED.** The unconditional Vinogradov–Vaughan bound ([Pintz–Ruzsa II, Lemma 2], Pintz Lemma 4.10) gives $|S(\alpha)|\ll X^{4/5}(\log X)^4$ on the minor arcs: the Dirichlet approximation has denominator between $P$ and $O(X/P)$, and the terms $X/\sqrt q$ and $\sqrt{Xq}$ are at most order $X^{4/5}$. The same bound applies to the truncated prime sum by subtracting the smaller prime prefix. By Pintz–Ruzsa II Lemma 6 (Pintz–Ruzsa I, §7 Corollary 2 applied with scale $2^L$), $\{Z>\rho\}$ has measure $O(2^{-3L/5}L^{-100})=O(X^{-3/5}L^{-97})$ for our shortened $L$. Therefore its intersection with the minor arcs contributes $o(X)$ to $\int |S|^2Z^{2k}$, since $Z\le1$. On the rest of the minor arcs, $Z^{2k}\le\rho^{2k-2} Z^2$. Adding the disjoint arc contributions gives

$$\limsup_X\frac{1}{XL^{2k}}\sum_{n\le X}r'_k(n)^2\le 2\big(1+\Delta_k+3.25\rho^{2k-2}\big).$$

Indeed, Parseval bounds the target-restricted second moment by the torus integral; for each fixed $\eta$ one may send the generalized-zero errors to zero, and then send $\eta$ to zero because the left-hand limsup is independent of the arc choice. Unlike a global-model norm inequality, this proof adds squared masses and pays no Minkowski cross term.

The prime number theorem gives $\sum_{n\le X}r'_k(n)\sim XL^k$, as the shifts are $o(X)$ and $X_1=o(X)$. This weight is supported on odd integers and on actual prime representations. Cauchy–Schwarz bounds the represented lower density among odds by $1/(1+\Delta_k+3.25\rho^{2k-2})$. For all integers use the mean of the odd upper-failure bounds at budgets $k$ and $k-1$; even successors cost the power $2^0=1$. The distinct-shift prefix upper bound follows since each exactly-$k$ shift with distinct bits at most $L$ occurs $k!$ times in $r'_k$. Lower popcounts and top exponents account for $O_k((\log X)^{k-1}\log\log X)$ shifts and have negligible normalized contribution by the uniform sieve and $\mathfrak S(h)\ll\log\log X$; for each shifted pair, discarding arguments at most $X_1$ or proper prime powers costs $o(X)$ uniformly. The true diagonal is negligible for $k\ge2$. This transfers the upper bound, not an asymptotic formula for the actual prime pair correlation.

## 4. Failure-density table

**CHECKED.** Exact rational evaluation, rounded up. The modern all-integer column uses the preceding odd budget for even targets. The old project sieve-only number was about 75% at $k=10$ (A02's all-integer bound was 75.03% with slack). This is distinct from A02's effective uniform $E_k(X)\ll Xe^{-k/200}$. Modern odd bounds first drop below 1%, 0.1% and 0.01% at budgets **14, 19, 23**; the all-integer crossings are **14, 19, 24**.

| k | Certified cap on $\Delta_k$ | Odd, modern | All integers, modern | Odd, PR II alone |
|---:|---:|---:|---:|---:|
| 2 | 0.0554900000000 | 67.540270% | — | 72.218968% |
| 3 | 0.0135980000000 | 56.056332% | 61.798301% | 61.523021% |
| 4 | 0.0039920000000 | 44.147773% | 50.102053% | 49.797042% |
| 5 | 0.0019712870695 | 32.978062% | 38.562917% | 38.179985% |
| 6 | 0.0004788575168 | 23.422850% | 28.200456% | 27.751394% |
| 7 | 0.0001350735213 | 15.997614% | 19.710232% | 19.302527% |
| 8 | 0.0000451381000 | 10.605406% | 13.301510% | 12.969086% |
| 9 | 0.0000181427049 | 6.883058% | 8.744232% | 8.496180% |
| 10 | 0.0000072522426 | **4.403053%** | 5.643056% | 5.469187% |
| 11 | 0.0000033588049 | 2.789965% | 3.596509% | 3.479759% |
| 12 | 0.0000017704397 | 1.757020% | 2.273493% | 2.197208% |
| 13 | 0.0000010415000 | 1.102186% | 1.429603% | 1.380625% |
| 14 | 0.0000006711043 | 0.689699% | 0.895942% | 0.864844% |
| 15 | 0.0000004663596 | 0.430913% | 0.560306% | 0.540698% |
| 16 | 0.0000003451547 | 0.268968% | 0.349941% | 0.337632% |
| 17 | 0.0000002716615 | 0.167784% | 0.218376% | 0.210670% |
| 18 | 0.0000002213140 | 0.104627% | 0.136206% | 0.131390% |
| 19 | 0.0000001871299 | 0.065229% | 0.084928% | 0.081922% |
| 20 | 0.0000001632297 | 0.040663% | 0.052946% | 0.051070% |
| 21 | 0.0000001461384 | 0.025348% | 0.033005% | 0.031835% |
| 22 | 0.0000001337157 | 0.015802% | 0.020575% | 0.019845% |
| 23 | 0.0000001245970 | 0.009852% | 0.012827% | 0.012372% |
| 24 | 0.0000001178856 | 0.006144% | 0.007998% | 0.007714% |
| 25 | 0.0000001129274 | 0.003833% | 0.004988% | 0.004811% |
| 26 | 0.0000001091930 | 0.002392% | 0.003113% | 0.003002% |
| 27 | 0.0000001063921 | 0.001495% | 0.001944% | 0.001875% |
| 28 | 0.0000001043119 | 0.000936% | 0.001215% | 0.001172% |
| 29 | 0.0000001027927 | 0.000587% | 0.000761% | 0.000735% |
| 30 | 0.0000001017145 | 0.000370% | 0.000478% | 0.000462% |

## 5. Local-series certificate and how to rerun it

**PROVED (series).** For $u_q(a)=\operatorname{ord}_q(2)^{-1}\sum_{j\bmod\operatorname{ord}_q(2)}e(a2^j/q)$,

$$\Delta_k=\sum_{\substack{q>1\ \,\text{odd squarefree}}}\varphi(q)^{-2}\sum_{(a,q)=1}|u_q(a)|^{2k}.$$

The finite product of odd local factors is the product of $1+c_p(h)/(p-1)^2$. Expand it over $q$ and average the ordered shift difference: the Ramanujan coefficient becomes the displayed primitive-numerator sum. Taking the finite product limit agrees with the convergent divisor-series limit, by the same Romanoff order bound used above. Every term is nonnegative.

**PROVED (tail calculation).** For a dyadic bin $u<q\le2u$ and $V_b=b^{-1}\sum_{j=0}^{b-1} e(2^j\alpha)$, Jensen on the cyclic doubling orbit and permutation of the primitive numerators give the upper bound obtained by replacing each $u_q(a)$ by $V_b(a/q)$ after summing numerators. Reduced fractions in this bin are at least $(4u^2)^{-1}$ apart. The additive large sieve for $V_b^k$ now bounds the bin's contribution by

$$\left[\max_{q\le2u,\ q\ \mathrm{odd}}(q/\varphi(q))^2\right] \left(4+\frac{k2^{b-1}}{u^2}\right)\frac{D_k(b)}{b^{2k}},$$

where $D_k(b)$ is the integer equal-sum count of two ordered $k$-tuples. This permits block length roughly $2\log_2u$, twice the length allowed by avoiding wraparound in each single denominator. Exact $D_k(b)$ comes from the carry automaton; a state records assigned label counts $a,a'$ and carry difference $c$, and placing $i,i'$ labels on the next bit contributes $\binom{k-a}{i}\binom{k-a'}{i'}$ and passes $(c+i-i')/2$ if integral. The first 32 bins above 32768 use the best of seven block lengths and the A02 single-denominator bound (the original proof and code are in the private context archive, A02 `SMALL_K.md`). The prefactor in brackets is bounded by choosing as many smallest odd primes as fit in the product bound $2u$.

For the far tail one may lower the moment from $k$ to $r\le k$. Reverse carrying from the set bits of an integer: every multiset of $r$ summands arises from a planar forest with those bits as ordered roots and $r$ leaves. For $w$ roots the count is $\frac{w}{2r-w}\binom{2r-w}{r-w}\le\operatorname{Cat}_{r-1}$ (the ratio at successive $w$ is at most 1, with equality for $w=1$). Thus $D_r(b)\le r!\operatorname{Cat}_{r-1}b^r$. For $u=2^m$ choose $b=2m-\lceil\log_2r\rceil+1$, giving the large-sieve factor at most 5. For odd $q\le2u$, $(q/\varphi(q))^2\le2m+3$ by telescoping $(p_j/(p_j-1))^2\le(2j+1)/(2j-1)$ over its odd prime factors. The remaining tail is bounded rationally by summing inverse powers in steps of 2 via the integral test. The code also tries the A02 far-tail bound before taking the minimum. All tail arithmetic that enters the caps is exact.

**CHECKED (finite head).** The evaluator encloses contributions from 13,278 odd squarefree denominators through 32,768 and 263,369 primitive residue orbits. It evaluates the initial phase by Taylor polynomials (no trigonometric library), then rotates the lattice with explicit binary64 error allowances. For $\theta\le2.1$, the degree-34 cosine and degree-35 sine expansions have remainder $<10^{-24}$; their coefficient magnitude sum is $<9$. Standard round-to-nearest bounds give initial coordinate error $<10^{-13}$, including the angle representation. The tabulation, summation and averaging error is bounded coordinatewise by $2\times10^{-12}q$; the squared norm is then padded by $10^{-12}$. Nonnegative power sums at a modulus are rounded outwards in units $10^{-13}$, with relative allowance $10^{-10}$ and an extra full unit for scale conversion. Integer accumulation of these units is exact (below $2^{53}$). The independent exact cyclic-energy/Möbius check through 1024 verifies the enclosure at six budgets, and the carry automaton is compared against brute-force energies. At $k=10$, the head upper and tail upper are respectively 10,766,749 and 61,755,677 in units $10^{-13}$; their sum is **72,522,426** units. For a short rigorous rounding use $7.253\times10^{-6}$, not $7.25\times10^{-6}$.

**Reproduce.** Extract the [certificate bundle](certificate.zip). `python3 reproduce.py` verifies the stored outputs and prints the unconditional table; add `--check-grh` to check the earlier GRH table too. `python3 reproduce.py --recompute --engine node` regenerates each input with Python 3 and Node.js, no third-party Python packages. In a Meta CLI environment without Node, use `--engine meta` to run the same JavaScript in Jet. GMP is optional for the independent exact check; it falls back to Python integers. The package includes the raw head, tail and cross-check outputs, and the scripts that produced them.

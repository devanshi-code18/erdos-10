# Erdős #10 addendum: failure-density bounds for budgets 2–30

**CHECKED.** Evaluating the second-moment bound with separate certified local-series bounds, the first budgets below **1%, 0.1%, and 0.01%** odd failure are **10, 14, and 17**. For all integers at the same total budget, the parity reduction gives **11, 15, and 18**. These are crossings of the upper-bound formulas, not lower bounds on actual failures. The density conclusions use Dirichlet GRH and the new second-moment proof, which is undergoing independent referee review. The numerical certificate is separate from that analytic proof.

## Full table

The new odds column evaluates $f_k=(\Delta_k+4.07\rho^{2k-2})/(1+\Delta_k+4.07\rho^{2k-2})$, with $\rho=0.716344$. The prior column uses the published-in-project F1 Theorem 4 formula with its shared cap $1+\Delta_k\le1.0010979$ for $k\ge10$; no prior value is asserted below 10. The all-integer column is $(f_{k-1}+f_k)/2$, adding 1 for the even successors. New bounds are rounded **up**; each was evaluated before rounding the displayed cap.

| Budget $k$ | Certified cap on $\Delta_k$ | New: odd failure | F1 Thm. 4: odd failure (approx.) | New: all-integer failure |
|---:|---:|---:|---:|---:|
| 2 | 0.05549000000 | 68.193439% | — | — |
| 3 | 0.01359800000 | 52.045660% | — | 60.119549% |
| 4 | 0.00399200000 | 35.647585% | — | 43.846623% |
| 5 | 0.00197128707 | 22.129179% | — | 28.888382% |
| 6 | 0.00047885752 | 12.686092% | — | 17.407636% |
| 7 | 0.00013507353 | 6.928799% | — | 9.807446% |
| 8 | 0.00004513810 | 3.677387% | — | 5.303093% |
| 9 | 0.00001814271 | 1.920964% | — | 2.799175% |
| 10 | 0.00000725225 | **0.994845%** | 27.985197% | 1.457904% |
| 11 | 0.00000335881 | 0.512952% | 22.227217% | **0.753898%** |
| 12 | 0.00000177044 | 0.263885% | 17.443141% | 0.388418% |
| 13 | 0.00000104150 | 0.135600% | 13.559336% | 0.199742% |
| 14 | 0.00000067111 | **0.069643%** | 10.463763% | 0.102621% |
| 15 | 0.00000046636 | 0.035762% | 8.031639% | **0.052702%** |
| 16 | 0.00000034516 | 0.018365% | 6.141920% | 0.027063% |
| 17 | 0.00000027167 | **0.009435%** | 4.686145% | 0.013900% |
| 18 | 0.00000022132 | 0.004850% | 3.571971% | **0.007142%** |
| 19 | 0.00000018713 | 0.002496% | 2.723470% | 0.003673% |
| 20 | 0.00000016323 | 0.001288% | 2.079722% | 0.001892% |
| 21 | 0.00000014614 | 0.000667% | 1.592709% | 0.000978% |
| 22 | 0.00000013372 | 0.000349% | 1.225061% | 0.000508% |
| 23 | 0.00000012460 | 0.000185% | 0.947971% | 0.000267% |
| 24 | 0.00000011789 | 0.000100% | 0.739388% | 0.000143% |
| 25 | 0.00000011293 | 0.000057% | 0.582518% | 0.000079% |
| 26 | 0.00000010920 | 0.000035% | 0.464621% | 0.000046% |
| 27 | 0.00000010640 | 0.000023% | 0.376061% | 0.000029% |
| 28 | 0.00000010432 | 0.000017% | 0.309563% | 0.000020% |
| 29 | 0.00000010280 | 0.000014% | 0.259646% | 0.000015% |
| 30 | 0.00000010172 | 0.000012% | 0.222183% | 0.000013% |

**CHECKED (strict minimality for these formulas).** At the preceding budgets 9, 13, 16 the odds formula is respectively at least 1.919571166%, 0.135499725%, and 0.018330371%. The corresponding all-integer checks at 10, 14, 17 give at least 1.456904888%, 0.102538323%, and 0.013868699%. Positivity of the omitted local-series terms gives the lower enclosures on the formulas; both formulas decrease in $k$. The new bounds at the crossing budgets themselves are respectively no more than 0.994844207%, 0.069642217%, and 0.009434042% (odds), and 0.753897980%, 0.052701672%, and 0.007141761% (all integers).

## How the local constants were bounded

The private reproducibility archive contains the evaluator and outputs. `make_table.py` repeats the rational threshold tests and table formatting. The inputs at $k=2,3,4$ take the smaller of the computed cap and the Khalfalah–Pintz caps quoted in [Johnston–Trudgian, §3.1](https://arxiv.org/pdf/2605.17825v2).

**PROVED (denominator tail).** Write $u_q(a)=\operatorname{ord}_q(2)^{-1}\sum_{j\bmod\operatorname{ord}_q(2)}e(a2^j/q)$. Then $\Delta_k=\sum_{q>1\text{ odd, sf}}\varphi(q)^{-2}\sum_{a\bmod q}^* |u_q(a)|^{2k}$. For a dyadic bin $u<q\le2u$, let $V_b(\alpha)=b^{-1}\sum_{j=0}^{b-1}e(2^j\alpha)$ and $D_k(b)$ be the exact number of equal-sum pairs of ordered $k$-tuples of these $b$ powers. For each $q$, express $u_q(a)$ as the period-average of $V_b(2^j a/q)$ and apply Jensen. Since multiplication by 2 permutes primitive numerators, their total is bounded by the corresponding sum for $V_b$. Across the whole bin the Farey points are separated modulo 1 by at least $1/(4u^2)$. The additive large sieve applied to $V_b^k$, of degree $k2^{b-1}$ and squared coefficient norm $D_k(b)/b^{2k}$, bounds the contribution of the bin by

$$\max_{q\le2u,\,q\ {\rm odd}}(q/\varphi(q))^2\;\left(4+\frac{k2^{b-1}}{u^2}\right)\frac{D_k(b)}{b^{2k}}.$$

The first 32 bins above $32768$ use the minimum of this inequality over seven block lengths and A02's original bin bound. For the former, the prefactor is bounded by the product for the largest feasible initial odd primorial. The larger-sieve block can be about **twice** as long as the block capable of avoiding wraparound modulo each individual $q$; this is what tightens the old $k\ge10$ cap.

For the remaining bins, use a smaller moment $r\le k$ if useful. A given integer has at most $K_r=r!\operatorname{Cat}_{r-1}$ ordered representations by $r$ powers of 2. To see this, reverse the binary carries from its $w$ set bits; each generating multiset has a planar full binary forest with $w$ ordered roots and $r$ leaves. The forest count $\frac{w}{2r-w}\binom{2r-w}{r-w}$ is maximal at $w=1,2$, where it is $\operatorname{Cat}_{r-1}$. Thus $D_r(b)\le K_rb^r$. If $u=2^m$, put $b=2m-\lceil\log_2r\rceil+1$. Then $r2^{b-1}\le u^2$, and for odd $q\le2u$ the factor $(q/\varphi(q))^2\le2m+3$, because $(p_j/(p_j-1))^2\le(2j+1)/(2j-1)$ for the $j$th odd prime factor. Bound the tail by summing powers of $b^{-1}$ in steps of 2 using the decreasing-function integral test. The code also takes the minimum with A02's far-tail bound, using its $4/5$ bin weight. All tail operations are rational; exact energies are from A02's carry recurrence.

**CHECKED (finite head and cross-checks).** Enumerated 13,278 odd squarefree moduli through $32768$ and 263,369 primitive numerator orbits. `head.js` uses bounded binary64 arithmetic, not a library sine or cosine: it starts each orbit lattice with degree-35 Taylor sin/cos, then rotates to tabulate the phases. For $0\le\theta=2\pi/q\le2.1$, the alternating remainder is below $10^{-24}$ and the absolute coefficient sum is below $e^{2.1}<9$. Fewer than 70 rounded operations on each accumulated term give starting coordinate error below $10^{-13}$ (including the input angle). Recurrence error from at most $q$ rotations and one orbit mean is bounded coordinatewise by $2\cdot10^{-12}q$, allowing both the generator error and the binary64 errors in the recurrence and in summation. The squared-norm comparison pads another $10^{-12}$. Integer accumulation in units of $10^{-13}$ is exact; the per-modulus conversion uses a relative allowance $10^{-10}$ and adds/subtracts a full unit to cover evaluation and conversion roundoff. These exceed the error for at most $32768$ nonnegative terms per modulus (relative summation error $<4\cdot10^{-12}$; underflow is negligible compared with one unit). At six budgets including all crossing budgets the head enclosure through $1024$ was checked against the independent GMP exact cyclic-energy/Möbius inversion. Carry energies were checked against brute force for $2\le k\le4$ and $1\le b\le6$. All checks passed.

For audit, the entries below are exact integers in units of $10^{-13}$ from that run. The cap is the head upper plus the tail upper, before the optional literature minimum.

| $k$ | Head lower | Head upper | Tail upper |
|---:|---:|---:|---:|
| 10 | 10740075 | 10766749 | 61755677 |
| 14 | 172542 | 199147 | 6511896 |
| 17 | 14701 | 41285 | 2675330 |
| 20 | 1571 | 28142 | 1604155 |
| 25 | 39 | 26605 | 1102669 |
| 30 | 0 | 26556 | 990589 |

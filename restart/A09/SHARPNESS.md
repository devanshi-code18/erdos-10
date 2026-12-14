# A black-box sharpness theorem for the uniform 0.258 bound

This result is about what follows from selected prime-distribution estimates alone. It does not lower-bound the budget for the actual primes.

Let $\alpha_*$ be the unique number in $(0,0.275)$ with

$$0.55 H_2(\alpha_*/0.55)=0.18,$$

and set $b_*=0.225+\alpha_*=0.2579761457\ldots$. The definition is exact; the decimal is descriptive only. The sparse-interval argument in `REPORT.md` gives $F(n)\le(b_*+\varepsilon)\log_2 n+O_\varepsilon(\sqrt{\log n\log\log n})$ for each fixed $\varepsilon>0$, by the strict entropy inequality.

## Theorem (PROVED)

For each fixed $0<b<b_*$ there exists a subset $\mathcal P_b$ of the actual primes such that infinitely many $n$ have no $p\in\mathcal P_b$ with $p\le n$ and $s_2(n-p)\le b\log_2 n$, while the following prime-counting bounds remain true on replacing $\mathcal P$ by $\mathcal P_b$:

1. **Järviniemi's two disjoint interval estimates:** for $X$ large, $\theta\in\{0.45,0.5\}$ and each fixed $\nu>0$, at most $O_{\nu,b}(X^{r_\theta+\nu})$ pairwise disjoint intervals $[t,t+t^\theta]$, $t\in[X,2X]\cap\mathbb Z$, have fewer than $c_{\nu,b}t^\theta/\log X$ members, where $r_{0.45}=0.18$ and $r_{0.5}=0.07$. As in his theorem, the count may exclude the left endpoint.
2. **Any pointwise progression lower bound or asymptotic of natural size** $H/(\varphi(q)\log X)$ on intervals inside $[X/2,3X]$ with $H/q\ge X^{2b+\eta}$ for any fixed $\eta>0$, for arbitrary moduli $q$. More precisely the counts of actual primes and $\mathcal P_b$ there differ by at most $O_{b,\eta}(X^{-c}H/q)$ for some $c>0$. In particular this includes the Chen–Gupta–Li joint dyadic/Mersenne ranges, Baker–Harman–Pintz (ordinary intervals), and Alweiss–Luo's short progression lower bounds with polylogarithmic moduli. It also preserves cumulative asymptotics or lower bounds in the range $q\le X^{1-2b-\eta}$.
3. **The usual Bombieri–Vinogradov bounds**, including maximal upper endpoints, and in fact any bound of the same form on moduli up to $X^{1-H_2(b)/2-\eta}$, if known for the actual primes. This is a stability statement, not a distribution theorem for primes beyond Bombieri–Vinogradov.

This implies, in particular, that the limiting coefficient $b_*$ cannot be improved using only these input statements and combinatorics that apply to all sets satisfying them. It does not say that extra analytic information about the primes or their convolution with the binary-weight filter is ineffective.

## Proof

Take the all-ones targets $N_i=2^{L_i}-1$, where $L_i=2^i$ for integers $i\ge i_0$. Delete exactly those primes $p\le N_i$ for which $s_2(N_i-p)\le bL_i$ at any such target. Choosing $i_0$ large ensures 2 is not deleted; at the targets $N_i$ this gives failure even for weight $b\log_2 N_i<bL_i$.

Fix $X$ and consider deleted primes in $[X/2,3X]$. A deletion implies $p\ge2^{L_i-\lfloor bL_i\rfloor}-1$, by maximizing the admissible shift. Hence $\log_2(X/2)\le L_i\le(\log_2(3X+1))/(1-b)+O(1)$, so there are only $O_b(1)$ relevant anchors, by the doubling of $L_i$. Put $L=\lceil\log_2(3X+1)\rceil$. If $L_i\le L$, the ordinary difference $d=N_i-p$ lies in $[0,2^L)$ and has weight at most $bL$. If $L_i>L$, then $d=(2^{L_i-L}-1)2^L+(2^L-1-p)$; all $L_i-L$ upper bits cost one each. Thus the lower word has weight at most $bL_i-(L_i-L)\le bL$. In both cases the deleted primes are contained in $O_b(1)$ reflected translates of the low-weight set $\{0\le d<2^L:s_2(d)\le bL\}$, with the translation depending on the anchor. This structure holds throughout the whole test range $[X/2,3X]$.

For (1), partition each reflected translate into images of the dyadic blocks $[aD,(a+1)D)$ with $D=2^{\lfloor\theta L\rfloor}$. Choose a small fixed $\zeta>0$. In a block with $s_2(a)>(b-\theta/2+\zeta)L$, the deleted count is $O(D X^{-c_1})$ for some $c_1>0$, by the lower binomial tail for the low $\log_2 D$ bits. An interval of length $t^\theta$ meets only $O(1)$ blocks per anchor. If $b-\theta/2+\zeta<0$, all blocks are of the foregoing type. Otherwise there are at most

$$X^{(1-\theta)H_2((b-\theta/2+\zeta)/(1-\theta))+o(1)}$$

remaining blocks, by binomial entropy. For $\theta=0.45$ choose $\zeta$ small enough that the displayed exponent is strictly less than $0.18$, possible by the definition of $b_*$. For $\theta=0.5$, even at $b=0.258$ and $\zeta=0$ the exponent is $\tfrac12 H_2(2/125)<0.07$; this leaves room for a fixed sufficiently small $\zeta>0$. The entropy arguments here always have ratios below $1/2$. Any particular remaining block is met by only $O(1)$ members of a disjoint collection of length-$t^\theta$ intervals, since their lengths are comparable to $D$. A prime-poor interval for $\mathcal P_b$ is therefore either prime-poor for the original primes with twice the new threshold, or meets one of the remaining blocks. Pick the new threshold below half of [Järviniemi's threshold, Theorem 3.2](https://arxiv.org/pdf/2212.10965). The loss on intervals not meeting any such block is $O(X^{\theta-c_1})=o(X^\theta/\log X)$. This establishes (1).

For (2), let $m=\lfloor\log_2 q\rfloor$. Each high block of width $2^m$ in a reflected translate contains at most one candidate from a given residue class modulo $q$, because $2^m\le q$. The possible high words $A=\lfloor d/2^m\rfloor$ in the translated observation interval run over an interval of length $O(H/q+1)$; cover that interval by $O(1)$ successive aligned blocks of $2^J$ high words, where $J=\lceil\log_2(H/q+1)\rceil+2$. If $d$ is deleted then $s_2(A)\le bL$, and in each aligned high-word block the free $J$-bit suffix must have weight at most $bL$. As $J\ge(2b+\eta)\log_2 X+O(1)$, the binomial-tail loss is $O(X^{-c_2}2^J)$ uniformly. There are only $O_b(1)$ translates, so the difference is $O(X^{-c_2}H/q)$ after absorbing constants. This is negligible against $H/(\varphi(q)\log X)$. For the ordinary prime number theorem sum the pointwise estimate at $q=1$, $H\asymp X$, over dyadic intervals (or apply the global crude bound on all removed primes using $H_2(b)<1$ and $O_b(1)$ relevant anchors per dyadic interval). This proves (2).

For the cumulative version of (2), choose a fixed $\lambda<1$ close enough to 1 that $\lambda(1-2b-\eta/2)>1-2b-\eta$ (only $1-2b-\eta>0$ is of interest). On dyadic intervals of scale $Y\ge X^\lambda/2$, the lower ratio condition holds with margin $\eta/2$. Sum their geometric power losses. The remaining prefix $p\le X^\lambda$ loses at most $1+X^\lambda/q$ in any residue class. This is again a relative power saving at the natural scale $X/(\varphi(q)\log X)$.

For (3), let $E$ denote the full set of deleted primes through $X$ and $B=|E|$. The crude binomial entropy bound on each dyadic interval and a sum over dyadic scales give $B\le X^{H_2(b)+o(1)}$. With $S(c)=\sum_{v\in E}e^{2\pi i vc}$, additive orthogonality shows that the maximum unweighted loss in a class modulo $q$, with any endpoint at most $X$, is bounded by

$$B/q+q^{-1}\sum_{d\mid q,\, d>1}\sum_{a\bmod d}^{*}|S(a/d)|.$$

In fact losses are nonnegative and monotonically increase in the endpoint, so it suffices to majorize the full count. Sum this inequality over $q\le Q$. The weights of a given reduced denominator $d$ sum to at most $O(\log(2Q)/d)$. For each dyadic block $D<d\le2D$, Cauchy–Schwarz and the standard additive large sieve bound

$$\sum_{D<d\le2D}\frac1d\sum_a^*|S(a/d)|\ll \left(\sum_{D<d\le 2D}\varphi(d)/d^2\right)^{1/2}\big((X+D^2)B\big)^{1/2}\ll\sqrt{(X+D^2)B}.$$

Consequently the summed losses are $O(B\log(2Q)+\sqrt{(X+Q^2)B}\log^2(2Q))$. This is $O(X^{1-c})$ for each fixed positive margin in (3). For log-weighted prime counts multiply by $\log X$; for von Mangoldt statements simply remove the same terms at the primes and leave the prime-power terms unchanged. It remains power-saving. If the main term instead uses the prime count with no congruence, the induced difference costs at most the same order since $\sum_{q\le Q}1/\varphi(q)\ll\log(2Q)$.

## Numerical check (CHECKED)

To see $b_*<0.258$ without rounding, compare the entropy at $\alpha=0.033$ with $0.18$ by raising powers of 2 to the common integer denominator: $550^{550}>2^{180}33^{33}517^{517}$. For the half-interval check, $125^{500}<2^{70}2^{8}123^{492}$ is equivalent to $\tfrac12 H_2(2/125)<0.07$ after multiplying by the integer denominators. The supplied checker evaluates these inequalities with exact integers.

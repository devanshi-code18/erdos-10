# A02 — a divisor dispersion level above one half

**PROVED (using Bettin–Chandee's Kloosterman-fraction bound).** The Type I variance in TYPE_I.md can, for bounded divisor coefficients, be extended to support \(D=Y^{64/125}\), above the square-root cutoff. At fixed h the resulting variance is still \(O_h(Y/\log^{h-3}Y)\) when the small-prime cutoff is a sufficiently large fixed power of \(\log Y\). The essential observation is that for a nonzero difference of two shifts, Poisson summation on the CRT progression creates a **single modular inverse**. Its multiplier is at most the square of the modulus scale times \(Y^{o(1)}\); there is no need to average over the differences.

## Exact statement

Let \(Y\) be large, \(h\ge1\) fixed, \(\lambda\) the probability law of sums of \(h\) positive-even powers from exponents \(1\) to \(L\asymp\log Y\), with maximum shift \(Y/4\). Let \(z=(\log Y)^B\), \(B>1\) fixed. For a divisor \(d\), write \(d=d_0d_1\) where \(d_0\) contains all prime factors \(\le z\) with multiplicity. Let \(|a_d|\le M\) and assume \(d_0\le Y^\epsilon\) whenever \(a_d\ne0\), with any fixed \(\epsilon\le1/100\). Write
\[
 F(t)=\sum_{d\le D}a_d1_{d\mid t},\qquad F_0(t)=\sum_{d\le D}a_d 1_{d_0\mid t}/d_1,
 \quad D\le Y^{64/125}.
\]
Then for some effective absolute \(\delta>0\),
\[
 \sum_{Y\le n\le2Y}|((F-F_0)*\lambda)(n)|^2
 \ll_h M^2Y\left[L^{-h}(\log Y)^3+\frac{(\log Y)^3(\log(3z))^3}{z}+Y^{-\delta}\right].\tag{1}
\]
Convolution with \(\lambda\) is additive. The smoothing used below holds fixed independently of the weights and shifts.

## Bettin–Chandee input and the CRT error

Use the bound of Bettin–Chandee, quoted with multiplier dependence as [Wright, Thm. 1.2](https://arxiv.org/pdf/2604.25177). Apply it with numerator support length one and the actual dyadic outer supports \(a\asymp A,b\asymp B'\), not by embedding unequal supports into balanced ones. For \(u\ne0\) and \(R\asymp\max(A,B')\), its consequence is
\[
 \left|\sum_{(a,b)=1}\alpha_a\beta_b e(u\bar a/b)\right|
 \ll_\epsilon \|\alpha\|_2\|\beta\|_2\,R^{19/20+\epsilon}(1+|u|/(AB'))^{1/2}.
\tag{2}
\]
Indeed the first term in the theorem is \((AB')^{7/20}(A+B')^{1/4}\le O(R^{19/20})\), and the other term \((AB')^{3/8}(A+B')^{1/8}\) is smaller. Partial boxes are handled by restricting the two sequences within those dyadic ranges. The fixed-\(\epsilon\) constants are effective in the underlying proof.

Take a fixed nonnegative smooth \(w\) equal to 1 on \([1,2]\) and supported in \([1/2,3]\), so it suffices to bound the smoothed norm. For fixed \(s,t\) from the shift support, \(\Delta=t-s\ne0\), the full-modulus term is a sum over CRT conditions \(n\equiv s\pmod d,n\equiv t\pmod e\). Put \(g=(d,e)\); there are no terms unless \(g\mid\Delta\). Write \(d=ga,e=gb\), \((a,b)=1\). Poisson in the resulting single progression mod \(gab\) gives the term \(Y\hat w(0)/(gab)\) and the nonzero part
\[
 \frac{Y}{gab}\sum_{\ell\ne0}\hat w\left(\frac{\ell Y}{gab}\right) e\left(\frac{\ell s}{gab}+\frac{\ell(\Delta/g)\bar a}{b}\right).
\tag{3}
\]
Changing the convention for Fourier transform merely changes all signs consistently. The term arises by solving \((n-s)/(ga)\equiv(\Delta/g)\bar a\pmod b\).

Partition \(a,b\) into dyadic boxes of lengths \(A,B'\), with \(R\asymp\max(A,B')\) large enough to pad both sequences. Omit \(|\ell|>Y^\rho gAB'/Y\) up to a fixed absolute constant with \(\rho=10^{-4}\). This costs \(O(Y^{-C})\) per pair for any fixed \(C\) from rapid decay (even when the retained range is empty). For each remaining \(\ell\) put \(u=\ell\Delta/g\ne0\), and note \(|u|/(AB')\ll Y^\rho\), since \(|\ell|\ll Y^\rho gAB'/Y\) and \(|\Delta|\le Y/4\). Apply (2) to \(a_{ga},\overline{a_{gb}}\), with the dyadic \(\ell_2\) norms \(O(M\sqrt A),O(M\sqrt{B'})\). This also controls the smooth weight outside the modular-inverse phase in (3): in variables \(\log a,\log b\), its supremum plus all mixed derivatives through order (1,1) is \(O(Y/(gAB'))\), since derivatives of \(\hat w(x)e(sx/Y)\) multiplied by powers of \(x\) are bounded uniformly in \(s/Y\). Double partial summation in the fixed-width log boxes therefore costs at most that factor.

Sum over at most \(O(Y^\rho gAB'/Y)\) harmonics in the box. The resulting error is
\[
 \ll M^2Y^{3\rho/2}\sqrt{AB'}\,R^{19/20+\epsilon}
 \ll M^2Y^{3\rho/2}(D/g)^{39/20+\epsilon}.
\]
The sum over \(g\) converges after factoring out \(D^{39/20+\epsilon}\); there are \(O((\log Y)^2)\) boxes per \(g\). With \(D=Y^{64/125}\), \((64/125)(39/20)=0.9984\), leaving room for fixed \(\epsilon=10^{-4}\), the \(Y^{3\rho/2}\), and the squared log factor. Thus the entire nonzero-frequency error summed over \(d,e\) is \(O(M^2Y^{1-\delta})\), uniform in every nonzero shift difference.

## Centering and the diagonal

The other three products in the centered variance involve \(d_0\) instead of \(d\), or \(e_0\) instead of \(e\), or both. Their CRT denominators are \(\le DY^\epsilon\), so Poisson for \(w\) directly gives power savings to any order, even after summing all pairs. The zero-frequency term of the whole centered product is the covariance (2) in TYPE_I.md multiplied by \(Y\hat w(0)\). For \(\Delta\ne0\), its sum is bounded as in that proof by \(O(M^2Y(\log Y)^3(\log(3z))^3/z)\), uniformly in the shift difference.

When \(\Delta=0\) use \(|F(n-s)|\le M\tau(n-s)\) and \(\sum_{t\asymp Y}\tau(t)^2\ll Y(\log Y)^3\) (from \(\tau^2\le\tau_4\)). The sum of \(|F_0(n-s)|^2\) is \(O(M^2Y(\log Y)^3)\) as well: its zero-frequency term is bounded by \(M^2Y\sum_{d,e\le D}1/[d,e]\ll M^2Y(\log Y)^3\), since \(d_1e_1[d_0,e_0]\ge[d,e]\); the smooth errors are negligible because only head moduli occur. This bounds the diagonal in the squared norm by \(O_h(M^2YL^{-h}(\log Y)^3)\), since \(\mathbb P(S=T)=O_h(L^{-h})\). These estimates prove (1).

## Required divisor weights for the Greaves application

**PROVED weighted variant.** With the same support and head bound, suppose \(|a_d|\le\tau_3(d)\) in place of \(|a_d|\le M\). Then
\[
 \sum_{Y\le n\le2Y}|((F-F_0)*\lambda)(n)|^2
 \ll_h Y\left[L^{-h}(\log Y)^{15}+
          \frac{(\log Y)^7(\log(3z))^{23}}z+Y^{-\delta}\right].\tag{4}
\]
This is the bound used in TWO_ALMOST_PRIME.md. It also applies for larger \(z\) in DEEP_LOCAL.md whenever the smooth head divisors of the actual coefficients are \(\le Y^{1/100}\).

**Norms in Poisson.** The inequalities \(\tau_3(ga)\le\tau_3(g)\tau_3(a)\) and \(\tau_3(a)^2\le\tau_9(a)\) give dyadic norms \(O(\tau_3(g)\sqrt A(\log(2Y))^4)\) and \(O(\tau_3(g)\sqrt{B'}(\log(2Y))^4)\) in (2). Multiplicative submultiplicativity follows by splitting any weak composition of the total prime exponent into two of the prescribed marginal sizes; the squared bound follows by assigning any pair of weak compositions to a nonnegative matrix with those row and column sums (choose a fixed greedy fill). Then \(\sum_{n\le x}\tau_9(n)\ll x(1+\log x)^8\) follows by the elementary divisor hyperbola bound, or simply summing over eight factors and bounding the ninth. The factor \(\tau_3(g)^2\) after the Poisson step is summable against \(g^{-39/20-\epsilon}\), by \(\tau_9\) and its Euler product. The extra log powers fit in the fixed power margin \((64/125)(39/20)<1\). For non-retained harmonics and the three mixed CRT terms, rapid decay absorbs the finite sums of \(\tau_3(d)\tau_3(e)\), bounded by \(O(D^2(\log(2D))^4)\).

**Off-diagonal zero frequency.** In the weighted version of covariance (2) in TYPE_I.md, split \(d_1=g a,e_1=g b\) on the rough gcd \(g\), then use submultiplicativity. The two sums in \(a,b\) each cost \(\sum_{m\le Y}\tau_3(m)/m\ll(\log Y)^3\). The weighted head contribution is at most
\[
 \prod_{p\le z}\sum_{u,v\ge0}\tau_3(p^u)\tau_3(p^v)p^{-\max(u,v)}\ll(\log(3z))^{15};
\]
the linear term is \((3+3+9)/p\), and every higher-order term is \(O(p^{-2})\), since the prime-power weights grow polynomially in the exponent. For \(\Delta\ne0\), the rough gcd divisors cost at most \(O(\log Y/(z\log z))\) as before: the Euler factors at \(p\mid\Delta\), \(p>z\), are \(1+9/p+O(p^{-2})\). The complementary term from \(1/g\) in the covariance is at most \(\sum_{g>z}\tau_9(g)/g^2\ll z^{-1}(\log(3z))^8\), by partial summation. Combining these bounds gives the second summand in (4).

**Diagonal.** On the argument interval \(|F(t)|\le\sum_{d\mid t}\tau_3(d)=\tau_4(t)\). The same weak-composition matrix argument gives \(\tau_4(t)^2\le\tau_{16}(t)\), whose sum is \(O(Y(\log Y)^{15})\). For \(F_0\) use \(d_1e_1[d_0,e_0]\ge[d,e]\); hence its squared main sum is bounded by \(Y\sum_{d,e\le D}\tau_3(d)\tau_3(e)/[d,e]\). Splitting at the full gcd gives harmonic sums of \(\tau_9(g)\), \(\tau_3(a)\) and \(\tau_3(b)\) (costs \(\log^9,\log^3,\log^3\)); the negligible Poisson error is controlled as above. Finally the equal-shift probability is \(O_h(L^{-h})\). This completes (4).

## Scope

The support exponent .512 exceeds \(1/(2-0.044560)\), the numerical degree threshold of the Greaves sieve. TWO_ALMOST_PRIME.md explains how to *pool alleged exceptions* and use (4) to obtain the requisite weighted absolute error. The result is not a prime Type II estimate: its divisor coefficients are fixed along the progressions where Poisson applies, while prime Type II retains genuinely arithmetic weights on the cofactors.

# A02 — fixed-budget Type I variance, and the genuine arithmetic gap

**PROVED.** A wide class of divisor-sum terms can be approximated, at fixed budget, by an explicitly conditioned local model with power-log mean-square error. For the Type I terms in Vaughan's exact identity, the resulting centered contribution is \(O_h(Y\log^{5-h}Y)\). It is already small at the nine-long-draw budget (which leaves one unit term for even targets at total \(k=10\)). This is not a prime exceptional-set estimate: a bilinear term with two arithmetically weighted variables remains.

## 1. Divisibility model and variance

Use the normalized \(h\)-shift probability law \(\lambda\) of LOCAL_MODEL.md, with shifts nonnegative and at most \(Y/4\) and \(L\asymp\log Y\). Let \(I\) be the dyadic target interval \([Y,2Y]\), \(z=(\log Y)^B\) with fixed \(B>1\), and \(D_1\le Y^{1/2-\eta}\), \(\eta>0\). For \(d\le D_1\), factor \(d=d_0d_1\) into its part with prime factors at most \(z\) and its coprime remaining part. For weights \(w_d\) on \([3Y/4,2Y]\) of supremum norm plus total variation \(\le M\), define
\[
 F(t)=\sum_{d\le D_1}w_d(t)1_{d\mid t},\qquad F_{\le z}(t)=\sum_{d\le D_1}w_d(t)\frac{1_{d_0\mid t}}{d_1}.
\]
The fully conditioned divisor model does **not** assert independence for the small-prime factors; it only replaces the large-prime parts by their uniform divisibility probabilities. Then
\[
 \sum_{n\in I}|((F-F_{\le z})*\lambda)(n)|^2
 \ll_h YM^2\left(L^{-h}(\log Y)^3+\frac{(\log Y)^3(\log(3z))^3}{z}\right)+D_1^2 M^2.
\tag{1}
\]
All constants are effective and the estimate does not require prime distribution.

**Proof.** Expand the square and fix two shifts \(s,t\), with \(\Delta=s-t\). By the Chinese remainder theorem, the average main coefficient of the product of the two centered divisibility indicators for \(d,e\) equals
\[
 \frac{1_{(d_0,e_0)\mid\Delta}}{[d_0,e_0][d_1,e_1]}\left(1_{g\mid\Delta}-\frac1g\right),\qquad g=(d_1,e_1).
\tag{2}
\]
Indeed the small-prime restrictions give the first compatibility condition and all the density factors at small primes. The tail covariance is \(1_{g\mid\Delta}/[d_1,e_1]-1/(d_1e_1)\). The error after summing over integer n is \(O(M^2)\) per pair: each of the four CRT counts has unit progression-count error, and partial summation against \(w_d(n-s)\overline{w_e(n-t)}\) costs its supremum and variation \(O(M^2)\). Its main coefficient multiplies the integral of this weight product, bounded by \(YM^2\). Summing $O(M^2)$ over d and e gives the last term in (1). In (2), \(g=1\) gives zero identically.

On \(\Delta=0\) bound the main coefficients by \(1/[d,e]\). Their sum is \(\ll(\log Y)^3\), by decomposing \(d=g a,e=g b\) at their gcd and summing \(1/(gab)\) over unconstrained triples. The probability of this diagonal is \(O_h(L^{-h})\) by the bounded number of ordered realizations of a binary sum. This gives the first term of (1).

For \(\Delta\ne0\), expand \([d_1,e_1]=g a b\), with \(a,b\) coprime (we may omit that restriction for an upper bound). The sum of \(1/(ab)\) is \(\ll(\log Y)^2\). The small components cost at most
\[
 \sum_{d_0,e_0\ z\text{-smooth}}\frac1{[d_0,e_0]}=\prod_{p\le z}\sum_{u,v\ge0}p^{-\max(u,v)}
 =\prod_{p\le z}\frac{1+1/p}{(1-1/p)^2}\ll(\log(3z))^3.
\]
For the remaining rough gcd sum, uniformly in nonzero \(|\Delta|\le Y\),
\[
 \sum_{\substack{g>1\\P^-(g)>z}}\frac{1_{g\mid\Delta}+1/g}{g}
 \ll\frac{\log Y}{z\log z}+\frac1z.
\]
For the first summand expand the product over the large prime divisors of \(\Delta\); their reciprocal sum is \(\le\log Y/(z\log z)\), and the product minus 1 is bounded by a constant multiple of this (it tends effectively to zero). The second summand is bounded by \(\sum_{g>z}1/g^2\). Combine these bounds, harmlessly dropping the gain \(1/\log z\), to get the second term in (1). ∎

## 2. Apply to a genuine decomposition of the primes

Let \(\mu_{\le U}\) and \(\Lambda_{\le V}\) be the indicated cutoffs, and likewise for the tails. The exact convolution identity is
\[
 \Lambda=\mu_{\le U}*\log+\Lambda_{\le V}
      -\mu_{\le U}*\Lambda_{\le V}*1+\mu_{>U}*\Lambda_{>V}*1,
\]
using Dirichlet convolution for this display. This follows from \(\log=1*\Lambda\) and \(\mu*1=1_{\{1\}}\), not from any analytic approximation. Set \(U=V=Y^{1/5}\). The isolated \(\Lambda_{\le V}\) is zero on the prime argument interval. The first Type I weights are \(\mu(d)\log(t/d)\) as functions of the argument \(t\), so are \(O(\log Y)\) in supremum plus variation. The second Type I denominator is at most \(UV=Y^{2/5}\), and its coefficient is in absolute value at most \(\sum_{a\mid d}\Lambda(a)=\log d\). Thus (1), choosing \(B\) sufficiently large in terms of \(h\), bounds the centered Type I energy by \(O_h(Y\log^{5-h}Y)\).

For the prime-only sequence \(p_1(t)\) in LOCAL_MODEL.md, removing prime powers costs squared norm \(O(Y^{1/2}(\log Y)^3)\) before convolving, hence no more after convolving with a probability measure (Young's inequality). Therefore one may write
\[
 (p_1-m_z)*\lambda=(F_{\le z}+T_{\mathrm{II}}-m_z)*\lambda+\text{error},
 \qquad \|\text{error}\|_2^2\ll_h Y\log^{5-h}Y,
\]
where \(F_{\le z}\) is the explicit model of the two Type I terms and \(T_{\mathrm{II}}=\mu_{>U}*\Lambda_{>V}*1\). Here convolution with \(\lambda\) is **additive**. The centered Type I estimate supplies no sign or smallness for the remaining bilinear expression. At fixed \(h\ge\max(6,h_0)\), a positive log saving for the latter would suffice using the refactored lower-tail theorem in LOGLOG_BUDGET.md.

**DEAD END of the pure CRT extension.** Combining the two large factors in the remaining term gives \(\sum_{d>U,dm=n}\mu(d)B(m)\) with \(B(m)=\sum_{a\mid m,\ a>V}\Lambda(a)\). The weight \(B((n-s)/d)\) need not have small variation as \(n\) ranges over a progression. Also one cannot keep all denominators below \(Y^{1/2-\eta}\) merely by renaming the factors: a balanced factorization has both near \(Y^{1/2}\). The \(O(D_1^2 M^2)\) term in (1) would lose the power saving at that scale. A genuinely bilinear argument on near equal products with bounded-Hamming-weight differences is needed, rather than a stronger version of the small-divisor calculation. No bound for this ordinary-prime Type II contribution is proved here.

## 3. Why arbitrary bilinear coefficients are not enough

**PROVED obstruction.** Fix any finite \(h\). Set \(q=2^m\) with \(m=\lfloor\sqrt{\log Y}\rfloor\), and take a nonprincipal primitive Dirichlet character \(\chi\) modulo \(q\). Let \(D=[\sqrt Y,1.1\sqrt Y]\cap\mathbb Z\), and form the balanced bilinear sequence
\[
 A(n)=\sum_{d,e\in D,\,de=n}\chi(d)\chi(e)=\chi(n)\#\{d,e\in D:de=n\}.
\]
For \(s\) drawn under \(\lambda\), the probability all its exponents are at least \(m\) is \(1-O_h(m/L)=1-o(1)\). On these draws \(s\equiv0\pmod q\); hence for every odd product \(de\), \(\chi(de+s)=\chi(de)\). All \(de+s\) lie in \(I\), so the test against \(\overline\chi(n)\) gives
\[
 \sum_{n\in I} (A*\lambda)(n)\overline\chi(n)\gg Y
\]
in real part for large \(Y\): it counts all odd factorizations on good draws, and the contribution from bad draws is at most their probability times the total number of factorizations. By Cauchy–Schwarz the squared norm is \(\gg Y\), even though both coefficient sequences are bounded by 1. A constant main term has zero correlation up to endpoint error \(O(q)\), and any local approximation small in this dyadic character has the same obstruction. This does not forbid a Type II estimate with a sufficiently detailed local model and genuinely prime-specific coefficients. It rules out treating the balanced coefficients as arbitrary bounded weights and assuming the Hamming-shift averaging itself removes their fluctuations.

**Strengthening: the same obstruction can live entirely off the usual major arcs.** Set instead \(q=2^m\asymp Y^{1/10}\), take primitive \(\chi\bmod q\), and keep the same balanced products. The high-exponent event has probability \((9/10)^h+o(1)\), not necessarily bigger than one half, so replace the crude estimate of the other draws by the exact character autocorrelation
\[
 C_\chi(s)=q^{-1}\sum_{t\bmod q}\chi(t)\overline{\chi(t+s)}=q^{-1}c_q(s).
\]
The equality follows from squared primitive Gauss sums; for the dyadic modulus it is \(1/2\) if \(q\mid s\), \(-1/2\) if \(s\equiv q/2\pmod q\), and 0 otherwise. To have \(s\equiv q/2\), some exponent must lie in \([m-1-\lceil\log_2 h\rceil,m-1]\): without one, the sum of the powers below \(2^{m-1}\) is smaller than \(q/2\), and all other powers vanish modulo \(q\). This event has probability \(O_h(1/L)\). Counting \(d,e\in D\) by their residues gives, uniformly in \(s\),
\[
 \sum_{d,e\in D}\chi(de)\overline{\chi(de+s)}
 = \frac{|D|^2\varphi(q)}q C_\chi(s)+O(|D|q+q^2),
\]
because for each unit residue \(e\), multiplication by \(e\) permutes \(d\) residues; nonunits contribute zero. Consequently the pairing after averaging \(s\) is \(\gg_h Y\) in real part. Use as the test sequence \(w_1(n/Y)\chi(n)\), where \(w_1\) is a fixed smooth bump equal to 1 on \([1,3/2]\) and supported in \([1/2,3]\), hence equal to 1 on every product-plus-shift. Its Fourier mass is concentrated at width \(O(Y^{-1})\) around reduced fractions \(a/q\): expand the character, whose additive coefficients are zero except at odd \(a\), then apply Poisson. Any major arc in QUANTITATIVE.md at denominator \(r\le P=Y^{10^{-4}}\) lies at distance \(\gg1/(qr)\) from these centers, since \(q>P\) and \(qP\ll Y\). Repeated integration by parts therefore makes the test sequence's Fourier norm on the major arcs \(O(Y^{-C})\) for every fixed \(C\). Parseval, the pairing, and Cauchy–Schwarz now give
\[
 \int_{\alpha\notin\mathfrak M}|\widehat A(\alpha)|^2|U(\alpha)|^{2h}d\alpha\gg_h Y.
\]
Indeed the test has total squared norm \(O(Y)\), and the crude \(\|\widehat A U^h\|_2\ll Y\) suffices to discard the major-arc pairing. Thus a general bounded-coefficient **minor-arc weighted** Type II lemma at the required scale is false, even if all major terms are treated perfectly. One needs arithmetic structure of the coefficients.

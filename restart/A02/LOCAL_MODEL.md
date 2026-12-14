# A02 — the local model is positive for almost all targets at a fixed budget

**PROVED, using the two subgroup estimates in the prior modular-avoidance proof.** There are effective absolute \(h_0,C,c>0\) such that for every fixed even \(h\ge h_0\), all but
\[
 O_h\bigl(Y(\log\log Y)^C/\log Y\bigr)
\tag{1}
\]
odd \(n\in[Y,2Y]\) have at least \(\gg_h (\log Y)^h/(\log\log Y)^C\) distinct remainders \(n-s\ge3Y/4\) with no prime factor \(\le c\log Y\), where \(s\) is a sum of \(h\) positive-exponent powers of 2. The weighted local model defined below is bounded below by a reciprocal power of \(\log\log Y\) on the same set. Even targets cost one extra unit term. This does **not** detect an actual prime.

**Unconditional roughness upgrade.** The lower threshold for prime factors can be raised to \(Z=Y^{1/(1000\log\log Y)}\), with at most \(O_h(Y(\log\log Y)^C/\sqrt{\log Y})\) odd exceptions. See §5. In particular, almost all such targets have a remainder with at most \(O(\log\log Y)\) prime factors counted with multiplicity, at a fixed power budget.

**PROVED reduction.** At these budgets, a one-sided, shift-weighted prime-pair estimate with any fixed power-log error would give a fixed-budget logarithmic exceptional-set saving. The cross term, matched local term, and truncation of the ordinary prime-pair singular series are quantified below. The needed pair estimate is a **HYPOTHESIS**, not inferred from a sieve upper bound.

## 1. Lifting the prior modular proof from support to positive probability

Use the prior proof of uniform congruence avoidance, with the two subgroup estimates stated there: (i) for every \(A>2\), an absolute even convolution length threshold for which the maximum atom of a sum of uniform draws from arbitrary cosets of a size-\(d\) subgroup of \(\mathbb F_p^*\) is \(\le 1/p+C_A d^{-A}\); (ii) power cancellation for the dense two-prime subgroups in the two-prime step. For (ii), the balanced two-prime case is also [Bourgain–Chang's two-large-prime-factor estimate](http://archive.numdam.org/item/10.1016/j.crma.2004.08.007.pdf): each projection has size \(>(pp')^{1/210}\) when \(p\le p'\le p^{20}\), and the unbalanced case follows from the prime-field theorem on a projection kernel. These are analytic/combinatorial inputs, not assumptions on the distribution of primes among the remainders.

Let \(\mathcal F\) be any set of odd primes \(\le z\), let \(d_p=\operatorname{ord}_p(2)\), and let \(b_p\) be arbitrary forbidden residues. Under \(\mathbb P_0\), sample \(h\) independent exponents uniformly modulo the common multiple \(T=\mathrm{lcm}_{p\in\mathcal F}d_p\). Write \(A_p\) for hitting \(b_p\) with the sum. The goal here is a numerical lower bound on \(\mathbb P_0(\cap A_p^c)\), not just nonemptiness.

Use the distorted sampling of the prior proof, with its fixed cutoff \(Q\) and dense primes those with \(p<d_p^{10}\). We recall the needed parts to make the change of measure checkable. The head consists of coordinates at order-primes \(q\le Q\). For large enough fixed \(h\), its event avoiding all \(Q\)-smooth orders has uniform probability \(\ge \rho_Q/2\gg(\log Q)^{-2}\) under the uniform law; condition the head on that event. For a later largest-order-prime layer \(q>Q\), let \(f_p\) be the conditional probability of hitting \(b_p\) if one draws the \(q\)-coordinate uniformly given the lower coordinates, and let \(\gamma_q\) be the union probability for dense primes in the layer. The distorted law uses density \(1/(1-\min(\gamma_q,\delta_q))\) on good values with \(\delta_q=q^{-1/4}\), and if \(\gamma_q>\delta_q\) the remaining probability on bad values gives those values density \((\gamma_q-\delta_q)/(\gamma_q(1-\delta_q))\). Thus the density of the \(q\)-coordinate is bounded by \((1-\delta_q)^{-1}\), and the expectation of a nonnegative function of coordinate primes dividing \(d\) grows by at most \((2/\rho_Q)\Theta(d)\), with
\[
 \Theta(d)=\prod_{q\mid d,\ q>Q}(1-q^{-1/4})^{-1}.
\]
Indeed a conditional density bound survives averaging over the unobserved lower coordinates; iterate on the coordinate primes on which the function depends.

For clarity, the cited leak bounds are as follows. For dense primes in a common layer, the subgroup estimates give uniformly under the original history \(\mathbb E_0 f_p\ll1/p\), \(\mathbb E_0 f_p^2\ll (1/p)(1/p+q^{-4})\), and \(\mathbb E_0 f_pf_{p'}\ll1/(pp')\) for distinct primes, as in the prior proof. Thus under the distorted law \(\mathbb P_*\), \(\mathbb E_*\gamma_q^2\ll \rho_Q^{-1}(W_q^2+q^{-4}W_q)\), where \(W_q=\sum_{p\,\mathrm{dense},\,P^+(d_p)=q}\Theta(d_p)/p\ll (\log q)^3/q\). The latter follows by grouping \(d=q^a u\), \(P^+(u)<q\), using \(\sum_{p:d_p=d}1/p\le(1+\log d)/d\) and the convergent correction in \(\prod_{\ell<q}(1-1/\ell)^{-1}(1+O(\ell^{-5/4}))\). The conditional probability of a bad draw is at most \(\gamma_q^2/(\delta_q(1-\delta_q))\). Summing gives a total dense leak tending to zero as \(Q\to\infty\). For a sparse prime in a late layer the full-order atom bound and domination give \(\mathbb P_*(A_p)\ll \rho_Q^{-1}\Theta(d_p)d_p^{-4}\); sum over orders \(d>Q\) using \(\Theta(d)\le d\) and at most \(d\) primes per order. These sparse leaks also tend to zero. Choose fixed \(Q\) with total leaks \(<1/4\), and then fix the head budget threshold. All subgroup/moment requirements hold for larger even \(h\). In particular \(\mathbb P_*(\cap A_p^c)\ge3/4\), uniformly in \(\mathcal F,b_p\).

**New likelihood bound.** On every outcome having positive distorted probability, the logarithm of the density relative to \(\mathbb P_0\) is at most
\[
  \log(2/\rho_Q)+2\sum_{q>Q}\gamma_q.
\tag{2}
\]
For a good draw use the density formula and \(\delta_q\le1/2\); the density on a bad draw is no larger. For each dense \(p\), the marginal bound and \(\mathbb E_0 f_p\ll 1/p\) imply \(\mathbb E_* f_p\ll_Q \Theta(d_p)/p\). Hence
\[
 \mathbb E_*\sum_q\gamma_q\ll_Q\sum_{p\le z}\frac{\Theta(d_p)}p\ll_Q\log\log(3z).
\tag{3}
\]
To see the last inequality, \(d_p\mid p-1\), so \(\Theta(d_p)\le\Theta(p-1)\). Expand \(\Theta(n)=\sum_{m\mid n}a(m)\) with nonnegative squarefree multiplicative coefficients, \(a(\ell)=0\) for \(\ell\le Q\) and \(a(\ell)\ll\ell^{-1/4}\) otherwise. For \(m\ge2\),
\[
 \sum_{p\le z,\ p\equiv1\bmod m}\frac1p
 \ll \frac{\log\log(3z)+\log(2m)}{\varphi(m)}.
\]
Up to \(m^2\) use the arithmetic progression of all integers; above \(m^2\) use effective Brun–Titchmarsh and partial summation. For \(m=1\) use Mertens. Both sums \(\sum_m a(m)/\varphi(m)\) and \(\sum_m a(m)\log(2m)/\varphi(m)\) converge effectively by Euler products and \(\sum_{d\ge2}(\log d)d^{-5/4}<\infty\).

By Markov, with distorted probability at least \(3/4\), the right-hand side of (2) is at most \(C_0\log\log(3z)\) for an effective absolute \(C_0\). Intersect with the \(3/4\) success event and undo the change of measure. Uniformly in the forbidden residues,
\[
 \boxed{\mathbb P_0(\cap A_p^c)\gg(\log(3z))^{-C_0}.}\tag{4}
\]
The gain over a bound on the worst-case likelihood is essential: the worst-case product of the coordinate density bounds is far larger.

## 2. Simultaneous period versus individual periods

Set \(z=c\log Y\), \(W=\prod_{3\le p\le z}p\), with effective \(c>0\) small enough that \(2W\le Y^{1/4}\), using Chebyshev. For fixed \(h\) put \(L=\lfloor\log_2(Y/(4h))\rfloor\); sample each of the \(h\) exponents independently and uniformly from \([1,L]\). Let \(\lambda\) be the distribution of the ordered sum \(s\) of powers. Put
\[
 m_z(t)=2\frac{W}{\varphi(W)}1_{t\ \mathrm{odd},\ (t,W)=1},
 \qquad M(n)=\mathbb E_{s\sim\lambda}m_z(n-s).
\]
For odd \(n\), let \(M_\infty(n)\) be the same normalized quantity with each exponent drawn uniformly modulo \(\operatorname{ord}_W(2)\). For odd \(n\), (4) gives the uniform lower bound \(M_\infty(n)\gg (\log(3z))^{-C_0}\). This exact-period sampling is *not* available with bounded exponents; transfer it in mean square instead.

On \(\mathbb Z/W\mathbb Z\), the normalized coprime weight \((W/\varphi(W))1_{(n,W)=1}\) has Fourier coefficient \(\mu(q)/\varphi(q)\) at each reduced frequency \(a/q\), \(q\mid W\), by the Ramanujan sum (\(W\) is squarefree). Put
\[
 U_L(a/q)=L^{-1}\sum_{j\le L}e(a2^j/q),\qquad U_\infty(a/q)=d_q^{-1}\sum_{j\le d_q}e(a2^j/q),\quad d_q=\operatorname{ord}_q(2).
\]
If \(L=b d_q+r\), \(0\le r<d_q\), the single-draw distribution on the \(d_q\) distinct residues visits \(r\) of them \(b+1\) times and the rest \(b\) times. Consequently, by discrete Parseval,
\[
 \frac1q\sum_{a\bmod q}|U_L(a/q)-U_\infty(a/q)|^2
 =\frac{r(d_q-r)}{L^2d_q}\le L^{-1}.\tag{5}
\]
It remains true when \(d_q>L\): then \(r=L\). Using \(|u^h-v^h|\le h|u-v|\) on the unit disk, Parseval on \(\mathbb Z/W\mathbb Z\) gives
\[
 \frac1W\sum_{n\bmod W}\big|M(n)-M_\infty(n)\big|^2
 \ll \frac{h^2}{L}\sum_{q\mid W}\frac{q}{\varphi(q)^2}\ll \frac{h^2\log(3z)}{L}.
\tag{6}
\]
Here both \(M,M_\infty\) are evaluated as their odd-target formulas on each residue modulo \(W\). The last Euler product is \(\prod_{3\le p\le z}(1+p/(p-1)^2)\ll\log(3z)\) by effective Mertens. To sum over odd integers in \([Y,2Y]\), each residue can occur at most \(Y/W+2\) times, so the total normalized loss is \(O(Yh^2\log(3z)/L)\). Chebyshev applied at half the lower bound from (4) proves (1), with \(C\) enlarged.

For the distinct remainder count, each sum has at most \(O_h(1)\) ordered representations: start from its binary expansion, reverse at most \(h-1\) carrying moves, each choosing one of at most \(h\) summands, and finally order at most \(h\) terms. For a good target, the number of ordered sifts is \(L^h M(n)/(2W/\varphi(W))\gg_h L^h/(\log(3z))^{C_0+1}\). Divide by the multiplicity bound to get the stated number of distinct values.

## 3. The centered moment: what can be done unconditionally

Write \(I=[Y,2Y]\cap\mathbb Z\) (endpoint rounding adds \(O(1)\)), \(p_1(t)=1_{t\ \mathrm{prime}}\log t\), \(R(n)=\mathbb E_{s\sim\lambda}p_1(n-s)\). The length of the interval of prime arguments is \(Y+O(1)\), contained in \([3Y/4,2Y]\). Let \(S,T\) be independent with law \(\lambda\), \(D=S-T\) (always even), and define
\[
 \mathfrak S_z(D)=2\prod_{3\le p\le z}
 \frac{1-\nu_p(D)/p}{(1-1/p)^2},\qquad \nu_p(D)=\begin{cases}1&p\mid D,\\2&p\nmid D.\end{cases}
\]
Allow \(D=0\) in this finite product. For \(D\ne0\), let \(\mathfrak S(D)\) be the convergent infinite product. Effective periodic counting modulo \(2W\) gives
\[
 \sum_{n\in I} M(n)^2=Y\,\mathbb E\mathfrak S_z(D)+O(W(\log z)^2).
\tag{7}
\]
Each local factor counts the two residue exclusions, the factor 2 accounts for odd prime arguments, and the tail of one period is bounded by \(O(W(\log z)^2)\).

**Effective cross term.** Uniformly in \(s,t\) from the shift family, and thus after averaging,
\[
 \sum_{n\in I}R(n)M(n)=Y\,\mathbb E\mathfrak S_z(D)+O(Y/\log Y).
\tag{8}
\]
Here are details to avoid relying on the ineffective form of Bombieri–Vinogradov. For fixed shifts the cross term is \(2(W/\varphi(W))\sum_{q\mid W}\mu(q)\sum_{p\in I-s,\,p\equiv-D\bmod q}\log p\). If \((D,q)>1\), the inner sum is empty since \(p>q\). Split the primitive characters in the remaining classes at \(D_0=(\log Y)^B\), for a sufficiently large fixed effective \(B\).

- For conductors \(d>D_0\), expand induced characters at \(q\) to primitive conductor \(d\) and use \(\sum_{m\le Q'}1/\varphi(dm)\ll(\log(2Q'))/\varphi(d)\), with \(Q'=Y^{1/4}\). By the effective Vaughan mean-value inequality ([Akbary–Hambrook, Thm. 1.2](https://arxiv.org/pdf/1309.2730)), for \(V\le Q'\) the sum of maximal absolute primitive character sums over \(d\le V\), weighted by \(d/\varphi(d)\), is
\[
 \ll\bigl(Y+Y^{1/2}V^2+Y^{2/3}V^{3/2}+Y^{5/6}V\bigr)(\log Y)^5.
\]
Apply it dyadically from \(D_0\), dividing each block by its lower endpoint to pass from \(d/\varphi(d)\) to \(1/\varphi(d)\). This gives \(\ll (Y/D_0+Y^{3/4}+Y^{19/24}+Y^{5/6})(\log Y)^7\) after summing the imprimitive lifts. Replacing Mangoldt sums by prime-only sums and removing prime powers at non-coprime arguments costs \(\ll Q'Y^{1/2}(\log Y)^2\) in aggregate. All these errors absorb the prefactor \(O(\log z)\).
- For \(d\le D_0\), apply the truncated explicit formula on the interval \(I-s\) with height \(T_0=e^{\sqrt{\log Y}}\). The constant term cancels in the difference of its endpoint formulas. The ordinary effective zero-free region gives \(1-\Re\rho\gg1/\sqrt{\log Y}\) in this box, except potentially real zeros of real nonprincipal characters. On \(\Re\rho\ge1/2\), use \(1/|\rho|\ll 1/(1+|\Im\rho|)\) and the effective unit-height zero count to bound their total by \(Y\exp(-c_1\sqrt{\log Y})(\log Y)^{O(1)}\) per character. On \(\Re\rho<1/2\) do not bound \(1/\rho\): use \((b^\rho-a^\rho)/\rho=\int_a^b x^{\rho-1}dx\) and the full zero count to get \(O(Y^{1/2}T_0\log Y)\). Truncation errors and polylogarithmically many small conductors do not change the claimed savings. One principal term remains, namely the progression interval length divided by \(\varphi(q)\). Its sum over \(q\mid W\) with \((D,q)=1\) equals \(Y\mathfrak S_z(D)+O((\log z)^2)\) after the prefactor, by expanding the local factors.
- For the potentially exceptional real zeros, each one of conductor \(r\) and real part \(\beta\) contributes to the cross term at most \(\ll Y e^{-u_\beta}(\log(3z))^2/\varphi(r)\), \(u_\beta=(1-\beta)\log Y\), and only when \(r\mid W\). For this bound sum \(1/\varphi(rm)\) over \(m\mid W/r\), and multiply by \(2W/\varphi(W)\). The logarithmic factor comes from two Mertens products. Log-free density at \(Q=\lceil 2T_0\rceil\) bounds \(\sum_{u_\beta\ge U}e^{-u_\beta}\ll e^{-U/2}\), exactly as in QUANTITATIVE.md, since \(D_0<T_0\) and the density exponent times \(\log Q\) is \(o(\log Y)\). For \(r\le(\log Y)^{3/2}\), the effective real-zero gap gives \(u_\beta\gg(\log Y)^{1/4}/(\log\log Y)^2\), which absorbs the logarithms. For larger \(r\), use \(\varphi(r)\gg r^{3/4}\); then \((\log z)^2/\varphi(r)\ll1/\log Y\). Sum over the zeros. This proves (8) without excluding a prime from \(W\) or invoking Siegel–Walfisz ineffectively.

**Effective singular-series truncation.**
\[
 \mathbb E\left[1_{D\ne0}|\mathfrak S(D)-\mathfrak S_z(D)|\right]\ll(\log Y)^{-1/2}.\tag{9}
\]
Indeed \(\mathfrak S_z(D)\ll\log z\), and for \(D\ne0\) the logarithm of the tail product is \(O(1/z+\sum_{p>z,p\mid D}1/p)\). The latter sum is uniformly \(O(\log Y/(z\log z))=O(1/\log z)\) by \(|D|\le Y/4\), so passage from log to difference costs a bounded factor. Conditional on all but one exponent, \(\mathbb P(p\mid D)\le 1/d_p+1/L\). For a dyadic prime band \((V,2V]\), the contribution of \(d_p\le\sqrt V\) to \(\sum1/(p d_p)\) is \(O(V^{-1/2}/\log V)\): for each order \(d\le\sqrt V\), at most \(O(d/\log V)\) primes in the band can divide \(2^d-1\). The complementary orders give the same bound by Chebyshev. Sum the bands with \(V\ge z/2\), and use \(\sum_{p\le Y}1/p\ll\log\log Y\) for the \(1/L\) term. The result after multiplying by \(\log z\) is (9).

## 4. Exact missing prime input

For a fixed \(h\ge h_0\), the single sufficient hypothesis is the genuinely prime-specific bound, for some fixed \(b>0\),
\[
 \mathbb E_{S,T}\left[1_{D\ne0}\sum_{n\in I}p_1(n-S)p_1(n-T)\right]
 \le Y\mathbb E_{S,T}\left[1_{D\ne0}\mathfrak S(D)\right]+O_h(Y/\log^b Y).
\tag{H}
\]
There is no need for a *lower* Hardy–Littlewood prime-pair bound in (H), and no need for a uniform asymptotic for individual sparse shifts. But the coefficient in front of the weighted singular series is 1: replacing it by any fixed larger factor leaves a non-decaying error.

The prime diagonal contributes \(O_h(Y\log Y/L^h)\) by Chebyshev and the bounded multiplicity from §2. Combine (H) with (7)–(9) in \(\sum_{n\in I}(R(n)-M(n))^2\): this gives \(O_h(Y/\log^{\min(b,1/2)}Y)\). (The subtraction of the nonnegative local diagonal may simply be dropped.) On the good odd targets from (1), the local mean is \(\gg(\log\log Y)^{-C}\), while a prime exception has \(R(n)=0\). Thus for any fixed \(0<b'<\min(b,1/2)\), (H) gives \(E_{h+1}(X)\ll_{h,b'} X/\log^{b'}X\) after the parity and dyadic reductions. All reductions are effective if the constant in (H) is effective. The model positivity step is only established here at large \(h\), not at \(h=3,4,9\). The masking countermodel shows why (H) cannot simply be replaced by conventional major-arc, progression, or individual exponential-sum estimates.

## 5. Raising the roughness scale with an elementary pair sieve

**PROVED.** Set \(Z=Y^{1/(1000\log\log Y)}\), retain the same \(h,L,\lambda\), and define \(m_Z,M_Z,\mathfrak S_Z\) by using all odd primes through \(Z\) in the corresponding definitions. Then
\[
 \sum_{n\in I}(M_Z(n)-M(n))^2\ll_h Y/\sqrt{\log Y}.\tag{10}
\]
This upgrade uses no prime-pair estimate. The squared moment for \(M_Z\), and the cross moment for \(M_ZM\), involve **integers avoiding divisors**, not two primes. A direct truncated inclusion-exclusion evaluates both.

For two fixed shifts \(s,t\), keep odd \(n\in I\). Above the lesser of the two sieve cutoffs, at most one residue is forbidden at each prime; below it at most two are. Write \(g(p)=\nu(p)/p\), \(0\le\nu(p)\le2\), for the corresponding local probability. For any squarefree divisor \(d\) of the odd primorial through \(Z\), the simultaneous forbidden conditions count \(Y\nu(d)/(2d)+O(\nu(d))\) odd \(n\in I\), where \(\nu(d)=\prod_{p\mid d}\nu(p)\). This holds uniformly in the shifts by the Chinese remainder theorem. Use upper and lower Bonferroni sums of consecutive degrees around \(100\log\log Y\). Every divisor in either sum satisfies \(d\le Z^{101\log\log Y}\le Y^{1/8}\) for sufficiently large \(Y\). The total progression-count error is \(O(\sum_{d\le Y^{1/8}}2^{\omega(d)})=O(Y^{1/8}\log Y)\), since \(2^{\omega(d)}\le\tau(d)\). In the independent Bernoulli model of probabilities \(g(p)\), the analogous Bonferroni gap is at most \((\sum g(p))^r/r!\) where \(r\ge99\log\log Y\). Effective Mertens gives \(\sum g(p)\le3\log\log Y\) for large \(Y\); thus the gap is \(O((\log Y)^{-10})\) using \(r!\ge(r/e)^r\). After multiplication by the normalization factors \(O((\log Y)^2)\), the errors are \(O(Y/\log^2Y)\), with effective absolute constants independent of \(s,t\).

If both copies use cutoff \(Z\), the resulting product after normalization is \(\mathfrak S_Z(D)\). If one uses \(Z\) and the other \(z\), then at each \(z<p\le Z\) the one-restriction factor \((1-1/p)\) cancels its one normalization factor \((1-1/p)^{-1}\). The product is exactly \(\mathfrak S_z(D)\), including when \(D=0\). Combining with (7), the squared difference is \(Y\mathbb E[\mathfrak S_Z(D)-\mathfrak S_z(D)] +O(Y/\log^2Y)\). For \(D\ne0\) the proof of (9) applies also to the truncated upper endpoint \(Z\) (bound the absolute logarithm of the tail by the same absolute sum). For \(D=0\), use \(\mathfrak S_Z(0)\ll\log Z\) and \(\mathbb P(D=0)\ll_h L^{-h}\). This proves (10).

Off \(O_h(Y(\log\log Y)^C/\sqrt{\log Y})\) odd targets, (1) and (10) give \(M_Z(n)\gg (\log\log Y)^{-C}\), after adjusting \(C\). The ordered representations leaving a \(Z\)-rough remainder number at least \(\gg_h L^h/(\log Z(\log\log Y)^C)\), and there are \(O_h(1)\) orders per distinct shift as above. Such a remainder lies in \([3Y/4,2Y]\); every prime factor exceeds \(Z\), so the number of prime factors counted with multiplicity is at most \(\log(2Y)/\log Z=O(\log\log Y)\). The implied budget is fixed, unlike this last almost-primality parameter. The logarithmic size of the cutoff avoids the sieve parity barrier; do not extrapolate the elementary sieve's error to \(Z=Y^\delta\) at fixed \(\delta>0\).

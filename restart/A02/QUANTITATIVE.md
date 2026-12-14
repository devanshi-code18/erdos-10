# A02 — an effective quantitative Gallagher bound

**PROVED (using standard effective prime-distribution theorems).** Put \(E_k(X)=\#\{1\le n\le X:n\notin\mathbb P+B_k\}\), where \(B_k\) consists of sums of at most \(k\) nonnegative powers of two. There are effectively computable absolute \(c,C>0\) such that, for \(X\) sufficiently large effectively and \(3\le k\le\log X\),

\[
 E_k(X)\le C X\exp\left(-c\sqrt{\frac{k}{\log(k+2)}}\right).\tag{1}
\]

Consequently \(\limsup_{X\to\infty}E_k(X)/X\ll \exp(-c\sqrt{k/\log(k+2)})\), and for **every fixed \(A>0\)**, \(E_k(X)\ll_A X/(\log X)^A\) effectively when \(k\ge C_A(\log\log X)^2\log(2+\log\log X)\). The budget in this last assertion **grows**. Neither density zero for one fixed budget nor an \(X\)-saving at \(k=4,5,10\) follows. No claim of optimality or priority for (1).

## 1. Inputs and reduction

Notation: \(e(t)=e^{2\pi it}\), all unmarked logarithms natural. An implied constant depending on \(\epsilon\) is permitted. Use the following classical effective inputs:

1. **Vaughan's prime-sum bound:** for a reduced \(a/q\), \(|\alpha-a/q|\le q^{-2}\), the sum \(\sum_{n\le y}\Lambda(n)e(n\alpha)\) is \(\ll (y/\sqrt q+y^{4/5}+\sqrt{yq})\log^4(2y)\) for \(q\le y\). For \(q>y\) the trivial bound suffices with the same right-hand side. See Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Theorem 3.1.
2. **Two-dimensional Selberg upper-bound sieve:** for \(0<|d|\le 3X\), the number of simultaneous primes \(p,p+d\) in \([1,3X]\) is \(\ll X(\log X)^{-2}\prod_{p_0\mid d}(1+2/p_0)\), uniformly and effectively. The local factor \((p_0-1)/(p_0-2)\) for odd \(p_0\) is bounded by \(1+2/p_0\) for \(p_0\ge 5\); absorb the factor at 3 into the constant. See Halberstam–Richert, *Sieve Methods*, ch. 5, or Heath-Brown–Puchta, [§6](https://arxiv.org/pdf/math/0201299). Also use elementary Chebyshev and the effective Mertens product bound.
3. **Truncated explicit formula:** for primitive \(\chi\) of conductor \(r\), use \(\psi(t,\chi)=1_{r=1}t-\sum_{|\Im\rho|\le T} t^\rho/\rho + B_\chi+O(XT^{-1}\log^2(rX))\) at \(t\asymp X\), \(2\le T\le X\). The coefficient \(B_\chi\) is constant in \(t\) and need not be bounded. The elementary trivial-zero/log terms on this range fit the error. If a good height in \([T,T+1]\) is used, move it to \(T\) using the local zero count \(O(\log(r(T+3)))\); the extra terms fit the error. Integer endpoint conventions cost at most \(O(\log X)\); extending an integer version to real \(t\) changes the truncated sum by \(O(T\log(rT))\), harmless below where \(T^2\le X\). See [Kedlaya, Lemma 11.1](https://kskedlaya.org/ant/chapter-11.html) and the ordinary zeta explicit formula for \(r=1\).
4. **Log-free zero density, zero-free region and real zero gap:** for primitive conductors and heights both at most \(Q\), the number of nontrivial zeros with real part \(>\sigma\) is at most \(1088(10^{421}Q^{99})^{1-\sigma}\) ([Thorner–Zaman, Thm. 1.1](https://arxiv.org/abs/2208.11123); any effective absolute exponent suffices). The classical effective zero-free region gives \(1-\Re\rho\gg 1/\log(r(|\Im\rho|+3))\) unless \(\chi\) is real nonprincipal and \(\rho\) real. Such a real zero satisfies \(1-\rho\gg r^{-1/2}\log^{-2}(2r)\) effectively (class number formula; e.g. [Bordignon, §1](https://arxiv.org/html/1809.05226), citing Bennett–Martin–O'Bryant–Rechnitzer, Prop. 1.11). No use of Siegel's ineffective bound. A primitive real character has conductor \(2^s d\) with \(s\le 3\), \(d\) odd squarefree; this follows from real characters being trivial on squares, or the fundamental discriminant description.

For the dyadic block \([Y,2Y]\) and an odd-target budget \(h\ge2\), take \(L=\lfloor\log_2(Y/(4h))\rfloor\), \(U=L^{-1}\sum_{j=1}^L e(2^j\alpha)\). We work uniformly with \(h\le 3\log Y\). Choose a fixed smooth \(0\le w\le1\) supported in \([1/2,3]\) and equal to 1 on \([3/4,2]\). Write

\[
 S(\alpha)=\sum_p w(p/Y)\log p\,e(p\alpha),\qquad S_0(\alpha)=2\sum_{m\ \mathrm{odd}}w(m/Y)e(m\alpha).
\]

For every odd \(n\in[Y,2Y]\), the \(n\)-th Fourier coefficient of \(S_0U^h\) is exactly 2: all ordered sums of \(h\) shifts stay at most \(Y/4\), and all shifted arguments are odd in \([3Y/4,2Y]\). If \(n\notin\mathbb P+B_h\), the coefficient of \(SU^h\) is zero. Consequently four times the number of such odd \(n\) is bounded by

\[
 \mathcal V=\int_{\mathbb R/\mathbb Z}|S-S_0|^2|U|^{2h}.\tag{2}
\]

A standard Romanoff bound, with an effective absolute constant, is
\[
 \int |S U|^2\ll Y.\tag{3}
\]
Indeed, the diagonal contributes \(\ll Y\log Y/L\). Off diagonal the two-prime sieve bounds it by \(O(Y/L)\sum_{1\le j<L}\prod_{p\mid 2^j-1}(1+2/p)\). For odd squarefree \(d\) put \(f(d)=2^{\omega(d)}/d\), \(t_d=\operatorname{ord}_d(2)\) (\(t_1=1\)). The last average is bounded by \(\sum_d f(d)/t_d\). For each \(z\ge2\), the sum of \(f(d)\) over \(t_d\le z\) is at most \(\prod_{p\mid M_z}(1+2/p)\), \(M_z=\prod_{j\le z}(2^j-1)\). Split its primes at \(z^3\): Mertens bounds the product up to \(z^3\) by \(O((1+\log z)^2)\); the rest have reciprocal sum \(O(z^2/z^3)\) since \(\log M_z=O(z^2)\). Dyadic summation proves convergence effectively. Also \(\int |S_0 U|^2\le\int|S_0|^2\ll Y\).

## 2. Large values on the circle and on rational grids

Let \(\theta\le 10^{-4}\), \(P=Y^\theta\), \(T=Y^{4\theta}\), and let \(\mathfrak M\) consist of disjoint arcs \(\alpha=a/q+\beta\), reduced \(a/q\), \(q\le P\), \(|\beta|\le 2P/(qY)\). Define \(\mathcal H=\{|U|\ge1-\eta\}\) with \(\eta=b\theta/\log(2/\theta)\), where \(b>0\) is a sufficiently small absolute constant. In this range \(\theta\gg(\log Y)^{-1/2}\), so \(L^{-2}\ll\eta\) effectively. We prove

\[
 |\mathcal H|\ll hY^{-1+\theta/8},\qquad
 \frac{1}{q}\#\{a\bmod q:a/q+\beta\in\mathcal H\}\ll d^{-1+\theta/8},\quad d=q/2^{v_2(q)}.\tag{4}
\]

**Transition count.** For \(z_j=e(2^j\alpha)\) and \(u=U/|U|\), \(L^{-1}\sum|z_j-u|^2\le2\eta\). Since \(z_{j+1}=z_j^2\), \(|u^2-u|\le2\sqrt{2\eta}+\eta+2/L\). Thus \(\sum |z_j-1|^2\le C(\eta L+L^{-1})\), with for example \(C=100\). Whenever the two leading binary digits of \(\{2^j\alpha\}\) differ, \(|z_j-1|^2\ge2\). The total number of transitions in the corresponding block of \(L+1\) bits is at most \(C(\eta L+L^{-1})\). Use terminating binary expansions at endpoints. This argument works for any consecutive block length, with the corresponding mean modulus in place of \(|U|\).

**Continuous.** When \(L^{-2}\le\eta\), at most \(2C\eta L\) transitions are possible. Among the \(2^{L+1}\) equally sized cylinders (the ignored initial binary digit does not change probabilities), the proportion is \(\le 2^{-L}\sum_{i\le2C\eta L}\binom Li\le 2^{-L}2^{L H_2(2C\eta)}\). Here \(H_2(t)=-t\log_2t-(1-t)\log_2(1-t)\); the binomial inequality follows by weighting by \((t/(1-t))^i\). Choose \(b\) so that \(H_2(16C\eta)\le\theta/8\) for \(0<\theta\le 10^{-4}\), possible effectively from \(H_2(t)\ll t\log(2/t)\). Now \(2^{-L}\ll h/Y\) and \(2^L\le Y\).

**Rational grid.** For \(d>1\), let \(B=\lfloor\log_2 d\rfloor\). Partition the transition indices from \(\max(1,v_2(q))\) through \(L\) into disjoint full blocks of length \(B\); their total length is \(\ge L/2\) since \(q\le P\). At least half the blocks have \(\le 8C\eta B\) transitions if \(\alpha\in\mathcal H\). At each block start \(j_0\), \(\{2^{j_0}(a/q+\beta)\}\), for complete \(a\bmod q\), runs over a translated uniform \(d\)-grid, each point \(q/d\) times. Each cylinder of \(B+1\) bits has length \(2^{-B-1}<1/d\) for odd \(d>1\); even allowing an extra endpoint costs at most two points. There are at most \(2\cdot2^{BH_2(8C\eta)}\) cylinders with that few transitions. Averaging over blocks and using the at-least-half conclusion proves (4); \(d=1\) is trivial. The bound is uniform in real \(\beta\). It uses neither a large sieve for a special modulus family nor any estimate for the order of 2.

**Principal gap.** On a major arc with squarefree \(q>2\), the portion in \(\mathcal H\) is empty whenever \(\log q\le b_1/\eta\), for an effective absolute \(b_1>0\). To see this, take the prefix of \(U\) of length \(L'=\lfloor(1-2\theta)\log_2Y\rfloor\) or \(L\), whichever is smaller. It has \(L'\ge L/2\). At the rational center, for \(j\ge1\) the reduced denominator of \(2^j a/q\) is the odd \(d=q/\gcd(q,2)>1\). Such an orbit has no run of \(J=\lceil\log_2 d\rceil+1\) identical bits, since its distance from either integer endpoint is at least \(1/d>2^{-J}\). This gives \(\gg L'/J\) transitions when \(\log q\le b_1/\eta\ll L'\). The transition count in reverse bounds the prefix mean modulus by \(1-c/(1+\log q)\). Perturbing each term by \(\beta\) changes the prefix mean by \(O(Y^{-\theta})\). The remaining terms have modulus 1, so the full mean still has a gap \(\gg 1/(1+\log q)\). The perturbation is absorbed uniformly and \(b_1\) may be decreased to make the gap \(>\eta\), as claimed.

## 3. Evaluating the variance

On \(\mathcal H^c\), (3) bounds (2) by \(\ll Y(1-\eta)^{2h-2}\). On \(\mathcal H\setminus\mathfrak M\), Dirichlet approximation with bound \(\lfloor Y/P\rfloor\) and the definition of \(\mathfrak M\) give \(P<q\le Y/P\), \(|\alpha-a/q|\le1/q^2\). Vaughan's bound and partial summation yield \(|S|\ll YP^{-1/2}\log^4 Y\) (the omitted prime powers cost \(O(Y^{1/2}\log^2Y)\)). Poisson summation applied to \(w\) gives the same bound for \(S_0\), which is negligible off the arcs around 0 and 1/2. By (4), the integral on this part is \(\ll Yh\log^8 Y\,Y^{-7\theta/8}\).

For \(\mathcal H\cap\mathfrak M\), define \(I(\beta)=\int w(t/Y)e(\beta t)\,dt\) and \(F_\rho(\beta)=\int w(t/Y)t^{\rho-1}e(\beta t)\,dt\), over positive real \(t\). Write \(\tau_q(\overline{\chi_q})=\sum_{a\bmod q}\overline{\chi_q}(a)e(a/q)\), where \(\chi_q\) is the character mod \(q\) induced by \(\chi\) of conductor \(r\mid q\). Character orthogonality followed by input 3 and partial summation gives, uniformly on the arc,

\[
 S(a/q+\beta)=\frac{\mu(q)}{\varphi(q)}I(\beta)
 -\sum_{\substack{r\mid q,\ \chi\bmod r\ \mathrm{primitive}\\\rho\ \mathrm{zero\ of}\ L(s,\chi),\ |\Im\rho|\le T,\ \Re\rho\ge1-10\theta}}
 \frac{\chi_q(a)\tau_q(\overline{\chi_q})}{\varphi(q)}F_\rho(\beta)
 +O(Y^{1-5\theta/2}\log^C Y).\tag{5}
\]

Details of the error: the constant in input 3 integrates to zero against the derivative of \(w(t/Y)e(\beta t)\). The explicit-formula error per character is \(O((Y/T)(1+Y|\beta|)\log^2Y)=O(Y^{1-3\theta}\log^2Y)\). Imprimitive corrections and prime powers cost \(O(Y^{1/2}\log^2Y)\) per character. A zero omitted below \(1-10\theta\) contributes \(O(Y^{1-10\theta})\) by absolute integration; there are \(O(T\log(r(T+3)))\) per character. The sum of absolute Gauss coefficients divided by \(\varphi(q)\) is \(\le\sqrt{\varphi(q)}\), by character orthogonality and Cauchy–Schwarz. Since \(q\le P\), these errors give (5). Even using the whole major arcs, of measure \(O(P^2/Y)\), their squared contribution is \(\ll Y^{1-3\theta}\log^C Y\). All assertions here hold for an effective smooth bump with computable derivative norms. By Poisson, the principal term equals \(S_0\) up to negligible error on the arcs at 0 and 1/2, and \(S_0\) is negligible on all other major arcs (distance \(\gg1/q\) to both centers).

**Principal arcs with \(q>2\).** Only squarefree \(q\) enter. The gap in §2 and (4), integrated in \(\beta\) using \(\int_{\mathbb R}|I|^2\ll Y\), give squared norm
\[
 \ll Y\sum_{q>e^{b_1/\eta}}\frac{q}{\varphi(q)^2}(q/2)^{-1+\theta/8}\ll Y e^{-c/\eta}.
\]
Here and below \(m/\varphi(m)\ll_\xi m^\xi\) effectively for any \(\xi>0\): bound the finitely many factors at small primes, and use \((1-1/p)^{-1}\le p^\xi\) for the other primes.

**One primitive zero.** On all major arcs, its Gauss coefficient is nonzero only if \(q=rm\), \((m,r)=1\), with \(m\) squarefree, when \(|\tau_q(\overline{\chi_q})|=\sqrt r\). This is the induced Gauss-sum formula: CRT factors coprime parts and gives the factor \(\mu(m)\); enlarging a prime power already dividing the conductor makes the sum over lifts vanish by additive orthogonality. Put \(d_r=r/2^{v_2(r)}\), and \(m_o=m/\gcd(m,2)\). Since \(\int_{\mathbb R}|F_\rho|^2\ll Y^{2\Re\rho-1}\) by Plancherel, (4) bounds the squared norm on \(\mathcal H\cap\mathfrak M\) of this zero's contribution by
\[
 \begin{split}
 &\ll Y^{2\Re\rho-1}\left(\frac r{\varphi(r)}\right)^2
 \sum_{m\ \mathrm{squarefree}}\frac{m}{\varphi(m)^2}(d_r m_o)^{-1+\theta/8}\\
 &\ll Y^{2\Re\rho-1}d_r^{-3/4},\tag{6}
 \end{split}
\]
using \(s/\varphi(s)\ll s^{1/32}\) and \(\theta\le10^{-4}\). The sum in \(m\) is absolutely bounded uniformly using \(m_o\ge m/2\), and the totient loss at \(r\) depends only on \(d_r\) apart from a factor at most 2. The arc estimate was averaged over complete residues, so in (6) restriction to reduced residues only helps. Ending the \(\beta\)-integration at the arc boundary only helps as well. This is the step that handles an arbitrarily large power of 2 in a complex conductor without assuming cancellation at a dyadic rational.

**Summing the zeros.** Put \(z_\rho=(1-\Re\rho)\log Y\). Input 4 with \(Q=\lceil2T\rceil\) gives \(\#\{\rho:z_\rho\le v\}\ll e^{v/4}\) for \(v\le 10\theta\log Y\) among the zeros in (5), since \(\log Q\le5\theta\log Y\), \(\theta\le 10^{-4}\). The non-strict boundary is handled by taking a limit from below in \(\sigma\). Thus \(\sum_{z_\rho\ge V}e^{-z_\rho}\ll e^{-V/2}\) for \(V\ge0\), by grouping into unit intervals. If \(D_\rho\) is a major-arc function for a zero, call it weighted when the factors \(1_{\mathcal H}U^h\) are included. Let \(M=e^u\), where \(u=\sqrt{h/\log(h+2)}\) and \(\theta=10^{-4}/u\). For zeros covered by the ordinary zero-free region, \(z_\rho\gg1/\theta\). By Minkowski and (6), their weighted total squared norm is \(\ll Ye^{-c/\theta}\).

**Real zero, high denominators: squared norm.** For a potentially exceptional real zero, \(d_r\ge r/8\). Restrict its Gauss sum term to \(q>M\). In the first line of (6) the sum over \(m\) now requires \(m>M/r\). Use \(s/\varphi(s)\ll s^{1/32}\) for both \(s=r\) and \(s=m\), and write \(\tau=\theta/8\). The arithmetic factor is
\[
 \ll r^{-1+\tau+1/16}\sum_{m>M/r} m^{-2+\tau+1/16}
 \ll \max(r,M)^{-1+\tau+1/16}\ll M^{-3/4}.
\]
Hence the weighted total of these terms has squared norm \(\ll Y M^{-3/4}\), by Minkowski and \(\sum e^{-z_\rho}\ll1\).

**Real zero, low denominators: pointwise coefficient.** For real \(\rho\), two integrations by parts (after \(t=Yv\)) give \(\int_{\mathbb R}|F_\rho(\beta)|\,d\beta\ll Y^{\rho-1}=e^{-z_\rho}\), uniformly for \(1-10\theta\le\rho\le1\). This bound uses that \(\Im\rho=0\). For \(q\le M\), the number of high-set residues at each \(\beta\) is \(\ll q^\tau\) by (4), since \(v_2(q)\le4\) for an induced Gauss sum of a real primitive character. Thus **every** Fourier coefficient of the weighted zero term on these arcs is at most
\[
 \begin{split}
 &\ll e^{-z_\rho}\,\frac{\sqrt r}{\varphi(r)}M^\tau\sum_{m\le M/r}\frac{1}{\varphi(m)}\\
 &\ll e^{-z_\rho} r^{-3/8}(1+u).
 \end{split}\tag{7}
\]
For the last step, \(M^\tau=\exp(10^{-4}/8)\); also \(\sum_{m\le Z}1/\varphi(m)\ll\log(2Z)\) for \(Z\ge1\), by expanding \(m/\varphi(m)=\sum_{d\mid m}\mu^2(d)/\varphi(d)\) and using \(\sum_d\mu^2(d)/(d\varphi(d))<\infty\) by its Euler product. If \(M/r<1\) the sum is empty.

For \(r>(\log Y)^{3/2}\), sum (7) using \(\sum e^{-z_\rho}\ll1\): since \(u\ll\sqrt{\log Y}\), the result is \(O((\log Y)^{-1/16})\). For \(r\le(\log Y)^{3/2}\), the effective real gap gives \(z_\rho\gg (\log Y)^{1/4}/(\log\log Y)^2\); sum (7) using the exponentially decaying bound for the sum of \(e^{-z_\rho}\) above this threshold. The total over both ranges is \(o(1)\), effectively and uniformly in \(h\). In particular, all coefficients of this low-denominator real-zero part have absolute value at most 1 for all sufficiently large \(Y\). It matters that we estimate these coefficients in supremum norm, not their squared sum.

Define the residual by subtracting this low-denominator real-zero part (with its sign in (5)) from \((S-S_0)U^h\). For a target with no prime representation, the coefficient of \((S-S_0)U^h\) is \(-2\); hence the residual coefficient has absolute value at least 1. Parseval bounds the exceptional count by the residual squared norm. Using the component bounds above gives
\[
 \ll Y\bigl((1-\eta)^{2h-2}+h\log^8 Y\,Y^{-7\theta/8}+Y^{-3\theta}\log^C Y+e^{-c/\eta}+e^{-c/\theta}+M^{-3/4}\bigr).\tag{8}
\]

## 4. Parameters and conclusion

Choose \(u=\sqrt{h/\log(h+2)}\), \(\theta=10^{-4}/u\), \(M=e^u\). For \(2\le h\le 3\log Y\), effectively \(L\asymp\log Y\), \(\theta\log Y\gg\sqrt{\log Y}\), \(\theta\log Y\gg u\), and \(1/\eta\ll\sqrt{\log Y}\log\log Y=o(L)\), as used in §2. Thus either power-of-\(Y\) factor in (8) absorbs its logarithms and is still \(\ll e^{-c u}\). The low-value factor is \(\exp(-2\eta(h-1))\le e^{-c u}\), since \(h=u^2\log(h+2)\) and \(\log(2/\theta)\ll\log(h+2)\). The principal large-q, ordinary-zero, and large-denominator real-zero terms in (8) likewise give \(e^{-c u}\). This proves (1) on a dyadic block for odd targets at budget \(h\).

Odd targets can use \(h=k-1\); an even \(n\) is represented by adding 1 to a representation of \(n-1\), at cost one term. Thus the exceptional counts for both parities are at most twice the odd exceptional count through \(X\), plus a bounded endpoint term. On dyadic blocks \(Y\ge\sqrt X/2\), \(\log Y\asymp\log X\) and \(h\le3\log Y\) for large \(X\); the number of remaining inputs is \(O(\sqrt X)\). Sum the geometric weights \(Y\) and compare \(u_{k-1}\asymp u_k\). For the growing-budget corollary choose \(k=\lceil C_A(\log\log X)^2\log(2+\log\log X)\rceil\), which lies below \(\log X\) effectively for large \(X\). Increase constants and use monotonicity for larger budgets.

**Effectivity audit.** All bounds used are effective, including the explicit treatment of the possible real zero; all range requirements in the proof are elementary inequalities in \(Y,h,\epsilon\) and the cited constants. No limit with an uncomputed exceptional modulus is used. The proof gives computable constants, not a useful numerical cutoff for a small budget.

## 5. What controls the estimate

- The transition entropy bound loses \(O(\eta\log(1/\eta))\) in the large-value measure exponent. A denominator cutoff \(P=Y^\theta\) gives a Vaughan squared saving \(Y^{-\theta}\). Taking \(\eta\asymp\theta/\log(2/\theta)\) makes the large-value minor arcs a power-saving term, while the low-value part has only \(e^{-c h\theta/\log(2/\theta)}\). Balancing with the effective zero-free/density remainder \(e^{-c/\theta}\) gives the exponent in (1). This is not a claim that all circle-method variants have this rate.
- The ordinary large sieve enters via classical log-free zero density. Romanoff's elementary order sum on divisors of Mersenne numbers is needed only to replace a \(Y\log Y\) unweighted energy bound by \(O(Y)\). The large rational denominators in the high set are handled by (4), even for even denominators; no extra Mersenne large-sieve hypothesis is needed.
- The potentially exceptional real zeros do not limit the logarithmic exponent: on low denominators (7) makes their contribution uniformly smaller than the model's positive coefficient, while on high denominators (6) gives an exponentially small squared norm. Estimating their entire contribution by a squared norm instead would lose an artificial ceiling near two logarithmic powers from the effective conductor\(^{-1/2}\) real-zero gap. No uniqueness or zero repulsion is needed.
- **PROVED obstruction to this variance centered at parity alone.** For any fixed \(h\), the arc \(\alpha=1/3+\beta\), \(|\beta|\le c/Y\), contributes \(\gg_h Y\) to (2). The effective prime number theorem in the two reduced classes mod 3 gives \(S=-I(\beta)/2+o(Y)\) uniformly there by partial summation, while \(S_0=o(Y)\) and \(I(\beta)\gg Y\) in modulus for sufficiently small absolute \(c\). Moreover \(U(1/3)=-1/2+O(1/L)\), and moving by \(\beta\) changes \(U\) by \(O(1/L)\). Thus (2) cannot prove \(o(Y)\) for fixed \(h\), even with perfect minor arcs. A fixed-budget proof needs a local model including odd-prime biases plus an \(X\)-decaying weighted minor-arc discrepancy, rather than just an improved constant in (3).
- **Fixed targets.** For \(k=4,5,10\), this proves no positive \(\delta(k)\) or \(A(k)\). A numerical baseline follows from Elsholtz–Schlage-Puchta [Thm. 1, 2014 version](https://hello.doclang.workers.dev/host-https-www.mathematik.uni-rostock.de/storages/uni-rostock/Alle_MNF/Mathematik/Struktur/Lehrstuehle/Algebra/papers/Rom6k.pdf): at least 0.107648 of *all* inputs have a one-power representation in lower density, and all but a density-zero subset of those inputs are odd. Adding 1 gives a disjoint even set at budget two, so \(\limsup E_k(X)/X\le 0.784704\) for \(k\ge2\). This numerical baseline is not needed for (1) and is not claimed best. The power \(\delta(k)=0\) here describes what this work proves, not the growth rate of the actual exceptional sets. A fixed-budget polylogarithmic bound would be far stronger than (1) and would imply eventual bounded-budget coverage by the shift amplification in the prior report.

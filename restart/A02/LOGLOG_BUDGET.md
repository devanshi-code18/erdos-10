# A02 — a logarithmic-logarithmic budget for any logarithmic saving

**PROVED, with the effective standard prime inputs and the subgroup inputs of LOCAL_MODEL.md.** For each fixed \(A>0\), there are effective constants \(C_A,c_A,K_A>0\) such that
\[
 E_k(X)\le C_AX\{e^{-c_A k}+ (\log X)^{-A}\}\qquad(K_A\le k\le\log X),\tag{1}
\]
for effectively large \(X\). In particular, \(k\ge C'_A\log\log X\) gives \(E_k(X)\ll_A X/(\log X)^A\). This uses a **growing** budget, and neither gives a fixed-budget saving nor comes close to an exceptional set polylogarithmic in \(X\). The older \(O_A((\log\log X)^2)\) budget in SHARPER.md has the advantage of requiring no subgroup machinery.

The new ingredient is an arbitrarily small logarithmic lower tail for the locally sifted main term, even when the product of the sieve primes is too large to average directly. First use an independent model for the residues, then transfer a polynomial lower-tail witness by finite inclusion-exclusion.

## 1. Precise local lower-tail estimate

Work on odd \(n\in[Y,2Y]\). Write \(v=\log\log Y\), fix \(D>0\), put \(Z=(\log Y)^D\), and let \(W=\prod_{3\le p\le Z}p\). Use \(h\) independent long exponent draws uniformly from \([1,L]\), \(L\asymp\log Y\), where \(h\) is at least an effective fixed threshold. One may also add any independent even shift to their sum; all the estimates below are uniform in this augmentation. Denote the shift law by \(S\). Define
\[
  B_Z=\prod_{3\le p\le Z}(1-1/p)^{-1},\qquad
  D(n)=\mathbb P_S((n-S,W)=1),\qquad M_Z(n)=B_Z D(n).
\]
For some fixed effective \(C_0>0\), for every prescribed \(A>0\),
\[
 \boxed{M_Z(n)\gg_D v^{-C_0}\quad\text{except for }O_{D,A}(Y/\log^A Y)\text{ odd }n.}\tag{2}
\]
The exponent \(C_0\) can be taken independent of \(D,A\). The local proof does not use any distribution result about actual primes in the shifted candidates.

### 1.1 Uniform initialization at small primes and small orders

Use the uniform full-period survival estimate LOCAL_MODEL.md (4): for a fixed number \(h_1\) of exponents sampled modulo any multiple of the relevant orders, the probability of avoiding arbitrary forbidden residues at any set of odd primes \(\le Z\) is \(\gg (\log(3Z))^{-C_0}\). Also use the prior subgroup atom bound there, with an arbitrarily large *fixed* exponent.

Choose a fixed \(B>C_0+20\), put \(H=v^B\), and let \(u=\varepsilon_B v\) for fixed small effective \(\varepsilon_B>0\). Write
\[
 T_0=\prod_{\ell\le u,\,\ell\ \mathrm{prime}}\ell^{\lfloor\log_\ell H\rfloor}.
\]
Chebyshev gives \(\log T_0\le\pi(u)\log H\ll B\varepsilon_B v\); choose \(T_0\le L^{1/4}\). Let \(\mathcal P_0=\{p\le Z:p\text{ odd},\ \operatorname{ord}_p(2)\mid T_0\}\), and let the head also include every odd \(p\le H\) (all are \(\le Z\) for large \(Y\)). In particular all \(p\le Z\) with \(\operatorname{ord}_p(2)\le u\) are already in \(\mathcal P_0\).

Reserve \(h_2\) long draws for the primes \(p\le H\) outside \(\mathcal P_0\), where \(h_2\) is fixed below. Condition on each reserved draw's residue modulo \(T_0\), and on the actual shift terms outside the first \(h_1\) and the reserved \(h_2\) draws. The contribution of the reserved draws is then fixed at every \(p\in\mathcal P_0\). The first \(h_1\) exponents have total-variation error \(O(h_1T_0/L)\) from independent uniform residues mod \(T_0\), so their probability of avoiding all \(\mathcal P_0\), for the resulting target, is \(\gg_D v^{-C_0}\). This is uniform in the conditioning.

Now fix the actual first \(h_1\) exponents, given successful avoidance, and keep the reserved draws distributed on their previously selected residue classes. Let \(\mathcal T\) be a set of at most \(t_0\) of the remaining primes \(p\le H\), and \(q=\prod_{p\in\mathcal T}p\). The reserved draws modulo \(q\) are independently within \(O(qT_0/L)\) in total variation of uniform on (possibly different) cosets of \(\langle2^{T_0}\rangle\). At each projection \(p\), the subgroup order exceeds \(u\): otherwise all prime factors of the original order would be \(\le u\), and the whole order (which is \(\le H\)) would divide \(T_0\). More directly a prime factor \(>u\) of the original order survives division by its gcd with \(T_0\). In particular \(p>u\). Since \(q\le v^{Bt_0}\), every prime divisor and every projection size is \(\ge q^{1/(2Bt_0)}\) for large \(Y\). The [Bourgain–Chang bound, Thm. 2.1](http://archive.numdam.org/item/10.1016/j.crma.2004.08.007.pdf), with the classical prime-field version at one factor, bounds nontrivial normalized Fourier coefficients by \(O(u^{-\delta})\) for an effective fixed \(\delta>0\). For an imprimitive additive character, apply it in the quotient consisting of its nonzero prime components. Thus the probability of hitting prescribed residues at all primes in \(\mathcal T\) is \((1+o(1))/q\) uniformly, by Fourier inversion after a sufficiently large fixed \(h_2\), and the total-variation error \(O(h_2 qT_0/L)=o(1/q)\).

The sum of probabilities \(1/p\) of these remaining events is \(\le\log B+O(1)\) by effective Mertens, since their primes lie in \((u,H]\). The corresponding independent survival product is \(\gg_B1\). Choose an odd fixed \(t_0\) with Bonferroni truncation error smaller than half that product, using the bound \((\sum 1/p)^{t_0+1}/(t_0+1)!\). Then fix \(h_2\) using this \(t_0\). The joint-probability relative errors in the first \(t_0\) terms sum to \(o(1)\) since the reciprocal sum is bounded. This gives survival of all remaining head primes with conditional probability \(\gg_B1\). Combine with the first-round success. After normalization the head model therefore satisfies, uniformly for **every** choice of forbidden residues,
\[
 M_{\rm head}\ge \tau_0=c_D v^{-C_0}.
\tag{3}
\]
There is no circular dependence: \(C_0,h_1\) come from the prior likelihood lemma; \(B,t_0,h_2\) are chosen after that lemma; adding more long or short draws, and conditioning on them, does not change (3).

### 1.2 A stopped lower-tail estimate on independent target residues

Sample the target residues \(n_p\) independently uniformly over \(\mathbb F_p\) for all odd \(p\le Z\). Reveal the head first, so (3) holds. Reveal remaining primes one at a time, stopping if their normalized local model falls below \(\tau_0/2\). Every remaining prime has \(p>v^B\) and \(d_p=\operatorname{ord}_p(2)>u\). Under the **unconditional** shift law, the maximum atom at a remaining prime satisfies, for any fixed \(B_1>0\),
\[
 \max_a \mathbb P(S\equiv a\bmod p)\ll 1/p+d_p^{-B_1}+L^{-1/2}.
\tag{4}
\]
For \(d_p> L^{1/2}\), condition on all but one long draw and count its occupancy, \(\le 1/d_p+1/L\). Otherwise use a fixed number \(h_3\) of independent long draws, enough for the subgroup atom bound with exponent \(B_1\); replacing them by uniform over complete periods costs \(O(h_3d_p/L)=O(L^{-1/2})\). Additional independent translates can only reduce the maximal atom.

If we have not stopped, the raw probability that a shift survives the preceding primes is at least \(\tau_0/(2B_Z)\gg_D v^{-(C_0+1)}\). Consequently the forbidden atom \(X_p=\mathbb P_S(S\equiv n_p\bmod p\mid\text{previous survival})\) has \(0\le X_p\le\delta=v^{-8}\) for large \(Y\), uniformly by (4) with \(B_1>C_0+20\). Its conditional mean over the independently random \(n_p\) is \(1/p\). Thus the stopped sum \(\Sigma\) of \(X_p-1/p\) has increments bounded by \(\delta\), and predictable variance at most \(\delta\sum_{p\le Z}1/p\ll_D\delta\log(3v)\). If the model falls below \(\tau_0/2\), then on that prefix
\[
 \begin{split}
 \log(M_{\rm prefix}/M_{\rm head})
 &= \sum_p[\log(1-X_p)-\log(1-1/p)]\\
 &\ge -(1+2\delta)\Sigma-2\delta\sum_{p\le Z}1/p,
 \end{split}
\]
using \(\log(1-X)\ge-X-2X^2\) and \(X^2\le\delta X\). Since \(M_{\rm head}\ge\tau_0\), crossing forces \(\Sigma\ge c>0\). The stopped Bernstein martingale inequality (see MASKING.md, or apply exponential Markov at the stopped sum) gives crossing probability \(O_D(\exp[-c_D v^8/\log(3v)])\). Thus \(M_Z\ge\tau_0/2\) outside that ideal probability.

### 1.3 Transfer the lower tail despite the huge primorial

Under the ideal law or actual arithmetic sampling, \(0\le D(n)\le1\). Put \(\tau_1=c'_D v^{-(C_0+1)}\) small enough that the preceding result gives \(D(n)\ge\tau_1\) except on the ideal bad set, using \(B_Z\ll_D v\). Use the polynomial witness \(F(n)=(1-D(n))^m\), \(m=\lceil K v^{C_0+2}\rceil\), with any fixed large \(K\). Its ideal mean is \(\le e^{-m\tau_1}+O_D(e^{-c_D v^8/\log v})\).

We compare the means under the ideal n-residues and under the uniform odd \(n\in[Y,2Y]\). In the binomial expansion of \(F\), a moment \(D(n)^j\) is an average over \(j\le m\) independent shifts of a **joint sieve on integers**. For fixed shifts, forbid \(\nu(p)\le j\) residues at each \(p\le Z\). For a squarefree product \(d\) of the sieve primes, the simultaneous congruences have average \(\nu(d)/d+O(\nu(d)/Y)\) over the actual odd interval, where \(\nu(d)=\prod_{p\mid d}\nu(p)\). Under ideal uniform residues the average is exactly \(\nu(d)/d\). Use upper and lower Bonferroni sums of consecutive degrees about \(r=C_1 m\log(3v)\), with \(C_1\) large in terms of \(D\). The ideal gap is \(\le(\sum_{p\le Z}\nu(p)/p)^r/r!\ll e^{-10m\log(3v)}\). Here \(\sum_{p\le Z}\nu(p)/p\ll_D m\log(3v)\). The actual congruence-count error is at most \(Y^{-1}(Zm)^{r+1}=Y^{-1+o(1)}\): every product is \(\le Z^{r+1}\), each weight \(\le m^{r+1}\), and \(r\log(Zm)\) is polynomial in \(v\), hence \(o(\log Y)\). These estimates are uniform in the shifts and apply also if some local condition is impossible. Therefore the two means of \(F\) differ by \(O(2^m[e^{-10m\log(3v)}+Y^{-1+o(1)}])\), negligible versus \(e^{-m\tau_1}\). For actual \(n\) with \(D(n)\le\tau_1/4\), \(F(n)\ge e^{-m\tau_1/2}\) for large \(Y\). Markov yields proportion \(O(e^{-m\tau_1/2})\). Choose \(K\) in terms of the demanded logarithmic power. Effective Mertens gives \(B_Z\asymp_D v\); multiplying the lower bound on \(D(n)\) by \(B_Z\) proves (2), including effectivity and uniformity in the optional independent shift.

## 2. A positive finite Fourier model at arbitrary polylogarithmic cutoff

Use the same \(Z,W,v\). For even \(R_0=\lceil C_2v\rceil+O(1)\), with \(C_2\) a suitably large fixed constant, define
\[
 m_Z^+(t)=2B_Z1_{t\ {\rm odd}}\sum_{\substack{d\mid(t,W)\\\omega(d)\le R_0}}\mu(d).
\]
By upper Bonferroni this is nonnegative and dominates \(2B_Z1_{t\,\mathrm{odd},(t,W)=1}\) pointwise. Thus the convolution of \(m_Z^+\) with the shift law used in (2) has local coefficients \(\gg_D v^{-C_0}\) on the same good odd targets.

**Mean-square size.** The pointwise difference from the exact model is at most \(2B_Z\binom{\omega((t,W))}{R_0+1}\). Its square can be averaged by expanding the two binomial coefficients, counting intersections by CRT, and comparing to the ideal independent probability model. Its congruence-count error over \([Y/2,3Y]\) is at most \(O(Z^{2R_0+2})=Y^{o(1)}\) before multiplying by \(B_Z^2\). For the ideal count \(K\) of small prime divisors, \(\binom{K}{R_0+1}^2\le 4^{-(R_0+1)}9^K\), and \(\mathbb E9^K=\prod_{p\le Z}(1+8/p)\ll(\log Z)^8\). It follows that the total squared norm of the model in \([Y/2,3Y]\) is \(O(Y(\log Z)^2)\).

**Fourier support and approximation.** On a reduced odd denominator \(q\), the coefficient is zero unless \(q\mid W\), \(\omega(q)\le R_0\), or else it is
\[
 c(q)=\frac{B_Z\mu(q)}q\sum_{d\mid W/q,\ \omega(d)\le R_0-\omega(q)}\frac{\mu(d)}d.
\]
This follows by expanding \(1_{d\mid t}\) in additive characters. The parity factor makes \(c(2q)=-c(q)\) and introduces no other frequencies. The support lies in squarefree denominators \(q\le Q_0=2Z^{R_0}=Y^{o(1)}\), and both odd/even coefficients satisfy \(|c(q)|\ll(\log Z)^2/q\) by bounding the sum by \(\prod_{p\le Z}(1+1/p)\). For all squarefree \(q\le Z\), \(\omega(q)\le Dv/\log 2\); choose \(C_2\) so the truncation has at least a constant times \(v\) terms left. Bonferroni with independent probabilities \(1/p\), reciprocal sum \(O_D(\log(3v))\), then gives
\[
 c(q)=\frac{\mu(q)}{\varphi(q)}+O_{D,A_0}(q^{-1}(\log Y)^{-A_0})
\]
for every fixed \(A_0>0\), uniformly for \(q\le Z\). For nonsquarefree denominators both model and main coefficients vanish.

## 3. Circle-method conclusion

Use fixed \(\theta=10^{-4}\), \(P=Y^\theta\), \(T=Y^{4\theta}\). Let \(h\ge\max(h_1+h_2,h_3,2)\) be the number of long draws, now permitted to grow up to \(3\log Y\) subject to the support constraint below. Append \(\ell\) short draws where \(\ell\) is fixed in terms of \(A\); write the kernel \(U^h V^\ell\) with \(V\) the average over \(1\le j\le J=\lfloor(\log Y)^{1/2}\rfloor\) and \(L=\lfloor\log_2(Y/(4(h+\ell)))\rfloor\) for \(U\). All shifts are even, positive sums at most \(Y/4\). Center with \(S^+(\alpha)=\sum_t w(t/Y)m_Z^+(t)e(t\alpha)\), using the usual bump. Select a fixed (for each \(A\)) \(\eta>0\) sufficiently small, with large-value split \(\mathcal H\) and grid entropy exponent \(\tau\le\theta/8\) as in QUANTITATIVE.md. The model coefficient on odd targets outside the set in (2) is \(\gg_D v^{-C_0}\).

- **Low values and minor arcs.** The Romanoff energy for \(S U\) and the model norm above give \(O(Y(\log Z)^2(1-\eta)^{2h-2})\) on \(\mathcal H^c\). On \(\mathcal H\) outside major arcs, use Vaughan as before; \(S^+\) is negligible there because its support denominators are \(\le Q_0\ll Y^{\theta/10}\), so Poisson summation gives decay at distance \(\gg P/(Q_0Y)\). Its total absolute Fourier weights are \(O(Q_0(\log Z)^2)\). The explicit formula error also retains a fixed power saving.
- **Principal major terms.** On any major arc, other model rational frequencies are separated by \(\gg1/(qQ_0)\), so only the matching model coefficient remains after Poisson. At \(q\le Z\) its error is \(O(q^{-1}\log^{-A_0}Y)\), yielding squared norm \(O(Y\log Z\log^{-2A_0}Y)\). At squarefree \(q>Z\) the principal-minus-model coefficient is \(O((\log Z)^2/q)\). The rational high-set fraction is \(O((q/2)^{-1+\tau})\), so these have squared norm \(O(Y(\log Z)^4 Z^{-3/4})\).
- **Ordinary zeros.** As in LINEAR.md, for \(r>(\ell+1)2^J\) all supporting denominators exceed the maximum \(\ell\)-term short shift. Thus \(q^{-1}\sum_a |V(a/q+\beta)|^{2\ell}\ll_\ell J^{-\ell}\), by equality of sums upon orthogonality and bounded ordered multiplicity. Take its geometric mean with the earlier odd-part high-set estimate, and sum supporting denominators using the Gauss factors, as in LINEAR.md §3. After zero-density summation the squared norm is \(O_\ell(YJ^{-\ell/2})=O_\ell(Y\log^{-\ell/4}Y)\). Below that conductor cut, the hybrid Vinogradov–Korobov region with \(\log r\ll_\ell(\log Y)^{1/2}\) gives a negligible effective norm to every fixed log power, except for possible real zeros.
- **Real zeros.** Split their arcs at \(M=(\log Y)^{D'}\). On \(q>M\), the squared bound of QUANTITATIVE.md is \(O(YM^{-3/4})\). For \(q\le M\), the coefficient bound there is \(O(e^{-(1-\sigma)\log Y}r^{-3/8}M^\tau\log(2M))\) per zero. For \(r\le(\log Y)^{3/2}\) the effective real-zero gap absorbs the logs. For larger \(r\) use \(r^{-3/8}\le\log^{-9/16}Y\). Choose \(\eta\) small enough so that \(D'\tau<1/8\); the actual sum is then \(o_D(v^{-C_0})\) by log-free zero-density summation. Discard this part coefficientwise against the local lower bound, not in squared norm.

Choose \(D,D',\ell,A_0\) large enough that every log error in the squared norm is \(O_A(Y\log^{-A-1}Y)\), then fix \(\eta\) and choose the exceptional count in (2) with exponent \(A+1\). Subtract the low-denominator real part from the residual. A prime exception outside the local bad set has a residual Fourier coefficient \(\gg_D v^{-C_0}\). Parseval gives \(O_A(Y[v^{2C_0+2}e^{-c_Ah}+\log^{-A}Y])\). If \(h\ge\kappa_0 v/2\) for the absolute \(\kappa_0\) in LINEAR.md, the polynomial in \(v\) is absorbed by reducing \(c_A\). If \(h<\kappa_0 v/2\), use the stronger bound of LINEAR.md directly, which has no growing prefactor and covers this range for large \(Y\). (This stitch is necessary: one cannot absorb a growing polynomial in \(v\) by a fixed \(h\).) Thus the dyadic bound is \(\ll_A Y(e^{-c_Ah}+\log^{-A}Y)\) in the whole range. Two parities use at most \(h+\ell+1\) powers by adding a unit once, with any fixed loss in \(h\) absorbed in constants. Sum dyadic blocks \(Y\ge\sqrt X/2\), absorbing the remaining \(O(\sqrt X)\) prefix, to obtain (1). Every threshold in this argument is effective.

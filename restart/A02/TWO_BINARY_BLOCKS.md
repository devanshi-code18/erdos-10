# A02 — unconditional exponential decay, uniform up to a logarithmic budget

**PROVED, with standard effective prime inputs and no subgroup theorem.** There are effectively computable absolute constants \(C,X_0>0\) such that
\[
 \boxed{E_k(X)\le C X e^{-k/200}\quad (X\ge X_0,\ 3\le k\le\log X).}\tag{1}
\]
Thus \(\limsup_X E_k(X)/X\ll e^{-k/200}\); for any fixed \(A>0\), \(k\ge 200 A\log\log X\) gives \(E_k(X)\ll X/\log^A X\); and for fixed \(0<a\le1\), \(k\ge a\log X\) gives \(E_k(X)\ll_a X^{1-a/200}\). The last two budgets grow with \(X\). No positive saving in \(X\) at fixed \(k\) follows. This supersedes the growing-budget actual-prime estimates in QUANTITATIVE.md, SHARPER.md, LINEAR.md, LOGLOG_BUDGET.md, and BINARY_BLOCK.md. It does not replace the fixed-budget local positivity lemma needed for the almost-prime results.

The method spends a fixed fraction of the budget on each of three shift components: a long power average, a uniform low binary block, and a uniform high binary block whose numerical span is comparable to \(X\). The low block suppresses all non-parity rational centers, even if a real exceptional zero exists. The high block handles the two parity arcs: high zeta zeros cost a small squared norm; low zeta zeros have small Fourier coefficients and can be omitted before applying Parseval.

## 1. Setup and standard inputs

Take odd targets in \([Y,2Y]\) and a budget \(h+b_0+b_1\), with \(h,b_0,b_1\) each a fixed positive proportion of the budget up to rounding. In the final reduction \(h\le1.1\log Y\) and \(b_0,b_1\le0.4\log Y\); bounded small budgets are handled by increasing \(C\). Choose
\[
 L=\lfloor\log_2(Y/(16h))\rfloor,\quad
 U(\alpha)=L^{-1}\sum_{j=1}^L e(2^j\alpha),\quad
 Q_0(\alpha)=H_0^{-1}\sum_{0\le u<H_0}e(2u\alpha),\quad H_0=2^{b_0}.
\]
The high block is
\[
 Q_1(\alpha)=H_1^{-1}\sum_{0\le v<H_1}e(Rv\alpha),\qquad H_1=2^{b_1},\quad R=2^{\lfloor\log_2(Y/(16H_1))\rfloor}.
\]
Here \(R\) is even for large \(Y\), and \(Y/32<RH_1\le Y/16\). Binary expansion shows each even shift \(2u\) uses at most \(b_0\) powers and each \(Rv\) uses at most \(b_1\) powers. The possibly overlapping blocks do **not** increase this total upper bound; no uniqueness of full shifts is needed. Also \(2H_0\le Y/16\) for large \(Y\), so all full shifts have size at most \(3Y/16<Y/4\).

Use the smoothed prime sum \(S\) and model \(S_0\) of QUANTITATIVE.md. Every odd target in the block has Fourier coefficient exactly 2 for \(S_0U^hQ_0Q_1\); for an exception the coefficient of \(SU^hQ_0Q_1\) is zero. Fix
\[
 \theta=3/50,\quad P=Y^\theta,\quad T=Y^{79/500},\quad \eta=1/350,
\]
major arcs \(\mathfrak M\) at reduced \(a/q\) with \(q\le P\), width \(2P/(qY)\), and the high set \(\mathcal H=\{|U|\ge1-\eta\}\). The following explicit choices make \(1/200\) in (1) available.

**Transition and high-set bounds.** Let \(z_j=e(2^j\alpha)\). Since \(z_{j+1}=z_j^2\), \(L^{-1}\sum z_j^2=U+O(2/L)\), and \(|L^{-1}\sum(z_j-U)^2|\le1-|U|^2\). Thus \(|1-U|\le(2\eta+2/L)/(1-\eta)\le3\eta\) on \(\mathcal H\) for large \(L\), and \(1-\Re U\le\eta+9\eta^2/2\le2\eta\). Each differing adjacent binary pair gives \(\Re z_j\le0\), so at most \(2\eta L\) transitions occur. Cylinder counting as in QUANTITATIVE.md bounds the continuous measure by \(O(hY^{-1+H_2(2\eta)})\), where \(H_2(t)=-t\log_2t-(1-t)\log_2(1-t)\) and \(H_2(2\eta)\le9/175\), using \(\log_2 175<7.5\) and \(1/\log 2<1.5\). On the grid \(a/q+\beta\) with odd part \(d>1\), use blocks of \(\lfloor\log_2 d\rfloor\) transitions after the dyadic part of \(q\). Their total length is at least \(L/2\). At least half the blocks have at most \(8\eta\) times their length in transitions, and the binary-cylinder/grid count gives fraction \(O(d^{-1+\tau})\) with \(\tau=H_2(8\eta)<1/4\). The estimate is trivial when \(d=1\). The effective Romanoff estimate remains \(\int|SU|^2\ll Y\).

**Minor arcs and explicit formula.** Vaughan's bound gives \(|S|\ll YP^{-1/2}\log^4Y\) away from these major arcs as before; after the high-set measure, the squared loss is \(O(Y^{1-7/1000})\) since \(\theta-H_2(2\eta)\ge3/350>7/1000\). Retain in the major formula only primitive zeros with \(\sigma>4/5\), \(|\gamma|\le T\). The same argument as QUANTITATIVE.md gives an error \(O(Y^{1-79/500+3\theta/2}\log^C Y)\) from the truncated explicit formula and Gauss coefficients. For omitted zeros with \(\sigma\le4/5\), use the oscillatory bounds (5) below: at heights \(|\gamma|\le C_3P\), the uniform count per unit height is \(O(\log Y)\) per character and the magnitude of \(F_\rho\) is \(O(Y^{4/5}(1+|\gamma|)^{-1/2})\). At larger heights the phase is nonstationary for every point of the arc, since \(Y|\beta|\le2P\), so two integrations by parts give \(O(Y^{4/5}(1+|\gamma|)^{-2})\). These bounds are uniform for \(0\le\sigma\le4/5\). Summing costs \(O(Y^{4/5} P^{1/2}\log Y)\) per character, and the Gauss coefficient sum costs at most \(P^{1/2}\), still smaller than the preceding explicit formula error. Squaring and multiplying by arc measure \(O(P^2/Y)\) saves \(Y^{-2/125}\) apart from logs; thus the total squared errors save \(Y^{-7/1000}\) for sufficiently large \(Y\).

**Log-free density input.** Use Jutila's effective bound \(N(\sigma,Q)\ll_{\epsilon}Q^{(6+\epsilon)(1-\sigma)}\) for \(\sigma\ge4/5\), quoted as (1.4) in [Thorner–Zaman](https://arxiv.org/abs/2208.11123), where both conductor and height are at most \(Q\). Take \(\epsilon=1/10\), \(Q=\lceil 2T\rceil\le Y^{4/25}\) effectively. The exponent in the count of zeros with \((1-\sigma)\log Y\le u\) is thus at most \((122/125)u\). Grouping into unit intervals yields
\[
 \sum_{\rho}Y^{\Re\rho-1}\le C_1
\tag{2}
\]
with effective absolute \(C_1\), summing precisely the retained primitive zeros, including multiplicity and any exceptional real zeros. There is no need to optimize or bound \(C_1\) numerically to get the explicit exponent in (1).

## 2. The low block and all centers except parity

BINARY_BLOCK.md §2, applied to \(Q_0\), gives for every major denominator \(q>2\)
\[
 \frac1q\sum_{\substack{(a,q)=1\\a/q+\beta\in\mathcal H}}|Q_0(a/q+\beta)|^2
 \ll H_0^{-1/4}d^{-(1-\tau)/2}.
\tag{3}
\]
For completeness: if \(q\le H_0^{1/2}\), the distance to a half integer is \(\gg1/q\), so the geometric sum gives \(|Q_0|\ll q/H_0\). Otherwise its complete grid squared mean is \(\ll H_0^{-1}+q^{-1}\) by counting differences divisible by \(q/(2,q)\). Both yield \(\ll H_0^{-1/2}\) for the relevant squared mean; interpolate with the high-set fraction to obtain (3).

Integrate the principal bump at these denominators using \(\|I\|_2^2\ll Y\), and sum its arithmetic factor \(q/\varphi(q)^2\) times \((q/2)^{-(1-\tau)/2}\) over squarefree \(q\). The result is \(O(YH_0^{-1/4})\). For a primitive zero \(\rho=\sigma+i\gamma\) of conductor \(r\), its term has squared norm over \(q>2\) at most \(O(Y^{2\sigma-1}H_0^{-1/4})\): use \(\|F_\rho\|_2^2\ll Y^{2\sigma-1}\), and use (3) in the convergent arithmetic sum
\[
 (r/\varphi(r))^2\sum_{m\ \mathrm{squarefree}}\frac m{\varphi(m)^2}(d_r m_o)^{-(1-\tau)/2}\ll1,
\]
with \(d_r,m_o\) the odd parts of \(r,m\). As before \(q=rm\), with coprime squarefree \(m\) in the support of an induced Gauss sum; dropping coprimality only enlarges the estimate. The totient factors are harmless by the elementary \(s/\varphi(s)\ll_\epsilon s^\epsilon\), applied to \(d_r\) for the leading factor. Sum these norms using Minkowski and (2), then square. Thus **all** principal and zero terms outside the two parity denominators cost \(O(YH_0^{-1/4})\), without excluding any zero.

## 3. The high block and the two parity arcs

At \(q=1,2\) the principal terms are exactly the parity model up to the usual Poisson tails. The only zero terms arriving there are zeta zeros (conductor 1); write \(V=1+|\gamma|\). Since \(R\) is even, the value of \(Q_1\) on either arc at offset \(\beta\) is the same function \(W(\beta)=H_1^{-1}\sum_{0\le v<H_1}e(Rv\beta)\).

Its mean square over a full period \(1/R\) is \(1/H_1\); the integral over any interval of length \(O(V/Y)\) is therefore \(O((1+V/H_1)/Y)\), by covering it with at most \(O(1+RV/Y)\) periods. For \(|\beta|\le c_2 H_1/Y\), with fixed small effective \(c_2>0\), the interval stays within half a period about zero and the geometric sum gives
\[
 |W(\beta)|\ll \min\{1,(Y|\beta|)^{-1}\}.
\tag{4}
\]

The oscillatory integral \(F_\rho(\beta)=\int w(t/Y)t^{\rho-1}e(\beta t)\,dt\) satisfies both
\[
 |F_\rho(\beta)|\ll Y^\sigma V^{-1/2},\qquad
 |F_\rho(\beta)|\ll Y^\sigma(Y|\beta|)^{-2}\quad (Y|\beta|>C_2 V),
\tag{5}
\]
with absolute effective constants. This follows exactly as in SHARPER.md from the phase \(\gamma\log t+2\pi Y\beta t\) in the rescaled variable: the second derivative is \(\asymp|\gamma|\) for \(|\gamma|\ge1\); otherwise the trivial bound suffices for the first. For the second, extract the nonstationary derivative of size \(\gg Y|\beta|\) and integrate by parts twice. Higher derivatives are \(O(V)\), harmless in this range. All integrations concerning \(\beta\) can be truncated to the arcs; for upper bounds one may integrate the displayed estimates over the whole real line.

**High zeta zeros (\(V>H_1^{1/2}\)).** On \(|\beta|\le C_2V/Y\), multiply the square of the first bound in (5) by the squared-integral bound for \(W\). The result is \(O(Y^{2\sigma-1}(1/V+1/H_1))\). Outside this interval the square of the second bound integrates to \(O(Y^{2\sigma-1}V^{-3})\) even ignoring \(W\). Therefore the squared norm of a high zero on the two parity arcs, with any remaining shift or high-set factors, is \(O(Y^{2\sigma-1}H_1^{-1/2})\). Minkowski and (2) give a total squared norm \(O(YH_1^{-1/2})\).

**Low zeta zeros (\(V\le H_1^{1/2}\)).** For \(H_1\) above a fixed threshold the stationary interval \(|\beta|\le C_2V/Y\) lies in (4). There the contribution to the absolute integral of \(F_\rho W\) is \(O(Y^{\sigma-1}V^{-1/2}\log(2V))\) by (4) and the first bound in (5). In \(C_2V/Y<|\beta|\le c_2 H_1/Y\) use both (4) and the second bound in (5), yielding \(O(Y^{\sigma-1}V^{-2})\). Beyond \(c_2H_1/Y\) use the second bound and \(|W|\le1\), yielding \(O(Y^{\sigma-1}H_1^{-1})\). Thus every Fourier coefficient of the contribution of this zero (including all other bounded factors) is at most
\[
 O\left(Y^{\sigma-1}\{V^{-1/2}\log(2V)+V^{-2}+H_1^{-1}\}\right).
\tag{6}
\]
The induced Gauss coefficients at \(q=1,2\) have absolute value 1. Take an effective fixed \(V_*\) large enough, then a fixed budget threshold ensuring \(H_1\) sufficiently large, so the total contribution in (6) for \(V>V_*\) is at most \(1/4\) by (2). For \(V\le V_*\), the effective zero-free region for zeta at bounded height gives \(1-\sigma\gg_{V_*}1\) (zeta has no exceptional real zero); its effective zero count and (6) make the total at most \(1/4\) for sufficiently large \(Y\). In particular the whole low-zero contribution has **each Fourier coefficient** bounded in absolute value by \(1/2\), uniformly in \(Y,h,b_0,b_1\) above these thresholds. No decay in its squared norm was assumed.

## 4. Assemble the residual

On \(\mathcal H^c\), the squared norm is \(O(Y(1-\eta)^{2h-2})\) by Romanoff and \(|Q_0|,|Q_1|\le1\). On the high set, the only term not already estimated in squared norm is the low-height zeta term in §3; subtract exactly that term (with its sign from the expansion) from \((S-S_0)U^hQ_0Q_1\). At an exception its original Fourier coefficient is \(-2\), so the residual coefficient has absolute value \(\ge3/2\). Parseval and the previous estimates count at most
\[
 O\left(Y\{(1-\eta)^{2h-2}+H_0^{-1/4}+H_1^{-1/2}+Y^{-7/1000}\}\right)
\]
odd exceptions in the block. Take \(b_0=b_1=\lfloor(k-1)/25\rfloor\), \(h=k-1-b_0-b_1\), for the odd inputs and append 1 for the even successors. The first exponent is \(2\eta h\ge(23/4375)k-O(1)>k/200-O(1)\), and the two binary-block exponents are each at least \((\log 2)k/100-O(1)>k/200-O(1)\). Use dyadic blocks \(Y\ge X^{0.99}/2\), so the bounds on the exponents and total shifts hold for \(k\le\log X\). On these blocks \(Y^{-7/1000}\ll e^{-k/200}\) because \((7/1000)\cdot0.99>1/200\). The omitted prefix \(O(X^{0.99})\) is likewise absorbed. Constants depend only on effective prime inputs, the fixed bump and the explicit parameter choices. Bounded smaller \(k\) are absorbed by increasing \(C\). This finishes (1).

**Bottleneck after this change.** The high-value minor arcs and the explicit formula remainder cost fixed powers of \(Y\). Real exceptional zeros and bounded-height zeta zeros do not limit the estimate. The limiting dependence is the \(k\)-dependent attenuation on \(\mathcal H^c\) and the \(2^{-b_i}\)-dependent widths of the two binary blocks. At fixed \(k\) none decreases with \(Y\). The dense-exception countermodel in MASKING.md shows that merely refining the standard prime-distribution inputs used here cannot give fixed-budget density zero without bringing in new arithmetic information.

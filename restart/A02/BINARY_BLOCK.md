# A02 — a short binary block gives an exponential budget bound

**PROVED, with standard effective prime-distribution theorems; no subgroup or congruence-avoidance theorem is needed.** There are effective absolute constants \(c,C>0\) such that for effectively large \(X\) and \(3\le k\le\log X\),
\[
 E_k(X)\le C X\left[ e^{-ck}+\exp\left\{-c\frac{(\log X)^{1/3}}{(
\log\log X)^{1/3}}\right\}\right].\tag{1}
\]
Consequently the limiting exceptional density is \(O(e^{-ck})\), and \(k\ge C_A\log\log X\) gives \(O_A(X/\log^A X)\) exceptions for every fixed \(A>0\). This improves and simplifies LINEAR.md and LOGLOG_BUDGET.md **for growing-budget actual-prime coverage**; the latter's fixed-budget local positivity remains relevant for the P2 theorem. No fixed-budget saving in \(X\) is asserted. Under the generalized Riemann hypothesis, the second term in (1) can be replaced by a fixed negative power of \(X\) by the same argument.

## 1. The shift law

Use the standard notation and prime inputs of QUANTITATIVE.md, with a dyadic block \([Y,2Y]\), fixed \(\theta=10^{-4}\), \(P=Y^\theta\), \(T=Y^{4\theta}\), and odd targets. Split their budget as \(h+b\), with both \(h,b\asymp k\) (bounded small cases are absorbed in constants). Let
\[
 L=\left\lfloor\log_2(Y/(8h))\right\rfloor,\qquad U(\alpha)=L^{-1}\sum_{j=1}^L e(2^j\alpha),
 \qquad Q_b(\alpha)=H^{-1}\sum_{0\le u<H}e(2u\alpha),\quad H=2^b.
\]
The factor \(Q_b\) is the law of a uniform even integer in \([0,2H)\). **Every one** of these even integers uses at most \(b\) powers of two: simply take its binary expansion. This is a different use of the budget than taking \(b\) independent uniform draws from a small range of powers. The total shift law has Fourier transform \(U^h Q_b\). If \(h+b\) is at most \(1.1\log Y\), with \(b\le(h+b)/2\), then \(2H\le Y/8\) for effectively large \(Y\), and every total shift is at most \(Y/4\). Use dyadic blocks \(Y\ge X^{0.99}/2\) when transferring the result at \(k\le\log X\), so this budget condition holds; the leftover \(O(X^{0.99})\) inputs are absorbed by the second term in (1) (or a fixed power on GRH).

Let \(S(\alpha)=\sum_p w(p/Y)\log p\,e(p\alpha)\) and the parity model \(S_0(\alpha)=2\sum_{m\,\mathrm{odd}} w(m/Y)e(m\alpha)\), with the usual smooth \(w=1\) on \([3/4,2]\). At every odd \(n\in[Y,2Y]\), the comparison coefficient of \(S_0U^h Q_b\) is exactly 2. An exceptional coefficient of \(SU^h Q_b\) vanishes. Thus four times the odd exceptional count is at most
\[
 \mathcal V=\int_{\mathbb R/\mathbb Z}|S-S_0|^2|U|^{2h}|Q_b|^2.
\tag{2}
\]
Choose a fixed small \(\eta>0\) so the elementary continuous and rational-grid estimates of QUANTITATIVE.md (4) hold for \(\mathcal H=\{|U|\ge 1-\eta\}\), with rational exponent \(\tau=H_2(8C_0\eta)\le\theta/8\). In particular the high-set fraction at \(a/q+\beta\) among complete \(a\bmod q\) is \(O(d^{-1+\tau})\), \(d\) the odd part of \(q\), uniformly in \(\beta\).

## 2. Suppression of all major denominators q>2

At a reduced major-arc center \(a/q\), \(q>2\), the distance from \(a/q\) to the nearest half-integer is at least \(1/(2q)\). Since \(|\beta|\le2P/(qY)\ll 1/q\), the geometric-series formula gives
\[
 |Q_b(a/q+\beta)|\ll q/H.
\tag{3}
\]
Also, for any \(q\) and any \(\beta\), finite-grid orthogonality gives
\[
 \frac1q\sum_{a\bmod q}|Q_b(a/q+\beta)|^2
 \le H^{-2}\#\{(u,v)\in[0,H)^2:u\equiv v\pmod{q/(q,2)}\}
 \ll H^{-1}+q^{-1}.
\tag{4}
\]
Use (3) when \(q\le H^{1/2}\) and (4) otherwise, giving the common bound \(O(H^{-1/2})\) for the reduced grid average. Independently the grid average restricted to \(\mathcal H\) is \(O(d^{-1+\tau})\) since \(|Q_b|\le1\). Taking the geometric mean of the two upper bounds gives
\[
 \frac1q\sum_{\substack{(a,q)=1\\a/q+\beta\in\mathcal H}}
 |Q_b(a/q+\beta)|^2\ll H^{-1/4}d^{-(1-\tau)/2},\qquad q>2.
\tag{5}
\]
This also covers high powers of two. The only exceptions to (3) are the two frequencies present in the parity model itself.

## 3. Variance bound

On \(\mathcal H^c\) use Romanoff's bound \(\int|SU|^2\ll Y\), the model norm \(O(Y)\), and \(|Q_b|\le1\) to get \(O(Y(1-\eta)^{2h-2})\). On \(\mathcal H\) outside major arcs, the fixed-\(\theta\) Vaughan bound and the continuous high-set measure give a fixed power saving, as in QUANTITATIVE.md. Its explicit major-arc formula (5) likewise has squared error with a fixed power saving, even before applying \(Q_b\).

For principal terms, at \(q=1,2\) the bump equals \(S_0\) up to rapidly decaying errors by Poisson. On every other major arc \(S_0\) is negligible and the principal term is \(\mu(q)I(\beta)/\varphi(q)\); it is nonzero only for squarefree \(q\), whose odd part is at least \(q/2\). Using (5) and \(\int|I|^2\ll Y\) gives the squared bound
\[
 O\left(YH^{-1/4}\sum_{q\,\mathrm{squarefree}}\frac q{\varphi(q)^2}(q/2)^{-(1-\tau)/2}\right)=O(YH^{-1/4}).
\]
For a primitive zero \(\rho=\sigma+i\gamma\) of conductor \(r\), the same calculation for \(q>2\) uses the induced Gauss coefficient \(\sqrt r/\varphi(q)\) at \(q=rm\) with squarefree \(m\) coprime to \(r\) (zero elsewhere). Write \(d_r,m_o\) for the odd parts of \(r,m\); all arithmetic factors in its squared norm are bounded by
\[
 H^{-1/4}\left(\frac r{\varphi(r)}\right)^2
  \sum_{m\ge1}\frac{m}{\varphi(m)^2}(d_r m_o)^{-(1-\tau)/2}\ll H^{-1/4}.
\]
Use \(s/\varphi(s)\ll s^{1/32}\) on the odd part and \(m_o\ge m/2\) when \(m\) is squarefree (the summation notation permits dropping the restriction only after this comparison). Integrate \(|F_\rho|^2\ll Y^{2\sigma-1}\) by Plancherel. Sum the norms, then square, using the effective log-free family bound \(\sum_\rho e^{-(1-\sigma)\log Y}\ll1\) from QUANTITATIVE.md. This gives \(O(YH^{-1/4})\) for **all** the zero terms on \(q>2\), with no exceptional-zero analysis, including any real zero.

Only zeros of \(\zeta(s)\) occur on \(q=1,2\), since the only primitive character of conductor dividing 2 is the trivial character at conductor 1. The effective Vinogradov–Korobov region for zeta yields \((1-\sigma)\log Y\gg (\log Y)^{1/3}/(\log\log Y)^{1/3}\) uniformly for \(|\gamma|\le T\). At small height the effective compact zero-free bound suffices (classical zero-free region and no real nontrivial zeta zero). Each such zero has squared norm at most \(O(Y^{2\sigma-1})\) before the shift factors, so the same log-free sum with its tail cutoff bounds their total by \(O(Y\exp[-c(\log Y/\log\log Y)^{1/3}])\). Under GRH there are no zeros at all in the retained real-part region \(\sigma\ge1-10\theta\) of the major-arc formula, for any primitive character, and this term can be omitted.

Summing the pieces controls (2) by the right side of (1) at scale \(Y\), with any fixed power-saved term harmless unconditionally. For budget \(k\) all odd targets use \(h+b\le k-1\), e.g. \(b=\lfloor(k-1)/2\rfloor\), \(h=k-1-b\); an even target uses odd predecessor plus 1. The dyadic sum over the indicated blocks completes (1). Smaller bounded \(k\) may be absorbed by the absolute constant. On GRH keep the fixed power-saved terms, likewise absorbing the discarded prefix with a possibly smaller absolute exponent.

**Bottom line.** The short binary block kills small odd-denominator principal biases and all potentially exceptional Dirichlet zeros at once. The effective log-free density theorem only needs to control the total weighted mass of zeros. For \(k\) above the order of \((\log X/\log\log X)^{1/3}\), the treatment of zeta zeros on the two parity arcs limits this simple uniform bound; for fixed \(k\), the unconditional estimate still only improves in the budget, not in \(X\). This does not supersede the fixed-budget prime-pair gap or the input barrier proved separately.

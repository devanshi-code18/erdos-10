# A02 — exponential decay of the limiting exceptional density

**PROVED, with the effective standard prime inputs and the subgroup lemmas used in LOCAL_MODEL.md.** There are effective absolute \(c,C,\kappa>0\) such that
\[
 E_k(X)\le C X e^{-c k}\qquad(3\le k\le \kappa\log\log X),\tag{1}
\]
for effectively sufficiently large \(X\). Consequently \(\limsup_X E_k(X)/X\ll e^{-ck}\), and a budget \(O(\log\log X)\) gives at least one effective positive power of \(\log X\) saving. For *arbitrary* specified log powers, the previous effective \(O_A((\log\log X)^2)\) budget remains available. Neither claim gives a fixed-budget saving in \(X\).

The key distinction from the previous parity-centered calculation: model the small odd denominator principal terms, and append two short-exponent draws to control all large conductor terms (including powers of two). This permits a fixed \(\eta\) in the high-value split. All references to local positivity below are to the explicit likelihood lemma (4) of LOCAL_MODEL.md, not a bare existence claim.

## 1. Kernel and local centering

Fix a dyadic block \([Y,2Y]\). Take an even budget \(h\ge h_0\) for the long draws and two additional short draws, with \(h\le\kappa_0\log\log Y\), say \(\kappa_0=1/8\). Put
\[
 z=e^h,\quad W=\prod_{p\le z}p,\quad L=\lfloor\log_2(Y/(4(h+2)))\rfloor,\quad J=\lfloor(\log Y)^{1/2}\rfloor,
\]
\[
 U(\alpha)=L^{-1}\sum_{j=1}^L e(2^j\alpha),\qquad V(\alpha)=J^{-1}\sum_{j=1}^J e(2^j\alpha).
\]
For large \(Y\), \(J\le L\), and every shift in the probability kernel \(U^hV^2\) is even and at most \(Y/4\). Use the prime sum \(S\) and the same smooth function \(w\) as in QUANTITATIVE.md, and set
\[
 m_z(t)=\frac{W}{\varphi(W)}1_{(t,W)=1},\qquad S_z(\alpha)=\sum_t w(t/Y)m_z(t)e(t\alpha).
\]
Thus \(m_z\) includes the odd condition. For \(n\in[Y,2Y]\) the \(n\)-th coefficient of \(S_z U^hV^2\) equals the average of \(m_z(n-s)\), since all shifted arguments lie where \(w=1\).

Replace the \(h\) long draws by exact-period samples modulo \(\operatorname{ord}_{W/2}(2)\), without replacing the two short draws. At every odd target the resulting local coefficient is \(\gg (1+h)^{-C_0}\) by LOCAL_MODEL.md (4), conditional on whatever the two short draws are. The squared effect of using the actual long draws, averaged over odd residue classes mod \(W\), is \(O(h^2\log(3z)/L)\) by LOCAL_MODEL.md (5)–(6); convolution with the two short draws is norm-decreasing, or equivalently multiplies each Fourier coefficient by a factor of modulus at most 1. Since \(W\le Y^{\theta/10}\) effectively for fixed \(\theta=10^{-4}\) and \(z\le(\log Y)^{1/8}\), the same estimate multiplied by \(O(Y)\) holds when summed over odd targets in the block. Hence outside
\[
  O\bigl(Y(1+h)^{2C_0+3}/\log Y\bigr)\tag{2}
\]
odd targets the actual local coefficient is at least \(c_0(1+h)^{-C_0}\), for effective \(c_0>0\).

## 2. Principal terms and minor arcs

Keep major denominator cutoff \(P=Y^\theta\), height \(T=Y^{4\theta}\), and major widths \(2P/(qY)\). The high set is \(\mathcal H=\{|U|\ge1-\eta\}\) with a *fixed* effective \(\eta>0\) small enough that the two large-value bounds (4) of QUANTITATIVE.md apply, including the continuous \(O((1+h)Y^{-1+\theta/8})\) bound and the rational-grid fraction \(O(d^{-1+\tau})\) where \(d\) is the odd part of \(q\) and \(\tau\le\theta/8\). These bounds use only the long average \(U\).

On \(\mathcal H^c\), the squared norm of \((S-S_z)U^hV^2\) is \(\ll Y(1+h)^2(1-\eta)^{2h-2}\). Use the Romanoff bound for \(SU\), \(|V|\le1\), and \(\int|S_z|^2\ll Y(\log z)^2\) by Parseval and effective Mertens.

The exact Fourier support of \(m_z\) consists of reduced rationals \(a/q\) with \(q\mid W\), at coefficient \(\mu(q)/\varphi(q)\). Poisson summation gives the corresponding bumps \(I(\alpha-a/q)\) up to negligible error (use the nearest integer translate). The sum of the absolute Fourier weights is \(\sum_{q\mid W}|\mu(q)|\le W\). On a major arc, every distinct support frequency is at distance \(\gg1/(qW)\) from the center and still at half that distance from the arc points, since \(2PW/Y=o(1)\). Thus the only principal coefficient remaining in \(S-S_z\) is at a squarefree \(q\nmid W\), which implies \(q>z\); it is \(\mu(q)I(\beta)/\varphi(q)\). Use the high-set fraction for \(d\ge q/2\), followed by Plancherel in \(\beta\), to get squared norm
\[
  \ll Y\sum_{q>z}\frac q{\varphi(q)^2}(q/2)^{-1+\tau}\ll Yz^{-3/4}.
\]
If \(\alpha\) is outside the major arcs, all model support frequencies are at distance \(\ge2P/(WY)\). Hence the model is negligible there too by rapid decay of \(I\). On \(\mathcal H\) outside major arcs use Vaughan and the continuous large-value estimate from QUANTITATIVE.md, obtaining a fixed power saving in \(Y\). Its major-arc formula's explicit remainder likewise gives a fixed power saving.

## 3. Ordinary zero terms

The primitive conductor formula for Gauss sums and the log-free summation of zero weights \(e^{-(1-\sigma)\log Y}\) are as in QUANTITATIVE.md. All the squared norms in this section are on \(\mathcal H\) intersected with major arcs, including \(U^hV^2\).

**Large conductors.** Suppose \(r\ge2^{J+2}\). Every supporting denominator has \(q\ge r\). For any real \(\beta\),
\[
 \frac1q\sum_{a\bmod q}|V(a/q+\beta)|^4\le 2/J^2.
\tag{3}
\]
Indeed, after orthogonality each congruence between two two-term sums is an equality, since the shifts are \(<q\), and equal two-term sums have at most two ordered realizations. The additive \(\beta\) phases therefore cancel. Independently, the rational-grid high-set fraction is \(\ll d^{-1+\tau}\) for the odd part \(d\) of \(q\). Taking the geometric mean of these two bounds gives \(O(J^{-1}d^{-(1-\tau)/2})\) for the averaged weighted high-set moment. Integrate \(|F_\rho|^2\) in \(\beta\) and sum the supporting Gauss factors over \(q=rm\): the arithmetic sum is bounded uniformly by
\[
 (r/\varphi(r))^2\sum_{m\ge1}\frac{m}{\varphi(m)^2}(d_r m_o)^{-(1-\tau)/2}\ll1,
\]
using \(s/\varphi(s)\ll s^{1/32}\), applied only to the odd part for the leading factor. Per-zero squared norm is \(O(Y^{2\sigma-1}/J)\), so after Minkowski and log-free summation the whole large-conductor squared norm is \(O(Y/J)\).

**Small ordinary conductors.** For \(r<2^{J+2}\), \(\log r\ll(\log Y)^{1/2}\). The effective hybrid Vinogradov–Korobov region [Khale, Thm. 1.1](https://arxiv.org/pdf/2210.06457), including the classical zeta case, gives
\[
 (1-\sigma)\log Y\gg (\log Y)^{1/3}/(\log\log Y)^{1/3}
\]
when \(10\le|\gamma|\le T\): the denominator of its gap is \(O(\log r+(\log|\gamma|)^{2/3}(\log\log|\gamma|)^{1/3})\). Below height 10 the effective classical region gives the same weaker lower bound unless the zero is a possible exceptional real one. Use the ordinary per-zero bound from QUANTITATIVE.md (6) and the weighted zero-density tail to see that the whole small ordinary conductor contribution is \(o(Y/J)\) effectively. No theorem for powerful moduli is needed.

## 4. Exceptional real zeros and the conclusion

For the remaining real zeros, separate denominators at \(M=e^h\). The high-denominator squared norm is \(O(YM^{-3/4})\) by QUANTITATIVE.md §3. The low-denominator estimate (7) there bounds the contribution to *each* Fourier coefficient, before substituting its earlier choice of parameters, by a sum of
\[
 O\bigl(e^{-(1-\sigma)\log Y}r^{-3/8} M^\tau\log(2M)\bigr).
\]
The extra \(V^2\) only decreases the circle \(L^1\) bound. For \(r\le(\log Y)^{3/2}\), the effective real-zero gap and log-free weighted summation make this negligible. For larger \(r\), the factor \((\log Y)^{-9/16+\kappa_0\tau}(1+h)\) is \(o((1+h)^{-C_0})\) uniformly in the budget range, again by log-free summation. Thus the entire low-denominator real-zero part is smaller than \(c_0(1+h)^{-C_0}/2\) coefficientwise for effectively large \(Y\).

Subtract this last part from the residual. On an odd exception outside (2), the prime coefficient is zero and the local model coefficient is at least \(c_0(1+h)^{-C_0}\), so the remaining coefficient has modulus at least half that quantity. The total squared norm bound from the other pieces is
\[
 O\bigl(Y\{(1+h)^2e^{-c_1h}+(\log Y)^{-1/2}\}\bigr).
\]
After dividing by the squared lower coefficient and adding (2), the number of odd exceptions is \(O(Ye^{-c_2h})\). Here polynomial factors in \(1+h\) are absorbed by decreasing \(c_2\); use \(h\le\kappa_0\log\log Y\) for the log-scale errors. For total budget \(k\), take the largest even \(h\le k-3\), leaving two short powers and the unit term for even targets. Bounded smaller \(k\) are covered by increasing the absolute constant. Summing the dyadic blocks \(Y\ge\sqrt X/2\), and discarding the \(O(\sqrt X)\) prefix, proves (1) for a slightly smaller \(\kappa\).

**Scope.** This is a genuinely exponential upper rate in the budget for the limiting density, not a fixed-budget log or power saving. On the hypotheses preserved by the masking countermodel, a universal upper estimate superexponential in \(k\) is impossible: the countermodel retains the Fourier input and still has positive limiting exceptional density \(\gg e^{-Ck}\). That comparison is between methods and inputs, not a lower bound for actual primes.

# A02 — remove the log-log loss in the budget

**PROVED**, refining QUANTITATIVE.md with the same effective classical prime inputs:
\[
       E_k(X)\ll X e^{-c\sqrt{k}}
       \qquad(3\le k\le \log X),
\tag{1}
\]
where the positive constants and the lower threshold for \(X\) are effectively computable. In particular, for every fixed \(A>0\), \(E_k(X)\ll_A X/(\log X)^A\) effectively once \(k\ge C_A(\log\log X)^2\). This still does not prove a saving in \(X\) for any fixed budget. The refinement uses only local counting in binary grids and a second-derivative estimate, not a stronger theorem on zeros.

Use the notation and estimates of QUANTITATIVE.md, with a dyadic target block \([Y,2Y]\), odd-target budget \(2\le h\le 3\log Y\), \(L=\lfloor\log_2(Y/(4h))\rfloor\), and \(U=L^{-1}\sum_{j\le L}e(2^j\alpha)\). Set
\[
 \theta=10^{-4},\quad P=Y^{\theta},\quad T=Y^{4\theta},\quad \eta=a/\sqrt h,\quad \mathcal H=\{|U|\ge1-\eta\}.
\]
The effective absolute \(a>0\) is sufficiently small. The continuous large-value bound and the odd-part rational-grid bound (4) there hold with \(\tau=H_2(8C\eta)\le\theta/8\), and in the continuous bound one can keep \(Y^{-1+\theta/8}\). In fact \(\tau\ll\eta\log(2/\eta)\). The condition \(L^{-2}\le\eta\) is uniform in this range, so the count of all transitions in the designated block is at most \(2C\eta L\). The major-arc formula (5) and its error bound hold for this fixed \(\theta\). The principal gap remains true on \(\mathcal H\) for all squarefree \(2<q\le e^{b_1/\eta}\), since \(1/\eta\ll\sqrt{\log Y}\) and the prefix perturbation is \(O(Y^{-\theta})\). The resulting principal residual squared norm is \(\ll Ye^{-c_1/\eta}\).

## 1. Two additional large-value bounds

Fix a sufficiently large effective absolute \(D\) and put \(J_0=Y^{D\eta}\); decrease \(a\) so that \(D\eta<\theta/2\). We may take \(Y\) effectively large uniformly in \(h\).

**Large denominators, including pure powers of two.** For any \(J_0\le q\le P\), uniformly in \(\beta\),
\[
 \frac1q\#\{a_0\bmod q:a_0/q+\beta\in\mathcal H\}\ll q^{-1/2}.
\tag{2}
\]
Use only the first \(B=\lfloor\log_2(q/\gcd(q,2))\rfloor\) transitions of the block, starting at \(j=1\). The values \(\{2(a_0/q+\beta)\}\) form a translated grid of cardinality \(q/\gcd(q,2)\), with equal multiplicities. Each half-open cylinder of \(B+1\) binary bits has length smaller than the grid spacing. An input in \(\mathcal H\) has at most \(2C\eta L\) transitions even in this initial block. Here \(B\le L\) and \(B\ge (D/2)\eta L\) once \(Y\) is large, uniformly because \(\eta L\gg\sqrt{\log Y}\). Take \(D\) so that \(H_2(4C/D)<1/2\). There are \(O(2^{B/2})\) possible cylinders, giving (2) even for even \(q\). This bound differs from the earlier rational-grid estimate, which used many blocks *after* the dyadic part and did not gain from a large dyadic denominator itself.

**Intervals at large heights.** Let \(J\) be any interval of length \(\asymp V/Y\) with \(J_0\le V\le T\) (fixed absolute comparison constants). Then
\[
 |\mathcal H\cap J|\ll |J|V^{-1/4}.
\tag{3}
\]
Here \(B=\lfloor\log_2(2^L|J|)\rfloor\) satisfies \(1\le B<L\), and \(B\ge (D/2)\eta L\) after adjusting \(D\) or the effective threshold, because \(\log h=o(\eta\log Y)\). Use the last \(B\) transitions with starting index \(j_0=L-B+1\). The image interval under \(\alpha\mapsto 2^{j_0}\alpha\) has length in \([2,4)\), so the fraction covered by the allowed cylinders is \(\ll 2^{-B/2}\) by considering at most five translated periods. Since \(2^L|J|\asymp V/h\) and \(V/h\gg V^{1/2}\) in this range, this proves (3). The location of \(J\) is arbitrary; reducing modulo 1 makes no difference.

## 2. Use (2) and (3) on primitive zero terms

For one primitive zero \(\rho=\sigma+i\gamma\) of conductor \(r\), recall from QUANTITATIVE.md that its term at \(a_0/q+\beta\), \(q=rm\), carries absolute Gauss coefficient \(\sqrt r/\varphi(q)\) if \(m\) is squarefree and coprime to \(r\), and vanishes otherwise. All squared norms here are restricted to \(\mathfrak M\cap\mathcal H\) and include the factor \(|U|^{2h}\), which can only help.

**Conductor \(r\ge J_0\).** Apply (2) for every contributing \(q\), then integrate \(\beta\) on the real line using \(\|F_\rho\|_2^2\ll Y^{2\sigma-1}\). The arithmetic factor in the squared norm is
\[
 \ll (r/\varphi(r))^2\sum_{m\ge1}\frac{m}{\varphi(m)^2}(rm)^{-1/2}\ll r^{-3/8}.
\]
For example use \(s/\varphi(s)\ll s^{1/32}\). This treats arbitrary dyadic conductor.

**Height \(V=|\gamma|\ge J_0\).** Write \(F_\rho(\beta)=Y^\rho\int w(t)t^{\sigma-1}e^{i\gamma\log t+2\pi iY\beta t}\,dt\). The second derivative of the real phase on \([1/2,3]\) has absolute size \(\asymp V\). The one-dimensional van der Corput second-derivative estimate (or splitting where the first derivative is less than \(V^{1/2}\) and integrating by parts outside) gives \(|F_\rho|\ll Y^\sigma V^{-1/2}\), uniformly in \(\beta\). For \(|\beta|>C_2V/Y\), integration by parts twice instead gives \(|F_\rho|\ll Y^\sigma(Y|\beta|)^{-2}\), since the phase derivative is bounded below by \(\gg Y|\beta|\) and all higher derivatives are \(O(V)\). For each \(a_0/q\), apply (3) on \(a_0/q+[-C_2V/Y,C_2V/Y]\) and the latter decay outside. This gives
\[
 \int_{\beta:\ a_0/q+\beta\in\mathcal H}|F_\rho(\beta)|^2d\beta\ll Y^{2\sigma-1}V^{-1/4},
\]
on the arc (the larger interval used for the estimate is harmless). The odd-part grid bound of QUANTITATIVE.md still gives a second estimate for the sum over \(a_0\), namely \(O(qY^{2\sigma-1}d^{-1+\tau})\) where \(d\) is the odd part of \(q\). Use the geometric mean of these two estimates before summing \(q\). After the Gauss coefficient, the squared norm is
\[
 \ll Y^{2\sigma-1}V^{-1/8}
     (r/\varphi(r))^2\sum_{m\ge1}\frac{m}{\varphi(m)^2}(d_r m_o)^{-(1-\tau)/2}
 \ll Y^{2\sigma-1}V^{-1/8}.
\]
Here \(d_r,m_o\) are the odd parts of \(r,m\); the sum and factor are uniformly bounded by the same elementary totient bound, applied to \(d_r\) for \(r/\varphi(r)\) since its dyadic part costs at most 2.

**Ordinary zeros left over.** When both \(r\) and \(|\gamma|\) are below \(J_0\), the usual effective zero-free region gives \((1-\sigma)\log Y\gg 1/\eta\) unless the zero is a possible real exceptional zero. Indeed \(\log(r(3+|\gamma|))\ll \eta\log Y\). For these ordinary zeros use the earlier per-zero squared norm \(O(Y^{2\sigma-1})\). The log-free density sum of \(e^{-(1-\sigma)\log Y}\) for zeros in the major approximation is \(O(1)\), with tail \(O(e^{-V_0/2})\) when \((1-\sigma)\log Y\ge V_0\), exactly as in QUANTITATIVE.md. Minkowski, and then squaring, therefore bound the total of all above cases by
\[
   \ll Y\left(e^{-c_3\eta\log Y}+e^{-c_4/\eta}\right).
\tag{4}
\]
The first term absorbs both high-\(r\) and high-\(|\gamma|\) families; it is \(\ll Ye^{-c_5\sqrt h}\) in the allowed range.

## 3. Real zeros and the remaining terms

Treat the potentially exceptional real zeros as in QUANTITATIVE.md, but choose \(M=\exp(b_2/\eta)\) with small fixed effective \(b_2>0\). On \(q>M\) their squared norm is \(\ll YM^{-3/4}\), by the earlier support-tail estimate and log-free summation. On \(q\le M\) the bound for a Fourier coefficient, before discarding \(M^\tau\), was
\[
 \ll e^{-(1-\sigma)\log Y}\, r^{-3/8}\,M^\tau\log(2M).
\]
Since \(\tau\ll\eta\log(2/\eta)\), choose \(b_2\) so that \(M^\tau\ll \eta^{-1/16}\ll(\log Y)^{1/32}\) in our range. Also \(\log(2M)\ll(\log Y)^{1/2}\). When \(r>(\log Y)^{3/2}\), the last displayed bound summed over the real zeros is therefore \(O((\log Y)^{-1/32})\), since \(-9/16+1/32+1/2=-1/32\). When \(r\le(\log Y)^{3/2}\), the effective real-zero gap and log-free sum absorb both logarithmic factors as before. Thus the entire low-denominator real-zero part has all its Fourier coefficients \(o(1)\) uniformly and effectively. Subtract it from the residual, and a missing representation still forces a Fourier coefficient of size at least 1.

For the residual on \(\mathcal H^c\), Romanoff gives \(O(Y(1-\eta)^{2h-2})=O(Ye^{-c_6\sqrt h})\). On \(\mathcal H\) outside major arcs, use Vaughan and the continuous large-value estimate as in QUANTITATIVE.md: the power of \(Y\) gained there is now fixed and absorbs all logarithmic factors and \(e^{-c_7\sqrt h}\). The major approximation error is also fixed-power smaller. The principal, ordinary zero, and real-zero high-denominator estimates just proved have the same stretched exponential bound. Parseval and the dyadic/parity argument of QUANTITATIVE.md complete (1).

**What limits this variant.** The entropy factor in the large-values estimate no longer costs \(\log k\) in the rate: \(\theta\) is fixed, and large conductors and heights are removed by (2)–(3). Balancing the elementary \(e^{-c\eta h}\) attenuation against the principal and low-height/conductor control \(e^{-c'/\eta}\) gives the new exponent \(\sqrt h\). It is still a bound in the budget, not a fixed-budget saving in the scale.

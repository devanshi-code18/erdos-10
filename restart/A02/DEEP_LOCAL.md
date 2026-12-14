# A02 — the fixed-budget local model through exp((log X)^(1/2−ε))

**PROVED with the subgroup inputs of LOCAL_MODEL.md.** Fix \(0<\varepsilon<1/2\) and \(A>0\). Put \(v=\log\log Y\) and \(Z=\exp((\log Y)^{1/2-\varepsilon})\). For the fixed long-power shift law \(S\) of LOGLOG_BUDGET.md, with sufficiently many draws independent of \(Y\), all but \(O_{A,\varepsilon}(Y/\log^A Y)\) odd \(n\in[Y,2Y]\) satisfy
\[
 \left(\prod_{3\le p\le Z}(1-1/p)^{-1}\right)
 \mathbb P_S(n-S\text{ has no odd prime divisor }\le Z)\gg_\varepsilon v^{-C_0}.
\tag{1}
\]
All thresholds are effective. As a consequence, the \(P_2\) theorem in TWO_ALMOST_PRIME.md can ensure **both prime factors are larger than** \(\exp((\log Y)^{1/2-\varepsilon})\); if the remainder itself is prime the analogous one-factor condition holds. The exception-bound exponent \(A\) is still arbitrary, with a fixed budget depending on it. No assertion for actual primes.

## Proof of (1)

Use the head construction of LOGLOG_BUDGET.md §1.1 **only** inside primes \(p\le z_0=(\log Y)^2\). Specifically include all primes \(p\le v^B\), and all primes \(p\le z_0\) whose orders divide the constructed \(T_0\); \(B>C_0+20\) and the other fixed parameters are as there. The head has normalized model at least \(\tau=c v^{-C_0}\), uniformly over arbitrary target residues at these primes. There is no inclusion in this head of the large primes \(p>z_0\), and the original head proof therefore only uses the polylogarithmic cutoff. We now show that almost every choice of the remaining independent target residues preserves half this normalized lower bound.

Reveal the tail primes in increasing order and stop upon the first crossing below \(\tau/2\). Before revealing a tail prime \(p\le Z\) without having stopped, the raw survival probability is at least
\[
 c'v^{-C_0}/\log(3\max(p,z_0)),
\tag{2}
\]
by effective Mertens: the previously processed primes and the head are all below \(\max(p,z_0)\). This uses the current prefix of sieve primes, not the full product through \(Z\). The unconditioned maximum atom of \(S\) at \(p\) is \(O(p^{-1}+d_p^{-B_1}+L^{-1/2})\) for any sufficiently large fixed \(B_1\), provided the number of draws exceeds its fixed threshold; this is LOGLOG_BUDGET.md (4), where \(L\asymp\log Y\). For \(p\le z_0\) outside the head, \(p>v^B\) and \(d_p\gg v\), hence division by (2) bounds the conditional atom by \(v^{-8}\) for large \(Y\). For \(p>z_0\), use instead \(d_p\ge\log_2(p+1)\). After dividing by (2), the three terms are bounded respectively by
\[
 O(v^{C_0}\log p/p),\quad O(v^{C_0}(\log p)^{1-B_1}),\quad O_\varepsilon(v^{C_0}(\log Y)^{-\varepsilon}).
\]
All are smaller than a fixed fraction of \(v^{-8}\) for large \(Y\). Thus the stopped conditional forbidden atom, which has mean \(1/p\) over the next independent residue, has support in \([0,v^{-8}]\). As in LOGLOG_BUDGET.md §1.2, the logarithm of the normalized model ratio can drop by at least \(\log 2\) only if the centered atom sum exceeds an absolute constant. Its variance is at most \(v^{-8}\sum_{p\le Z}1/p=O_\varepsilon(v^{-7})\) by effective Mertens. The martingale Bernstein bound gives ideal bad probability \(O_\varepsilon(e^{-c_\varepsilon v^7})\).

Let \(D(n)\in[0,1]\) denote raw survival at the full cutoff. On the ideal good set it is at least \(\tau_1=c_1v^{-C_0}/\log Z\). Test the polynomial \((1-D(n))^m\) with \(m=\lceil C_2 v^{C_0+1}\log Z\rceil\). Its ideal mean is \(\le e^{-m\tau_1}+O_\varepsilon(e^{-c v^7})\). To transfer it to actual odd \(n\), expand it in moments of order \(j\le m\). For each fixed tuple of shifts in such a moment, forbid at most \(j\) residues at each prime. Bonferroni through degrees \(r=\lceil C_3 m v\rceil\) and \(r+1\) makes the ideal gap \(\le e^{-10mv}\) by \(\sum_{p\le Z}1/p=O(v)\). The arithmetic progression errors total at most \(Y^{-1}(Zm)^{r+2}=Y^{-1+o(1)}\), because \(r\log(Zm)=O_\varepsilon((\log Y)^{1-2\varepsilon}v^{C_0+2})=o(\log Y)\). These are uniform in shifts and remain negligible after multiplying by the sum \(2^m\) of absolute coefficients. The witness is \(\ge e^{-m\tau_1/2}\) when \(D(n)\le\tau_1/4\). Markov bounds that proportion by \(O(e^{-m\tau_1/2})\), smaller than any prescribed power of the logarithm by choice of \(C_2\). Effective Mertens then gives (1).

## Application to P2

Use \(Z\) in place of \(z\) in TWO_ALMOST_PRIME.md. For the head polynomial choose degree \(R=\lceil C_{h,A}v\rceil\) rather than \(\lceil v\rceil\), so the count of arguments affected by a truncation mismatch is \(O(Y\log^{-A-h-2}Y+Z^{R+1})\). This follows from the same binomial-moment count there, now with \(\sum_{p\le Z}1/p=O(v)\); choose \(C_{h,A}\) large. The head denominator bound \(Z^R=Y^{o(1)}\) is still valid. The candidate square exclusions are even smaller. Apply the identical pooled dispersion plus sieve argument. The weighted dispersion estimate (4) in DIVISOR_DISPERSION.md remains valid with this \(Z\) because the proof uses only the bound on the smooth head denominator, the effective Mertens product, and \((\log Y)^{O(1)}(\log Z)^{O(1)}/Z\), which is negligible. The multiset lower count is now \(\gg |E|L^h/(v^{C_0}\log Z)\), and the extra factor \(\log Z\le (\log Y)^{1/2}\) in the absolute error ratio is paid for by adding two to the required fixed number of draws. All sieved primes are above \(Z\), and every pooled argument is coprime to the primes through \(Z\), as claimed.

**Use for future circle estimates.** The larger threshold lets a centered principal major-arc model tolerate tails only polynomial in \(\log q\). Such tails arise unconditionally from exact equality of bounded-power sums in exponent blocks of length \(\asymp\log q\). This does not itself control the true fixed-budget prime minor arcs or exceptional-character bias. The all-prime exponential-budget theorem in TWO_BINARY_BLOCKS.md does not need (1).

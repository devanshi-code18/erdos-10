# A02 — two almost-prime factors at a fixed budget

**PROVED, modulo the cited classical Greaves weighted linear sieve and Bettin–Chandee estimate and the subgroup lemmas of LOCAL_MODEL.md.** For every fixed \(A>0\) there is an effectively computable integer \(k_A\) such that all but \(O_A(X/(\log X)^A)\) integers \(n\le X\) are a sum of at most \(k_A\) powers of two and an integer with at most **two** prime factors counted with multiplicity. The budget is independent of \(X\). This does not prove any corresponding result for one prime. More quantitatively, the proof allows \(k_A\le\lceil A\rceil+C\) with an effective absolute \(C\): the local lower-tail draw threshold is absolute when its fixed cutoff range has \(z\ge(\log Y)^2\), and the only \(A\)-dependent budget constraint below is (4), with one fixed Greaves remainder exponent. The three-almost-prime version in THREE_ALMOST_PRIME.md uses only the elementary below-square-root dispersion argument.

The key point is **duality on the exceptional set**. Although DIVISOR_DISPERSION.md estimates only a *fixed signed combination* of divisor errors in mean square over targets, one may choose the combination *after aggregating over all alleged exceptions*. This supplies an absolute-error sum for the pooled multiset, to which the ordinary Greaves theorem applies. No explicit Greaves minorant needs to be rederived at individual targets.

## 1. Precise sieve input

Use **Greaves, “The weighted linear sieve and Selberg's \(\lambda^2\)-method,” Acta Arith. 47 (1986), 71–96, Theorem 1**, [publisher issue reference](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/47/1). The degree threshold \(2-0.044560\) is also recorded in [Shparlinski, (2.1) and Lemma 6.1](https://arxiv.org/pdf/1705.06087). The dimension-one application here has \(g(p)=0\) up to the head cutoff and \(g(p)=1/p\) beyond it. At a fixed strict degree margin \(\log(2Y)/\log D_0<2-0.044560\), the weighted sieve has positive main contribution \(\gg N\prod_{p<D_0}(1-g(p))\) for a sequence of \(N\) squarefree positive integers of size at most \(2Y\), and error a **signed sum** of remainder terms with fixed sieve coefficients \(f(d)\) bounded by \(3^{\omega(d)}\) on the squarefree sieve support. It is therefore sufficient to have
\[
 \sum_{d\le D_0}3^{\omega(d)}|\#\mathcal A_d-g(d)N|\ll N/(\log Y)^B
\tag{1}
\]
for a sufficiently large fixed \(B\), and then the sequence contains an integer with at most two prime factors. This uses the required weighted error, not just the unweighted sum. The result is effective for a fixed degree margin and dimension bound. Values at nonsquarefree or excluded-prime denominators in this application are zero and need no estimate. The local lower-tail lemma is given in LOWER_TAIL.md and is pending independent review.

Set \(D_0=Y^{5119/10000}\); then \(D_0<Y^{64/125}\), and \(1/0.5119<1.955440\). The margin is fixed. For \(g(p)=1/p\) on a subset of primes and zero otherwise, the dimension-one upper product is inherited from the full effective Mertens bound. The square factors will be eliminated directly, so no estimate for repeated large primes is needed in applying Greaves.

## 2. Aggregate over the alleged holes

Work with odd \(n\in[Y,2Y]\). Choose fixed \(h\) sufficiently large below, and let \(\lambda\) be the uniform ordered law of \(h\) positive-exponent powers with exponents \(\le L=\lfloor\log_2(Y/(4h))\rfloor\). Write \(F\) for the odd targets having **no** allowed remainder with at most two prime factors. Let \(z=(\log Y)^{B_1}\) with \(B_1\) fixed large, and \(W=\prod_{3\le p\le z}p\). The standalone lower-tail theorem LOWER_TAIL.md (1) gives
\[
 \mathbb P_{S\sim\lambda}((n-S,W)=1)\gg (\log\log Y)^{-(C_0+1)}
\tag{2}
\]
for all but \(O_A(Y/\log^A Y)\) odd targets, uniformly for fixed \(h\) above its threshold.

Remove these failures from \(F\) and remove all targets having some allowed candidate divisible by a square \(p^2\) with prime \(p>z\). The number of such arguments \(m\in[3Y/4,2Y]\) is \(O(Y/z+\sqrt Y)\), so after multiplying by the number \(\le L^h\) of shifts this costs \(O_A(Y/\log^A Y)\) for \(B_1>h+A+2\). Also remove all targets for which some allowed argument has more than \(R=\lceil\log\log Y\rceil\) distinct prime factors from \(W\). The same Bonferroni/congruence count as THREE_ALMOST_PRIME.md §2 bounds that cost by \(O_A(Y/\log^A Y)\), since the raw argument count saves every fixed power of the logarithm. Call the surviving set \(E\). If \(|E|<Y/\log^A Y\), the claimed bound follows. Suppose otherwise and let \(v=\log\log Y\).

Construct the multiset \(\mathcal A\) by taking, for each \(n\in E\), every ordered \(h\)-tuple shift \(s\) such that \((n-s,W)=1\), and including \(m=n-s\). All \(m\) are odd, coprime to \(W\), squarefree, and between \(3Y/4\) and \(2Y\). By (2), its cardinality satisfies
\[
 N\gg |E|L^h/v^{C_0+1}.
\tag{3}
\]
Set \(g(d)=1/d\) for squarefree \(d\) whose prime factors exceed \(z\), and \(0\) otherwise. For squarefree rough \(d\le D_0\), set \(r_E(d)=\#\mathcal A_d-N/d\); all other remainders vanish with the indicated density. Set \(c_d=3^{\omega(d)}\operatorname{sgn}(r_E(d))\) on these squarefree rough denominators, zero elsewhere. These coefficients dominate the requirement for the predetermined Greaves sieve coefficients even if the latter have their own signs. Apply the weighted variance result (4) of DIVISOR_DISPERSION.md to the divisor sum
\[
 T(m)=a(m)\sum_{d\le D_0}c_d1_{d\mid m},\qquad
 a(m)=\sum_{b\mid(m,W),\,\omega(b)\le R}\mu(b).
\]
It is an ordinary divisor sum to which (4) applies: the head and tail factors of a denominator split uniquely and \(|c_d|=3^{\omega(d)}=\tau_3(d)\) on the squarefree tail support. The actual coefficients are \(\mu(b)c_d\) at denominator \(bd\), still bounded by \(\tau_3(bd)\). Support is \(\le D_0z^R\le Y^{64/125}\) and the head size is at most \(z^R=Y^{o(1)}\). Its centered model is \(a(m)\sum c_d/d\). At all candidate arguments of targets in \(E\), \(a(m)=1_{(m,W)=1}\) exactly, by the removed bad set. Thus summing the convolved discrepancy over \(n\in E\) gives precisely
\[
 \frac{1}{L^h}\sum_{d\le D_0}3^{\omega(d)}|r_E(d)|.
\]
The signs depend on the entire set \(E\), not on \(n\) within \(E\); the deterministic dispersion estimate is uniform for all choices and applies without a union bound. Cauchy–Schwarz and (4) of DIVISOR_DISPERSION.md bound this by \(O_h(\sqrt{|E|Y}\log^{(15-h)/2}Y)\) when \(B_1\) is large in terms of \(h,A\). Divide by (3):
\[
 \frac1N\sum_{d\le D_0}3^{\omega(d)}|r_E(d)|
  \ll_{h,A}v^{C_0+1}(\log Y)^{(A+15-h)/2}.
\tag{4}
\]
Choose \(h\) so large that (4) gives the fixed log power required in the Greaves theorem. Then choose \(B_1\), and finally the effective threshold for \(Y\). The theorem applied to \(\mathcal A\) produces an allowed \(P_2\) remainder, contrary to the definition of \(E\). This proves the odd-target bound; a unit term and dyadic summation give the all-target result.

## Where P1 still fails

The extra support level comes from estimating inverse phases with two independent divisor coefficients. In the genuine prime Type II term, each arithmetic cofactor varies along the progression on which Poisson was used; treating it as a smooth weight is false. Nor does the Greaves degree threshold permit \(P_1\). A finite log-saving prime result is not obtained from the almost-prime theorem by adding a bounded number of powers.

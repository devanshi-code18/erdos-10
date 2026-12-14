# A02 — the polylogarithmic amplification threshold is sharp as a combinatorial implication

**PROVED.** For every function \(F(X)\to\infty\), however slowly, there is a set \(A\) of positive integers of counting function \(A(X)\sim X/\log X\) such that
\[
 \#\{n\le X:n\notin A+B_4\}\le (\log X)^{F(X)}
\]
for all sufficiently large \(X\), but there is no fixed \(k\) with \(A+B_k\) containing every sufficiently large integer. Here \(B_k\) is the same bounded-power shift set as in the prime problem. This is not a different prime counterexample; it proves that arbitrary superpolylogarithmic counts, even with a sparse base set of the correct size, do not imply an eventual uniform budget by additive shadow amplification alone.

## Construction and proof

**Base set.** Independently include each odd integer \(m\ge5\) with probability \(\min(1,2/\log m)\), and no even integer. Effective partial summation of these elementary expectations gives expected cumulative size \((1+o(1))X/\log X\). Chernoff or Bernstein gives failure probability \(O(X^{-3})\) for an error of order \(\sqrt X\log X\) at every integer endpoint, so the asymptotic holds almost surely by Borel–Cantelli. For each large odd \(n\), choose three distinct positive exponent positions \(\le L=\lfloor\log_2(n/16)\rfloor\). The corresponding sums are all distinct, at most \(3n/16\), and leave odd remainders comparable to \(n\). There are \(\binom L3\gg(\log n)^3\) independently sampled candidates. The probability none is in the base set is \(\le e^{-c(\log n)^2}\), a summable bound. Thus some realization has the stated prime-order counting function and eventual coverage of odd inputs at budget three; a unit addition gives even coverage at four. Fix any such realization \(A_0\).

**Sparse stages.** For each integer \(j\ge1\), choose an increasing integer \(L_j\gg j\) and \(N_j=2^{L_j}-1\). Remove from \(A_0\) every positive remainder \(N_j-s\) with \(s\in B_j\). Each removed integer lies in \([2^{L_j-j}-1,N_j]\): carrying gives a sum of at most \(j\) distinct binary powers in \([0,N_j]\), and their maximum is \(2^{L_j}-2^{L_j-j}\). The stage removes at most \((L_j+1)^j\) integers. Choose \(L_j\) sufficiently fast growing that these stage intervals are disjoint, their upper endpoint sizes are increasing, and the cumulative bound through stage \(j\) is \(\le 2(L_j+1)^j\). Also impose \(L_j\ge 2^j\) and
\[
 F(X)\ge 2j+20\quad\text{for all }X\ge2^{L_j-j-1}.
\]
This is possible from the limit assumption, without any monotonicity of \(F\). The resulting set \(A\) is missing \(N_j\) at budget \(j\) for every stage, because all of its possible remainders were removed. Future stages only delete more.

For a large endpoint \(X\), let \(j\) be the last stage whose lower bound \(2^{L_j-j-1}\) is \(\le X\). At most \(2(L_j+1)^j\) removed integers can affect this endpoint, and \(L_j\ll\log X\). Since \(j\le\log_2 L_j\ll\log\log X\), the cumulative deletion count is \(X^{o(1)}\), so \(A(X)\sim X/\log X\). At fixed budget four, each deletion can spoil at most \(O((\log X)^4)\) inputs through \(X\), because the shifts carry to four distinct bits. Adding the bounded number of original exceptions gives an upper bound \(O((L_j+1)^j(\log X)^4+1)\), which is \(\le(
\log X)^{2j+20}\) for sufficiently large \(X\). This proves the asserted inequality.

The analogous statement for a **fixed power** of \(\log X\) is impossible, by the elementary shadow argument: a failure at budget \(h+d\) forces a distinct budget-\(h\) exception for each subtraction of \(d\) distinct small powers, giving \(\gg_d (\log n)^d\) exceptions through \(n\). In contrast the example above allows genuinely unbounded (but arbitrarily slow) tolerance in the exponent. The difference is exactly why the proven \(X/\log^A X\) bounds at a growing budget, even with arbitrary fixed \(A\), do not approach the equivalence by an iterated set-size argument.

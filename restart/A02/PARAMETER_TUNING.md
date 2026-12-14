# A02 — an optional stronger numerical exponent in the two-block proof

**PROVED by a parameter change in the independently reviewed argument of TWO_BINARY_BLOCKS.md.** Its conclusion holds with \(1/100\) in place of \(1/200\): for effective absolute \(C,X_0\),
\[
 E_k(X)\le C X e^{-k/100}\qquad(X\ge X_0,\ 3\le k\le\log X).
\]
The older \(1/200\) proof is unchanged and independently reviewed. This tuning has not yet been independently reviewed. It does not change the status at fixed budget. Here are all required modifications; the named inputs and definitions otherwise stay the same.

1. Choose \(P=Y^{123/2000}\), \(T=Y^{4/25}\), and \(\eta=1/180\) as the near-extremal parameter. The major expansion retains \(\Re\rho>4/5\), and one may take \(Q=\lceil2T\rceil\le Y^{161/1000}\). The effective Jutila exponent \(6.1\) gives weighted zero density as before, since \(6.1\cdot0.161=0.9821<1\). For the major error the exponent saving before logarithms is \(2(4/25)-5(123/2000)=1/80=0.0125\); the omitted lower zeros are still controlled by the oscillatory height sum \(O(Y^{4/5}P^{1/2}\log Y)\) per character, so are smaller. Any fixed logarithmic losses are absorbed in the difference between 0.0125 and 0.0102.
2. Sharpen the elementary transition bound. The same estimate \(|1-U|\le(2\eta+2/L)/(1-\eta)\) yields \(|1-U|\le (11/5)\eta\) for large \(L\). On the high set,
   \[
   1-\Re U=(1-|U|)+( |U|-\Re U )\le \eta+\tfrac12|1-U|^2\le (51/50)\eta=17/3000.
   \]
   Set \(t=17/3000\). Therefore there are at most \(tL\) differing adjacent binary pairs. The continuous entropy is \(H_2(t)\le9t=0.051\) using \(3000/17<2^{7.5}\) and \(1/\log2<1.5\). Vaughan and this entropy give a minor-arc squared saving of \(123/2000-0.051=0.0105\) before logs, or any constant below it, say 0.0102. For the rational-grid estimate at least half of the full blocks after the dyadic part have at most \(4t\) times their length in transitions, giving \(\tau=H_2(4t)<1/4\), which is all the convergent arithmetic sums for the low block require.
3. For total budget \(k\), reserve a unit for even successors and take \(b_0=\lfloor(k-1)/16\rfloor\), \(b_1=\lfloor(k-1)/32\rfloor\), \(h=k-1-b_0-b_1\). Then \(2\eta(h-1)\ge (29/2880)k-O(1)>k/100-O(1)\). The low block factor \(H_0^{-1/4}\) and high block factor \(H_1^{-1/2}\) both carry exponent \((\log2)k/64-O(1)>k/100-O(1)\). The low zeta terms are treated **coefficientwise** as in the reviewed proof; the required fixed lower threshold on \(H_1\) is absorbed by changing \(C\) for a bounded set of smaller budgets. The geometric, high-block, and parity arguments otherwise do not change.
4. Sum the power-error terms over the dyadic blocks as \(\sum Y^{1-0.0102}\ll X^{1-0.0102}\), not by replacing each block's \(Y^{-0.0102}\) by the smallest retained scale. Blocks down to \(X^{0.98}/2\) satisfy the uniform budget condition; the omitted prefix \(O(X^{0.98})\) is smaller than \(Xe^{-k/100}\) for the stated range. The other dyadic pieces sum directly to \(O(Xe^{-k/100})\).

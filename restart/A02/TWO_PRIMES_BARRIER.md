# A02 — the countermodel retains two-prime additive coverage

**PROVED with the standard effective inputs of TWO_BINARY_BLOCKS.md.** The same weighted subset of primes in SHORT_INTERVAL_BARRIER.md has all of the following simultaneously:

- for every fixed \(k\), a positive lower proportion of targets have no representation by **one** prime from its support and at most \(k\) powers of two;
- for some fixed effective \(K\), every sufficiently large **even** target is the sum of **two** primes from its support and at most \(K\) powers of two, with the two primes comparable to the target;
- the one-dimensional prime distribution, Fourier, near-1 zero, and generic correlation estimates listed in the masking results.

The result is about representability, not merely an unnormalized weighted statistic: the weight is positive exactly at the retained primes. Thus combining Linnik's two-prime conclusion with these strong ordinary estimates is still insufficient to infer a fixed one-prime budget. For the genuine primes, the two-prime conclusion itself is classical; only its transfer to the deliberately obstructed subset is at issue here.

## Proof

Take \(Y=N\) for an even target \(N\), and the three shift components of TWO_BINARY_BLOCKS.md. Reduce their constant support margins (e.g. replace 16 there by 64) so the sum of all three shifts is at most \(N/16\); this does not change any bounds, since the long exponent length stays \(\asymp\log N\) and the high block still has span comparable to \(N\). Let \(K_0(\alpha)=U^hQ_0Q_1\) denote their probability kernel. We choose \(h,b_0,b_1\) to be large *fixed* integers below, so two copies of the kernel use at most \(K=2(h+b_0+b_1)\) powers. Use a single fixed smooth weight \(w\) supported in \([1/8,1]\), equal to 1 on \([1/4,3/4]\), and nonnegative bounded by 1. Set
\[
 S=\sum_p w(p/N)\log p\,e(p\alpha),\quad S_b=\sum_p b(p)w(p/N)\log p\,e(p\alpha),\quad S_0=2\sum_{m\,\mathrm{odd}}w(m/N)e(m\alpha).
\]
The proof of TWO_BINARY_BLOCKS.md applies to this bump, changing only effective constants: its support lies in a fixed positive compact interval for the smooth phase, and all Romanoff and explicit-formula estimates depend only on comparability, not on where the plateau begins.

**Actual-prime approximation in squared norm with arbitrary small fixed error.** Given any constant \(\kappa>0\), choose \(h,b_0,b_1\) large enough, then \(N\) large effectively, so
\[
 \|(S-S_0)K_0\|_2\le\kappa\sqrt N.\tag{1}
\]
For the high-set minor arcs and the major error use the fixed power saving of TWO_BINARY_BLOCKS.md; on the low-value set use Romanoff and \((1-\eta)^{2h-2}\). At \(q>2\) its same major proof gives squared norm \(O(N H_0^{-1/4})\) including all real-zero terms. At \(q=1,2\) use the bound from the *high*-height calculation there, but at every height \(V=1+|\gamma|\): the per-zero squared norm is
\[
 O\bigl(N^{2\sigma-1}(1/V+1/H_1)\bigr).
\]
This estimate was obtained without any lower requirement on \(V\); it is useful now just to make its constant small, not to get the strongest growing-budget exponential rate. Choose a fixed \(V_*\) large enough that after summing norms by log-free density the part \(V>V_*\) costs \(\le \kappa\sqrt N/10\), with \(H_1\) also large enough. The finitely many zeta zeros at \(V\le V_*\) cost \(o(\sqrt N)\) effectively by the bounded-height zeta zero-free region. This establishes (1) after allotting the fixed error across the pieces. Notice no pointwise low-zero subtraction is needed here.

**Transfer to the model.** The additive discrepancy bound in SHORT_INTERVAL_BARRIER.md gives \(\|S_b-S\|_\infty\ll_\xi N^{1/2+\xi}\) by partial summation against the smooth bump (the phase is already in the discrepancy). On the long-sum high set the integral of its square, even before the factors \(Q_i\), is \(O_h(N^{2\xi+9/175})=o(N)\) by the continuous entropy bound. Off that set, the Romanoff estimate also holds for \(S_b\), because its coefficients are nonnegative bounded multiples of the genuine prime coefficients and the expansion of \(\int|S_b U|^2\) has only nonnegative terms. Thus \(\|(S_b-S)K_0\|_2^2\ll N(1-\eta)^{2h-2}+o(N)\). Choosing \(h\) still larger if needed, (1) also holds for \(S_b-S_0\) with, say, \(2\kappa\). The absolute Romanoff bound gives \(\|S_bK_0\|_2+\|S_0K_0\|_2\ll\sqrt N\) with an absolute effective constant for this fixed bump and the bounded weights.

**Detection.** The \(N\)-th Fourier coefficient of \((S_0K_0)^2\) is at least \(cN\) for an absolute \(c>0\): condition on both total shifts, whose combined even value is between 0 and \(N/8\). Each odd summand in the middle subinterval where both \(w\)'s equal 1 contributes 4, and the allowable subinterval has length a positive fraction of \(N\) uniformly in the shifts. Cauchy–Schwarz bounds the absolute difference between the corresponding coefficients of \((S_bK_0)^2\) and \((S_0K_0)^2\) by
\[
 \|(S_b-S_0)K_0\|_2\bigl(\|S_bK_0\|_2+\|S_0K_0\|_2\bigr)\ll\kappa N.
\]
Choose \(\kappa\) below the fixed model margin. The resulting coefficient is positive and counts representations with positive weights, giving two retained primes and the stated bounded number of powers. Every step works at every sufficiently large even \(N\), without needing an averaged target result. The one-prime noncoverage is unchanged from the masking construction.

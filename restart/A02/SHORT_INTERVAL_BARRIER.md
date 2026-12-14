# A02 — fixed-budget holes compatible with polylogarithmic interval statistics

**PROVED.** Fix \(0<\epsilon,\xi<1/10\). There is a bounded weighted subset of the genuine primes with all the following properties simultaneously:

- It has positive lower exceptional density at every fixed power budget \(k\), and indeed \(E'_k(X)\gg_{\epsilon,\xi}X e^{-C_{\epsilon,\xi}k}\) uniformly for \(k\le c_{\epsilon,\xi}\log\log X\) when \(X\) is sufficiently large effectively.
- It preserves all individual additive exponential sums and Dirichlet-character sums through length \(X\) to \(O_{\epsilon,\xi}(X^{1/2+\xi})\), and the normalized Euler-product zeros/poles throughout \(\Re s>1/2+\xi\), as in MASKING.md. The long-progression and generic-correlation extensions of MASKING_STRONGER.md also hold.
- For **every** interval \(I\subset[X,2X]\) of length \(H\ge (\log X)^{3+\epsilon}\), its weighted prime-count discrepancy satisfies
\[
 \left|\sum_{p\in I}(b(p)-1)\log p\right|\ll H (\log X)^{-\epsilon/4}.
\tag{1}
\]
Moreover, on every interval of length \(H\ge(\log X)^{2+\epsilon}\) where the *actual* prime sum \(\sum_{p\in I}\log p\) is \(O(H)\) with a fixed constant, (1) holds as well, with allowance for that constant. Thus a prime number theorem throughout intervals of length at least \((\log X)^{2+\epsilon}\), whether uniformly true or restricted to a class of intervals, would be inherited on the same intervals by this model.

Prime remainders are defined from the support, not the weights. These claims do not assert such short-interval distribution for the genuine primes. They prove that even adding it to the already-preserved input package cannot force a fixed-budget saving in \(X\) without more specialized arithmetic information.

## 1. Replace each signed ball by a product of two balls

Use the overlapping bands, budget indices and independent centers of MASKING.md: \(A_k=2^{2^k}\), \(R_k=2^{k+3}\), \(N=N_{k,j}=A_kR_k^j=2^L\), with band \([N/R_k,N)\). In a large enough band, set
\[
 M=2^J,\qquad J=\lfloor 10\log_2 L\rfloor,
\]
so \(M\asymp L^{10}\), \(1\le J<L\). In the finitely many bands with too small \(L\), use trivial groups/balls if needed; none enter the eventual estimates. Identify each integer in \([0,N)\) with its pair of high/low digit blocks in \(\mathbb Z/(N/M)\mathbb Z\times\mathbb Z/M\mathbb Z\), using its Euclidean quotient and remainder modulo \(M\). This is a bijection of sets, not an additive group identification. The masks are defined using the coordinatewise group operation only.

In each of the two groups separately use the signed-power balls of MASKING.md. Choose the radius for the low group with \(B_{\rm lo}:=|B_{r_{\rm lo}}|\le M^{\epsilon/40}\), and for the high group with \(B_{\rm hi}:=|B_{r_{\rm hi}}|\le (N/M)^{\xi/4}\). Choose the same bounds for each ball at twice the radius, by reducing its linear radius cutoff. The minimizing argument in MASKING.md then gives inner ratios \(|B_{r_i-u}|/|B_{r_i}|\ge e^{-D_i u}\) for \(0\le u\le r_i\), with effective constants and \(r_{\rm lo}\gg_\epsilon J\), \(r_{\rm hi}\gg_\xi L\). Draw each product center independently with probability \(1-\exp(-\mu_k/(B_{\rm lo}B_{\rm hi}))\), \(\mu_k=2^{-k-1}\), and delete the band intersection of its outer product ball. Incidence per point is exactly \(B_{\rm lo}B_{\rm hi}\), so the variable normalization \(a(n)=\exp(-\sum_{k:A_k\le n}\mu_k)\), \(b(p)=1_{p\text{ survives}}/a(p)\), is unchanged and \(\mathbb E b(p)=1\).

Now count the targets in the top interval of width \(N/2^{k+2}\) lying in at least one inner product ball with radii \(r_{\rm lo}-k\), \(r_{\rm hi}-k-1\). If \(s\) is a nonnegative shift of binary weight \(\le k\), split it at the same digit boundary. Subtracting its low block changes the low coordinate by at most \(k\) signed powers and the high coordinate by a borrow of at most 1; subtracting its high block changes the high coordinate by at most \(k\) signed powers. Thus \(n-s\) is in the outer product ball. For any candidate prime it also lies inside this same mask's band by the unchanged size bound \(n-s\ge(3/4)N2^{-k}\). Such targets are exceptional. Their expected number at scale \(N\) is \(\gg Ne^{-C k}\) by the inner ratios, and the previous center martingale bounds the deviation by \(O((\sqrt{NB_{\rm lo}B_{\rm hi}}+B_{\rm lo}B_{\rm hi})(\log N)^2)\) with summable failure probabilities. This is smaller by a fixed power of \(N\) in the asserted budget range. That range can be chosen to ensure \(k+1\le r_{\rm lo}\) and a completed band for each budget, uniformly for large \(X\). The last completed band is within the factor \(R_k\) as before. This proves the first claim.

The global martingale proofs use only total ball cardinality and incidence, both bounded as before with room in \(\xi\). For the structured difference set, a shared center forces both coordinate differences into the double balls. Turning a low modular difference into an integer difference can change the high coordinate by one borrow, so at most a constant times \(|B_{2r_{\rm lo}}||B_{2r_{\rm hi}}|\) distinct integer differences arise at each scale. This preserves the cardinality bound of MASKING_STRONGER.md and its proofs, including correlation and Gowers comparisons. The Euler-product conclusion again follows by partial summation on the character estimates.

## 2. Local martingale improvement

Fix an integer \(X\), interval \(I\subset[X,2X]\) of length \(H\), and the statistic \(\sum_{p\in I} b(p)\log p\). All masks whose bands meet \(I\) have group size \(N\) between \(X\) and \(O(X\log X)\), so uniformly in these masks \(M\asymp(\log X)^{10}\), \(B_{\rm lo}\ll(\log X)^{\epsilon/4}\). A product ball meets at most \(O(1+H/M)\) relevant high-coordinate blocks: an interval touches only that many quotient blocks, with at most \(B_{\rm lo}\) entries of the ball in each. This is true regardless of \(B_{\rm hi}\). Define
\[
 B_* = C(\log X)^{\epsilon/4}\left(1+H/(\log X)^{10}\right).
\]
For a potential deleting center, let \(M_c\) count the affected prime arguments in this test. The bound \(M_c\le B_*\) holds even after conditioning on other centers, and \(\sum_c M_c=B_{\rm lo}B_{\rm hi}|\mathbb P\cap I\cap\text{band}|\). The Bernoulli choice has probability \(\le\mu_k/(B_{\rm lo}B_{\rm hi})\). Thus the sum of conditional variances is \(O(B_*|\mathbb P\cap I|\log^2 X)\), while individual increments are \(O(B_*\log X)\). Use the martingale Bernstein inequality from MASKING.md, now retaining the explicit square-root logarithm on the variance term: outside a probability \(O(X^{-10})\), the discrepancy is
\[
 O\left(\sqrt{B_*|\mathbb P\cap I|}(\log X)^{3/2}+B_*(\log X)^2\right).
\tag{2}
\]
At each integer scale there are \(O(X^2)\) choices of interval endpoints; take the appropriate finite union. The bad probabilities summed in integer \(X\) are finite, and one may choose a deterministic effective initial threshold by making the union probability smaller than any prescribed constant. Noninteger endpoints can be rounded, and changing the outer scale by a bounded amount only changes constants.

Always \(|\mathbb P\cap I|\le H+1\). For \(H\le(\log X)^{10}\), the first term of (2) divided by \(H\) is \(\ll (\log X)^{3/2+\epsilon/8}/\sqrt H\). For \(H\ge(\log X)^{3+\epsilon}\), this is \(O((\log X)^{-3\epsilon/8})\). If the actual prime sum on \(I\) is \(O(H)\), then \(|\mathbb P\cap I|\ll H/\log X\), and the first term similarly yields \(O((\log X)^{-3\epsilon/8})\) relative to \(H\) for \(H\ge(\log X)^{2+\epsilon}\). In both cases the second term divided by \(H\) is smaller than \((\log X)^{-\epsilon/4}\). For \(H\ge(\log X)^{10}\) the ratio \(B_*/H\ll(\log X)^{-10+\epsilon/4}\) makes both terms negligible in either case. This proves (1). All short-window tests can be included in the simultaneous selection of a realization of the model.

**Scope guardrail.** The preservation statement is comparative and about one-dimensional intervals. It does not preserve prime tuple statistics along the bounded-Hamming-weight differences, and it makes no claim about an Euler product with exactly the unweighted prime factors. The weighted subset defeats those hypotheses as input statistics, not a genuinely prime-specific proof.

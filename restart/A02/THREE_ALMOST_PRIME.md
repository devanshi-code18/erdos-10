# A02 — three almost-prime factors at a fixed budget

**PROVED, using the subgroup inputs of LOCAL_MODEL.md and standard effective linear sieve.** There is an effective absolute integer \(H_0\) such that for every fixed \(h\ge H_0\) and \(0<A<h-5\), all but \(O_{h,A}(Y/(\log Y)^A)\) odd \(n\in[Y,2Y]\) have a representation as a sum of \(h\) positive-exponent powers of 2 and an integer \(m\ge3Y/4\) with **at most three prime factors counted with multiplicity**. Every prime factor of \(m\) is \(\ge Y^{3/20}\). Even targets cost one extra unit term. In particular for any fixed \(A\) there is a fixed power budget for the three-almost-prime problem with a log saving of order \(A\). This does not prove a prime representation.

The improvement over the roughness result of LOCAL_MODEL.md is that the roughness is a fixed power of \(Y\) and the allowed number of prime factors is fixed. We average a **signed lower-sieve weight** on the Hamming shifts using TYPE_I.md, rather than trying to evaluate a two-dimensional sieve asymptotically at a fixed sieve parameter. The polynomial-size divisor support of the lower weight is what permits the argument.

## 1. A bounded Type I weight that detects P3

Use \(I=[Y,2Y]\), the usual positive even \(h\)-shift law \(\lambda\) (all shifts \(\le Y/4\), \(L\asymp\log Y\)), and take a small-prime cutoff \(z=(\log Y)^B\), where \(B\) will be a large fixed number. Write \(W=\prod_{3\le p\le z}p\). Define constants
\[
 \vartheta=49/100,\quad\alpha=3/20,\quad b=2/5,\quad\beta=7/5,\quad D=Y^\vartheta,\quad w=Y^\alpha,\quad y=Y^b.
\]
Let \(P=\prod_{z<p<w}p\). For \(p\in[w,y]\), put \(g_p=1-\log p/\log y\ge0\). First consider the exact Richert weight on \(t\in[3Y/4,2Y]\):
\[
 T(t)=1_{(t,P)=1}\left(1-\frac1\beta\sum_{w\le p\le y,\ p\mid t}g_p\right).
\]
For \((t,W)=1\) and odd \(t\), every prime divisor is at least \(w\) whenever \((t,P)=1\). If in addition no \(p^2\mid t\) for \(p\ge w\), then \(t\) is squarefree under these conditions. If it has at least four prime factors,
\[
 \sum_{w\le p\le y,\ p\mid t} g_p
  \ge \sum_{p\mid t}(1-\log p/\log y)
  \ge 4-\log(2Y)/\log y=3/2-o(1)>\beta.
\]
Thus under the head-coprimality and square restrictions, \(T(t)>0\) implies the claimed three-almost-prime and roughness conditions. No positivity assertion is made for every such \(t\), only this implication.

Use standard linear-sieve lower weights \(\lambda_d^-\) at level \(D\) for the prime set \(P\), and upper weights \(\lambda_d^{+,p}\) at level \(D/p\) for that same sieve at each \(p\in[w,y]\). These weights are supported on squarefree divisors of \(P\), have absolute value at most 1, and give the usual pointwise upper and lower indicator bounds. The upper cutoff may be reduced to \(D/p\) when \(D/p<w\): this only relaxes the upper condition and gives the standard formula at parameter 1. Further details are below. Define
\[
 F_0(t)=\sum_{d\le D}\lambda_d^-1_{d\mid t}
       -\frac1\beta\sum_{w\le p\le y}g_p\sum_{d\le D/p}\lambda_d^{+,p}1_{pd\mid t}.
\]
Then \(F_0(t)\le T(t)\) pointwise (each subtracted term uses an upper bound). Write it as \(\sum_{d\le D}c_d1_{d\mid t}\). Every participating \(d\) has all prime factors \(>z\), and \(|c_d|\ll1\) uniformly since a participating denominator has at most \(\vartheta/\alpha\) factors \(\ge w\), so at most that many terms in its prime-indexed sum. In fact here opposite-side supports are disjoint from the base support at a prime \(\ge w\).

### Positive divisor-average of F0

Put \(V(z,w)=\prod_{z<p<w}(1-1/p)\asymp\log z/\log Y\). The effective linear-sieve dimension-one condition is inherited by this restricted prime set. The standard sifting limits give
\[
 \sum_{d\le D}\frac{c_d}{d}\ge V(z,w)\left[f(\vartheta/\alpha)-\frac1\beta
  \int_\alpha^b\left(1-\frac tb\right)F((\vartheta-t)/\alpha)\frac{dt}{t}+o(1)\right].\tag{1}
\]
Here \(f(s)=2e^\gamma\log(s-1)/s\) for \(2\le s\le4\) and \(F(s)=2e^\gamma/s\) for \(1\le s\le3\). All upper parameters lie in the compact interval \([3/5,34/15]\). When \(s=(\vartheta-t)/\alpha<1\), use upper weights at cutoff \(w'=D/p\) and parameter 1, as just described. The product ratio \(V(z,w')/V(z,w)=(1+o(1))/s\) uniformly by effective Mertens, so the upper function in (1) is still \(2e^\gamma/s\) in this range. The prime sum is the stated integral by effective partial summation; the \(o(1)\) errors are uniform because the parameters stay in fixed compact ranges away from 0, and \(\sum_{w\le p\le y}1/p=O(1)\).

For \(K=2e^\gamma\alpha/\vartheta\), the bracket's lower term is \(K\log(34/15)\), and the integral divided by \(K\) is
\[
 \log(8/3)-\frac9{40}\log(34/9)<1.
\]
Thus the bracket divided by \(K\) is \(>4/5-5/7+o(1)\): \(\log(34/15)>\log(9/4)>4/5\) by \(\log t\ge 2(t-1)/(t+1)\), and \(\log(8/3)<1\). This gives an effective uniform lower bound \(\sum c_d/d\gg V(z,w)\).

## 2. Exact head conditions for almost every target

Multiply \(F_0(t)\) by the truncated small-prime inclusion-exclusion polynomial
\[
 a(t)=\sum_{b_0\mid(t,W),\ \omega(b_0)\le R}\mu(b_0),\qquad R=\lceil\log\log Y\rceil+O(1).
\]
Here the arbitrary bounded rounding in \(R\) is immaterial. Where \(\omega((t,W))\le R\), the expression is exactly \(1_{(t,W)=1}\); we do **not** claim pointwise lower detection if the two differ. Let \(F(t)=a(t)F_0(t)\) and bound the number of bad \(t\) precisely:

- If \(\omega((t,W))>R\), a squarefree divisor of \(t\) formed by \(R+1\) head primes exists. The count of these arguments in \([3Y/4,2Y]\) is at most \(O(Y (\sum_{p\le z}1/p)^{R+1}/(R+1)!+z^{R+1})\). Since \(\sum_{p\le z}1/p=O(\log\log\log Y)\), this is smaller than \(Y/\log^C Y\) for every fixed \(C\), effectively.
- The number of arguments divisible by \(p^2\) for some \(p\ge w\) is \(O(Y/w+\sqrt Y)\).

At most \(O_h((\log Y)^h)\) targets arise from each bad argument, by adding any allowed shift. Thus both sets of bad targets cost \(O_{h,A}(Y/\log^A Y)\) for any prescribed \(A\). On every other odd target, positivity of \((F*\lambda)(n)\) proves that at least one summand in the average is positive; at that argument \(F=aF_0\le aT\), and the detection implication applies.

## 3. Promote the positive local model to actual P3 candidates

As an ordinary divisor sum, \(F(t)\) has support denominators \(\le D z^R\le Y^{0.495}\) for sufficiently large effective \(Y\), with uniformly bounded coefficients: a denominator uniquely factors into its head part dividing \(W\) and its tail part on the support of \(F_0\). In the conditioning notation of TYPE_I.md, the model is exactly
\[
 F_{\le z}(t)=a(t)\sum_{d\le D}c_d/d.
\]
Apply the variance bound there with \(M\ll1\). By taking \(B\) sufficiently large in terms of \(h,A\), the squared error of replacing \(F*\lambda\) by \(F_{\le z}*\lambda\) is \(O_h(Y/(\log Y)^{h-3})\). Specifically the other part is \(O(Y(\log Y)^3(\log(3z))^3/z+Y^{0.99})\), absorbed by the choice of \(B\).

On targets untouched by head polynomial mismatch, \((a*\lambda)(n)\) is the exact head survival probability of LOWER_TAIL.md (1). That lemma applies at this cutoff \(z=(\log Y)^B\), for the fixed number \(h\) of long draws, and gives normalized local lower bound \(\gg v^{-C_0}\) (\(v=\log\log Y\)) outside \(O_{h,A}(Y/\log^A Y)\) targets. So by (1) and normalization by \(\asymp\log z\),
\[
 (F_{\le z}*\lambda)(n)\gg v^{-C_0}/\log Y
\]
on the remaining targets. Where \((F*\lambda)(n)\le0\), the error has at least that magnitude. Chebyshev yields at most \(O_h(Yv^{2C_0}/(\log Y)^{h-5})\) such targets. This is \(O_{h,A}(Y/(\log Y)^A)\) for every \(A<h-5\). Take \(H_0\) at least the fixed threshold for the local lower-tail theorem and 6. All constants and thresholds are effective. Parity and dyadic summation work as in QUANTITATIVE.md.

**Next bottleneck.** The explicit signed Richert weight has support below the square-root divisor level and leaves a robust positive margin for P3. The same simple parameter choice does not detect P2. Any P2 extension needs either a stronger weighted sieve with controlled local support or an extra switching/product count in which the sparse Hamming-shift averaging still saves. Neither a P2 nor an actual-prime saving follows from the displayed weight.

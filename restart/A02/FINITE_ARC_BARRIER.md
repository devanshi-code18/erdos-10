# A02 — a fixed rational local model cannot give vanishing variance

**PROVED.** Let \(h\ge1\) be fixed and \(U=L^{-1}\sum_{j=1}^L e(2^j\alpha)\), with \(L=\lfloor\log_2(Y/(4h))\rfloor\). Let \(S\) be the smoothed weighted prime sum of QUANTITATIVE.md, and let \(M(\alpha)\) be the Fourier transform of any fixed-period model of the form
\[
 m_Y(n)=\sum_{i=1}^d w_i(n/Y)b_i(n\bmod Q),
\]
with fixed \(d,Q\), smooth compactly supported bumps \(w_i\) and bounded fixed coefficients \(b_i\). Then \(\int|S-M|^2|U|^{2h}\gg Y\), with a positive constant depending on the model and \(h\). This is a barrier to the particular centered variance criterion, not a lower bound on the actual exception count.

Choose any fixed odd prime \(p\nmid Q\). By the effective prime number theorem in fixed arithmetic progressions, on \(\alpha=1/p+\beta\), \(|\beta|\le c/Y\), uniformly
\[
 S(\alpha)=-(p-1)^{-1}I(\beta)+o(Y),\qquad I(\beta)=\int w(t/Y)e(\beta t)\,dt.
\]
The finite exponential family of \(M\) is supported on rational centers of denominator dividing \(Q\), so Poisson gives \(M=o(Y)\) there. For sufficiently small fixed \(c\), \(|I(\beta)|\gg Y\). Meanwhile \(U(1/p)\) tends to \(d_p^{-1}\sum_{x\in\langle2\rangle\bmod p}e(x/p)\), which is nonzero: the polynomial \(\sum_{x\in\langle2\rangle}z^x\), exponents in \([1,p-1]\), cannot be divisible by \(1+z+\cdots+z^{p-1}\), since it is nonzero with zero constant coefficient and degree \(\le p-1\). Changing by \(|\beta|\le c/Y\) changes \(U\) by at most \(O_h(1/L)\), from summing the geometric lengths of the powers. The bounded-width interval thus contributes \(\gg Y\) to the purported error variance. This extends the single \(q=3\) obstruction to every fixed finite-period correction. A growing local model is necessary for this route at fixed budget.

**A distinct minor-arc pointwise trap.** Even on GRH a blanket square-root bound for \(S\) cannot hold on the minor arcs with denominator cutoff \(P=Y^{3/50}\) used in FIXED_MAJOR.md. Take a prime \(q\asymp Y^{1/10}\) by Bertrand's postulate. Character orthogonality and the GRH progression errors yield at \(\alpha=1/q\) the main term \(-I(0)/(q-1)\) and error \(O(Y^{1/2}\sqrt q\,\log^2Y)\), using the usual Gauss-coefficient Cauchy bound. The error is smaller, so \(|S(1/q)|\gg Y^{9/10}\). But \(1/q\) is outside all retained major arcs: its denominator exceeds \(P\), and for \(a/r\) with \(r\le P\) its distance is \(\ge1/(qr)\gg P/(rY)\). Thus any fixed-budget improvement must estimate weighted mass, or use a different model of the medium rational denominators, rather than postulate a uniform square-root bound on that particular minor set.

# A02 — effective fixed-budget major arcs, apart from one possible real character

**PROVED.** Fix \(A>0\). For each sufficiently large dyadic scale \(Y\), there is an ordered shift law using a fixed number of even powers of two (depending on \(A\), not \(Y\)) and a positive local model with the following properties.

1. At all but \(O_A(Y/\log^A Y)\) odd targets, the convolved model has Fourier coefficient \(\gg_A (\log\log Y)^{-C}\).
2. With major denominator cutoff \(P=Y^{3/50}\), the squared norm of the difference between the **actual prime sum** and the model on the major arcs, weighted by this shift kernel, is \(O_A(Y/\log^A Y)\), apart from the terms of **at most one** possible real zero. That zero must have conductor \(r\le Z=\exp((\log Y)^{1/10})\) and \((1-\beta)\log Y\ll_A\log\log Y\).
3. If that real term is absent or controlled, the only remaining minor-arc input may be confined to the intermediate band \((\log Y)^{-a}<|U|<1-\eta\) for a fixed \(0<a<1/2\), by spending an additional fixed power budget. This is a sufficient input, not a claim that the actual intermediate-band estimate is known.

No fixed-budget prime saving is asserted. The real-zero exclusion condition is weaker than GRH; the conditional reduction to a one-sided weighted prime-pair inequality in LOCAL_MODEL.md is unconditional as a reduction and does not require this exclusion. The point here is to separate the major and minor parts for an explicit choice of circle kernels.

## 1. Model and kernels

Use the deeper local model DEEP_LOCAL.md with the indicated \(Z\). Its positivity proof works equally for long exponent draws in any consecutive interval of length \(\asymp\log Y\) within \([1,\log_2(Y/(8k))]\): the only input is uniformity modulo periods up to the stated total-variation errors (shifting the initial index does not alter this bound). Choose the first kernel \(U_*^h\) using an interval starting at \(\lceil(1/10)\log_2Y\rceil\) and ending at \(\lfloor\log_2(Y/(8k))\rfloor\), where \(k\) is the total fixed odd-target budget to be used. This means all its exponents exceed \(v_2(q)\) on all major arcs. Append \(\ell\) short draws with kernel \(V^\ell\), where \(V\) averages over \(1\le j\le J=\lfloor\tfrac12\log_2 Z\rfloor\). Any further independent bounded-power shifts may be included. Ensure the total shift is even and at most \(Y/4\); this is immediate with the fixed number of draws and the given upper exponent. The local lower-tail proof permits the independent augmentation.

Approximate the positive local model through \(Z\) by its upper Bonferroni polynomial \(m_Z^+\) from LOGLOG_BUDGET.md §2, taking even degree \(R\asymp\log Z\) with a large fixed constant. This dominates the exact nonnegative model. All Fourier frequencies have squarefree denominators \(q\le Q_0=2Z^R=Y^{o(1)}\), with absolute coefficients \(\ll(\log Z)^2/q\). At \(q\le Z\) those coefficients differ from \(\mu(q)/\varphi(q)\) by \(O_B(q^{-1}\log^{-B}Y)\) for any fixed \(B\), uniformly. The proof in LOGLOG_BUDGET.md applies unchanged: \(\omega(q)\le\log Z/\log2\) and at least \(\gg\log Z\) inclusion-exclusion terms remain, against a reciprocal prime sum \(O(\log\log Y)\). Use the usual fixed smooth bump \(w(t/Y)\) multiplying both the prime and model sequence. By Poisson, only a matching model rational center matters on each major arc; all others are at distance \(\gg1/(qQ_0)\) after allowing the arc width and give negligible errors. This proves the first assertion and prepares the principal comparison.

## 2. A grid moment that needs no high-value restriction

For \(q\le P\), write \(d\) for its odd part. Uniformly in real \(\beta\),
\[
 \frac1q\sum_{a\bmod q}|U_*(a/q+\beta)|^{2h}\ll_h (1+\log d)^{-h}.
\tag{2}
\]
The case \(d=1\) is trivial. Divide the long exponent interval into near-equal blocks of length \(B\) comparable to \(1+\log d\), chosen at most \(\log_2(d/h)\) when this is positive and large (bounded small cases make (2) trivial after changing the constant). Use Jensen and grid orthogonality for each block. After removing its common power of two, the modulus on the reduced block is \(d\), since all exponents exceed \(v_2(q)\); the remaining factor of two is invertible modulo \(d\). The congruence between two sums of \(h\) powers from the block is equality, since their absolute difference is less than \(d\). Thus the additive \(\beta\) phases cancel exactly. Binary carrying bounds the number of ordered realizations of an integer sum by \(O_h(1)\), giving moment \(O_h(B^{-h})\).

When \(q>(\ell+1)2^J\), exactly the same equality argument without factoring anything gives full-grid squared moment \(q^{-1}\sum|V(a/q+\beta)|^{2\ell}\ll_\ell J^{-\ell}\). The mixed moment is at most the geometric mean of the two separate bounds, because all kernels have modulus at most 1. This treatment includes absolutely every \(a\bmod q\), and hence is an upper bound on reduced numerator sums.

## 3. Major-arc error and one real term

Use the effective explicit formula with \(P,T\) and retained \(\sigma>4/5\) as in TWO_BINARY_BLOCKS.md. Its intrinsic squared residual saves a fixed power of \(Y\) on the entire major set. The principal error on \(q\le Z\) is negligible to any fixed log power by the model coefficient approximation. On squarefree \(q>Z\), use (2) and \(\|I\|_2^2\ll Y\), noting the odd part is \(\ge q/2\). Sum the dyadic weights \(\sum_{t<q\le2t}q/\varphi(q)^2\ll1\), which follows from the divisor expansion in SMALL_K.md, with the prime 2 included as a harmless constant. The result is
\[
 O_h\left(Y(\log Z)^4\sum_{j\ge\log_2 Z-O(1)} (1+j)^{-h}\right)
 =O_h(Y(\log Z)^{5-h}).
\]
Take \(h\) large enough in terms of \(A\).

For each primitive zero of conductor \(r>Z\), all supporting \(q\) exceed \((\ell+1)2^J\) for large \(Y\). Apply the mixed bound following (2), integrate the squared zero bump by Plancherel, and sum over induced Gauss coefficients. Up to the factor \(Y^{2\sigma-1}J^{-\ell/2}\), the resulting arithmetic sum is at most
\[
 (r/\varphi(r))^2\sum_{m\,\mathrm{squarefree}}\frac{m}{\varphi(m)^2}(1+\log(d_r m_o))^{-h/2}
 \ll_h (\log\log Y)^2,
\]
where \(d_r,m_o\) are the odd parts. Use \(m_o\ge m/2\), the dyadic weight bound, and \(r/\varphi(r)\ll\log\log(3r)\) by splitting the product at \(\log(3r)\) and using Mertens for the small primes. The implied constant is effective for \(h>2\). Sum the squared-norm roots using the effective log-free bound (2) of TWO_BINARY_BLOCKS.md, then square. Choose \(\ell\) large to ensure any desired fixed log-saving. This covers high conductors regardless of whether a real zero exists.

For smaller \(r\le Z\), use the same grid and summation without the short-draw factor, costing a harmless \((\log\log Y)^2\) per-zero arithmetic factor. If \(|\gamma|\ge10\), the hybrid Vinogradov–Korobov region cited in LINEAR.md gives \((1-\sigma)\log Y\gg (\log Y)^{1/3}/(\log\log Y)^{1/3}\), since \(\log r\le(\log Y)^{1/10}\). At lower height the ordinary effective region gives a stronger bound except possibly for real zeros of real characters. The log-free density bound supplies an exponential tail for the sum of \(Y^{\sigma-1}\); thus every zero with \((1-\sigma)\log Y\ge C_A\log\log Y\) can be included in the squared error. By the effective Landau–Page theorem at conductor bound \(Z\), at most one real zero remains: the required distance \(C_A(\log\log Y)/\log Y\) is eventually smaller than the Page threshold \(c/\log Z\). This proves the second assertion, including effectivity of the range of unspecified real zeros.

## 4. Exact remaining minor input

One may add a fixed number \(h'\) of long draws using the usual \(U\) starting at exponent 1 (independent of \(U_*\)). This only helps every bound on the major arcs and preserves local positivity. On minor arcs \(|U|\le(\log Y)^{-a}\), the Romanoff mean square applied to \(SU\) gives weighted squared norm \(O(Y\log^{-2a(h'-1)}Y)\). On minor arcs \(|U|\ge1-\eta\), the transition large-value bound and Vaughan estimate in TWO_BINARY_BLOCKS.md give a fixed power saving. The model sum is negligible throughout the minor arcs by its rational support below \(Q_0=Y^{o(1)}\), Poisson and rapid decay at distance at least \(2P/(Q_0Y)\). Therefore, when the one possible real term is absent or controlled, it suffices to show
\[
 \int_{\alpha\notin\mathfrak M,\ (\log Y)^{-a}<|U(\alpha)|<1-\eta}
      |S(\alpha)|^2|U_*|^{2h}|V|^{2\ell}|U|^{2h'}\,d\alpha
 \ll Y/\log^{A_1}Y
\]
for some fixed \(A_1>0\) at a fixed budget. Comparing the model's lower coefficient by Parseval gives a slightly smaller log power for the prime exceptions, and a unit shift handles even inputs. The countermodel in SHORT_INTERVAL_BARRIER.md preserves prime estimates even on very short intervals while retaining positive exceptional density for every fixed budget. Thus a replacement for the intermediate-band bound must use more than these ordinary one-dimensional prime-distribution statistics.

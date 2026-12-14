# A02 — what the standard estimates do not imply

## A power-saving obstruction for a precise input package

**PROVED.** There is a single subset \(\mathcal P'\subset\mathcal P\) retaining the following inputs of the circle method for the actual primes, but with no power-saving exceptional-set bound at any fixed budget:

1. The prime number theorem and Siegel–Walfisz bounds with arbitrary logarithmic savings, and the Bombieri–Vinogradov estimates with arbitrary logarithmic savings (the removed primes' contribution to the latter is \(O_A(x/\log^A x)\) for **all** \(Q\le x^{1/2}\)).
2. The exponents in Vaughan's additive bound, allowing arbitrary power slack in the estimate: for each \(\delta>0\) and every reduced \(a/q\) with \(|\alpha-a/q|\le q^{-2}\), \(q\le x\),
\[
 \left|\sum_{p\le x,\,p\in\mathcal P'}(\log p)e(\alpha p)\right|\ll_\delta x^\delta(xq^{-1/2}+x^{4/5}+\sqrt{xq}).
\]
3. All upper sieve bounds for positive correlations of primes, and the two-limit qualitative density conclusion of Gallagher. No claim that \(\mathcal P'\) retains the explicit formula or any asymptotic for dense collections of specified shifts.

For every fixed \(k\) and all sufficiently large \(j\), nevertheless
\[
 E_k^{\mathcal P'}(N_j)\ge N_j\exp(-C\sqrt{\log N_j}).\tag{B1}
\]
In particular, these inputs with power slack alone are not enough to deduce an \(x^{1-\delta(k)}\) bound. The test does **not** rule out deducing a logarithmic saving from such inputs, and it does not apply to the genuine explicit formula for \(\Lambda\).

**Proof.** For \(j\ge4\) let \(L_j=2^j\), \(N_j=2^{L_j}-1\), and \(H_j=\lfloor N_j\exp(-\sqrt{L_j})\rfloor\). For each \(s\le N_j\) of binary weight \(\le j\), delete the primes in the interval \([N_j-H_j-s,N_j-s]\). At every stage there are at most \((L_j+1)^j\) such intervals. A shift of weight \(\le j\) is at most \(2^{L_j}-2^{L_j-j}\); hence all deletion intervals lie above \(2^{L_j-j-1}\) for large \(j\). Discard finitely many initial stages if necessary. Every \(n\in[N_j-H_j,N_j]\) is now exceptional at budget \(j\): any representation at that budget yields \(p=n-s\) in a deleted interval. Keeping all stages proves (B1).

For intervals that meet \([1,x]\), the starting-stage lower bound implies \(L_j-j-1\le \log_2 x\), hence \(L_j=O(\log x)\), \(j=O(\log\log x)\), and \(N_j\le2^{j+2}x\). There are at most \(M(x)=\exp(O((\log\log x)^2))\) such intervals in total. Their lengths are all \(\ll x\exp(-c\sqrt{\log x})\): for \(N_j\le\sqrt x\) use the trivial length; otherwise use \(N_j\le2^{j+2}x\) and \(L_j\gg\log x\). A single interval of length \(H\) contains at most \(H/q+2\) integers in any progression modulo \(q\). Therefore, if \(D\) is the discarded set,
\[
 \sum_{q\le Q}\max_{(a,q)=1}\max_{t\le x}\sum_{\substack{p\in D,\,p\le t\\p\equiv a\bmod q}}\log p
 \ll M(x)\log x\left(xe^{-c\sqrt{\log x}}\log(2Q)+Q\right).
\]
For \(Q\le x^{1/2}\) this is \(O_A(x/\log^A x)\) for every fixed A. This also proves the same scale for the total deletion weight (take \(Q=1\)) and individual progressions (the bound for a single \(q\) is \(\ll M(x)\log x(xe^{-c\sqrt{\log x}}/q+1)\), so the usual relative logarithmic savings for polylogarithmic \(q\) are retained).

After intersecting the deletion intervals with \([1,x]\) and taking their union, write the union as at most \(M(x)\) disjoint integer intervals. A prime exponential sum over each is a difference of two prime prefix sums. The Vaughan bound for the actual primes (remove prime powers) holds with right-hand side \(O((xq^{-1/2}+x^{4/5}+\sqrt{xq})\log^4(2x))\) uniformly for endpoints \(y\le x\): for endpoints \(y<q\), the trivial bound is dominated by \(\sqrt{xq}\log(2x)\). Summing the interval bounds and using \(M(x)\log^4(2x)=x^{o(1)}\) proves assertion 2. Upper sieve bounds carry over by positivity. At fixed \(k\), the number of inputs through \(x\) whose coverage could be changed is at most the number of deletions times \(\sum_{i\le k}\binom{1+\lfloor\log_2 x\rfloor}{i}\). The product is \(o(x)\) by the deletion bound with arbitrary \(A\). Thus all fixed-budget lower and upper densities of the representation set are identical for \(\mathcal P\) and \(\mathcal P'\). ∎

This extends the prior sparse-deletion test: that test makes a subpolynomial number of deletions and defeats an eventual uniform budget. Here the exceptional blocks have \(x^{1-o(1)}\) elements, yet the stated averaged and pointwise prime bounds survive.

## Why an exponential near-extremal large-value estimate loses entropy

**PROVED.** Let \(U_L=L^{-1}\sum_{j=1}^{L}e(2^j\alpha)\). If the binary block of digits numbered 2 through \(L+1\) has at most \(b\) ones, then
\[
 1-\Re U_L\le \frac{2\pi}{L}\sum_{j=1}^L\{2^j\alpha\}\le \frac{2\pi(b+1)}L.
\]
Indeed each one in the specified block is counted with total weight at most 1 in the sum of fractions; the total possible tail is less than 1. Thus for fixed \(0<\eta<1/10\), all cylinders with \(b\le\lfloor\eta L/(4\pi)\rfloor\) ones lie in \(\{|U_L|\ge1-\eta\}\) when \(L\) is large enough. Their measure is at least \(2^{-L}\binom{L}{\lfloor\eta L/(4\pi)\rfloor}\). Stirling's formula gives \(2^{-L(1-H_2(\eta/(4\pi))+o(1))}\), so the entropy loss is \(\gg\eta\log(1/\eta)\) as \(\eta\downarrow0\). Together with the upper bound in QUANTITATIVE.md this gives its order for the **whole circle**. It is not a lower bound for the high set intersected with minor arcs: these cylinders might favor rational neighborhoods. It explains the cost of using the whole-circle measure as a black box in Vaughan's high-set estimate.

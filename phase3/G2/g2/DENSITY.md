# G2: density version of the covering problem (average over n, L² over moduli)

Labels: PROVED / CHECKED / HYPOTHESIS. Date 2026-12-13.

## Setting

Let \(\mathcal Q\) be a finite set of odd primes and \(P=\prod_{q\in\mathcal Q}q\). Let \(V=\prod_{q\in\mathcal Q}(1-1/q)\).

For \(K\ge1\) let \(a=(a_1,\dots,a_K)\) be Haar-distributed on \(\hat{\mathbb Z}^K\), and \(s(a)=\sum_i2^{a_i}\). Define the local density
\[
D(r)=V^{-1}\Pr_a\bigl[(r-s(a),P)=1\bigr],\qquad r\in\mathbb Z/P\mathbb Z .
\]
This is F1's \(D_z\) when \(\mathcal Q=\{3\le q\le z\}\).

Notation:
- \(T_e=\operatorname{ord}_e2\);
- \(\varphi_e(\xi)=T_e^{-1}\sum_{j<T_e}e(\xi2^j/e)\);
- \(c_e=\prod_{q\mid e}(q-1)^{-2}\);
- \(w(e)=\prod_{q\mid e}(q-2)^{-1}\).

## Theorem V (exact variance identity; PROVED)

For \(r\) uniform mod \(P\): \(\mathbb E D=1\) and
\[
\mathbb E D^2-1=\sum_{e\mid P,\ e>1}c_e\sum_{\substack{\xi\bmod e\\ \operatorname{supp}\xi=e}}|\varphi_e(\xi)|^{2K}\ \ \ge0 .
\]
Every term is nonnegative.

*Proof.*
- For fixed \(a\), \(r-s(a)\) is uniform mod \(P\). So \(\mathbb E D=1\).
- \(\mathbb E D^2=V^{-2}\mathbb E_{a,a'}\prod_q(1-\nu_q/q)\), where \(\nu_q=1\) if \(q\mid s-s'\) and \(\nu_q=2\) otherwise. This equals \(\mathbb E_{a,a'}\prod_q(1+h_q(s-s'))\) with
  \[
  h_q(x)=-(q-1)^{-2}+q(q-1)^{-2}\mathbf 1_{q\mid x}.
  \]
- \(h_q\) has mean 0 and Fourier coefficient \((q-1)^{-2}\) at every \(\xi\ne0\). So \(\prod_{q\mid e}h_q(x)=c_e\sum_{\operatorname{supp}\xi=e}e(\xi x/e)\).
- Finally, \(\mathbb E_{a,a'}e(\xi(s-s')/e)=|\mathbb E_ae(\xi s(a)/e)|^2=|\varphi_e(\xi)|^{2K}\). ∎

**Lemma P (Parseval).** \(\sum_{\xi\bmod e}|\varphi_e(\xi)|^2=e/T_e\). Hence the \(e\)-term is at most \(c_e\,(e/T_e)\,\eta_e^{2K-2}\le w(e)\eta_e^{2K-2}/T_e\), where \(\eta_e=\max_{\operatorname{supp}\xi=e}|\varphi_e(\xi)|\le1\). This uses \(c_e e=\prod q/(q-1)^2\le w(e)\).

**Lemma R (Romanoff; report.md, nearby-primes section).** \(\sum_{e\text{ odd squarefree}}w(e)/T_e<\infty\).

## Corollary 1 (profinite: the covering measure tends to 0 as \(K\to\infty\); PROVED)

Let \(D^{(K)}_\infty=\lim_zD_z\), which exists a.s. and in \(L^2\) (F1, Step 3). Then:
- \(\operatorname{Var}D^{(K)}_\infty=\Delta_K:=\sum_{e>1}c_e\sum_{\operatorname{supp}\xi=e}|\varphi_e(\xi)|^{2K}\), summed over all odd squarefree \(e\);
- \(\Delta_K\le\sum_{e>1}w(e)\eta_e^{2K-2}/T_e<\infty\);
- \(\Delta_K\downarrow0\) as \(K\to\infty\). Each term decreases in \(K\) and tends to 0, since \(|\varphi_e(\xi)|<1\) for \(\xi\not\equiv0\) (because \(2\in\langle2\rangle\)). Lemma R supplies the domination.

By Cantelli's inequality,
\[
\boxed{\ \Pr_r\bigl(D^{(K)}_\infty(r)=0\bigr)\le\frac{\Delta_K}{1+\Delta_K}\ }
\]
and in particular \(\pi_{\rm cov}(K)\le\Delta_K/(1+\Delta_K)\).

**With F1, Theorem 1(b) (conditional on UHL⁺).** The upper density of odd \(n\) that are not \(p+(\le K\) powers\()\) is at most \(\Delta_K/(1+\Delta_K)\). This is an explicit number for each \(K\) (numerics below).

## Corollary 2 (actual \(n\), box exponents; PROVED for the primes up to \((\log X)^3\))

Let \(n\in[X,2X]\) and \(H=\lfloor\log_2(X/4K)\rfloor\). Let \(a\) be uniform in \([0,H)^K\) and \(\mathcal Q\) the odd primes \(\le(\log X)^3\). Put \(D_X(n)=V^{-1}\Pr_a[(n-s(a),P)=1]\). Then
\[
\#\{n\in[X,2X]:D_X(n)<1/2\}\le(4\Delta_K+o(1))X .
\]
*Proof.*
- The fundamental lemma applies with \(z=(\log X)^3\) and level \(X^{1/2}\), in dimension 1 for the first moment and dimension \(\le2\) for the second. So both moments over \(n\) equal the uniform-mod-\(P\) moments up to \(1+o(1)\), uniformly in \(s,s'\).
- The box law changes \(\varphi_e\) by at most \(2T_e/H\). Terms with \(T_e>H\) total \(\le(2/H)\prod_{q\le(\log X)^3}(1+1/(q-2))=o(1)\).
- Dominated convergence gives \(\limsup_X\operatorname{Var}\le\Delta_K\). Apply Chebyshev. ∎

For \(K\ge K_4\), the atom-lemma budget, the primes \(q>(\log X)^3\) with order \(\le H\) cost \(o(V)\) for every \(n\) (SLL §2). So for all but \((4\Delta_K+o(1))X\) values of \(n\), at least \(V/4\) of the \(K\)-power family avoids **every** prime of order \(\le\log_2n\).

## Theorem F (fixed \(K\): density zero reduces to a Romanoff sum with a head; PROVED reduction)

Let \(M=\operatorname{lcm}(1..Y)\). The head is \(\{q: d_q\mid M\}=\{q\mid2^M-1\}\); the tail is every other odd prime. For a tail prime \(q\), let \(t_q=\operatorname{ord}_q(2^M)\ge2\), and for squarefree tail \(e\), \(t_e=\operatorname{lcm}_{q\mid e}t_q\). Define
\[
S(Y)=\sum_{e>1\text{ squarefree, tail}}\frac{w(e)}{t_e} .
\]
Assume \(K\) is a budget for which every head class has a surviving exponent tuple. Uniform congruence avoidance gives this for \(K\ge K_{\rm univ}\); for \(K=3\) it is checked through \(10^4\). Then
\[
\Pr\bigl(D^{(K)}_\infty=0\bigr)\le\frac{S(Y)}{1+S(Y)}\quad\text{for every such }Y .
\]
Hence \(S(Y)\to0\) implies \(\Pr(D^{(K)}_\infty=0)=0\) at that **fixed** \(K\). Under UHL⁺ (F1), almost every odd \(n\) is then \(p+K\) powers.

*Proof.*
1. Condition on the head class \(r_0\). Head survival has positive probability, so the conditional law \(\mu_{r_0}\) on \(a\bmod M\) is defined.
2. \(D_\infty=(\text{positive head factor})\cdot D_{\rm tail}\), where \(D_{\rm tail}\) is the tail density under \(\mu_{r_0}\). Over uniform \(r_{\rm tail}\) (the tail primes are coprime to the head), \(\mathbb E D_{\rm tail}=1\).
3. Theorem V holds verbatim with \(\varphi_e\) replaced by \(\psi_e(\xi)=\mathbb E_{\mu}e(\xi s(a)/e)\). Positivity holds because \(\mu\otimes\mu\) is symmetric.
4. Given \(a\bmod M=\beta\), each \(2^{a_i}\bmod e\) is uniform on the coset \(2^{\beta_i}\langle2^M\rangle\), of size \(t_e\). Jensen and Parseval on the coset give \(\sum_{\operatorname{supp}\xi=e}|\psi_e|^2\le e/t_e\). So \(\operatorname{Var}D_{\rm tail}\le S(Y)\).
5. Apply Cantelli. ∎

No Fourier decay is needed here, neither for concentrated moduli nor for the clique lemma (CL). The \(1/t_e\) weight from Parseval does all the work.

**Single-prime part (PROVED).** \(\sum_{q\text{ tail}}w(q)/t_q\le C(\log Y)^4/Y\).

*Proof.*
- Use \(\sum_{q:d_q=d}1/q\le(1+\log d)/d\).
- Write \(d=tg\) with \(g=\gcd(d,M)\mid M\).
- \(\sum_{g\mid M}(1+\log g)/g\ll(\log Y)^2\).
- Admissibility: every prime \(\ell\le Y\) dividing \(t\) forces \(\ell^{v_\ell(M)}>Y/\ell\) to divide \(g\), which costs \(\ell/Y\).
- \(t\) with all prime factors \(>Y\) has \(t>Y\).
- Summing \(\sum_t(1+\log t)/t^2\) under these constraints gives \(\ll(\log Y)^2/Y\). ∎

**Multi-prime part.** HYPOTHESIS (CHECKED numerically, one code: code/romanoff_head.py, primes \(\le2\cdot10^6\), \(t_e\le2\cdot10^5\), exact Möbius over \(t\)):

| \(Y\) | 1 | 2 | 4 | 6 | 10 | 15 | 20 |
|---|---|---|---|---|---|---|---|
| \(S(Y)\) | 0.937 | 0.393 | 0.167 | 0.132 | 0.0495 | 0.0392 | 0.0302 |
| single-prime part | 0.709 | 0.332 | 0.151 | 0.122 | 0.0477 | 0.0382 | 0.0296 |

The multi-prime share is \(\le4\%\) for \(Y\ge10\).

*Heuristic.* The prime mass per order \(d\) is \(\approx1/(\varphi(d)\log d)\), not the proved \((\log d)/d\). With that, \(R(\tau)=\sum_{t_q\le\tau}1/q=O(1)\) and \(S(Y)\ll(\log Y)^{O(1)}/Y\).

*What blocks a proof.* The proved per-order bound loses \((\log d)^2\) when exponentiated over cliques (\(\prod(1+w)\)). A Mertens-type bound loses \(Y/\log Y\).

## Numerics for \(\Delta_K\) (CHECKED lower bounds; all terms \(\ge0\))

Single primes \(q\le2\cdot10^4\), exact via FFT (code/delta_K.py):

| \(K\) | 2 | 3 | 4 | 5 | 6 | 8 |
|---|---|---|---|---|---|---|
| \(\Delta_K\) (single primes) | 0.04314 | 0.01023 | 0.00250 | 0.00062 | 0.00015 | 0.00001 |

Pairs \(e=q_1q_2\le3\cdot10^5\) with \(q_i\le600\) (exact FFT mod \(e\)):

| \(K\) | 2 | 3 | 4 | 5 | 6 | 8 |
|---|---|---|---|---|---|---|
| pair terms | 0.01067 | 0.00231 | 0.00055 | 0.00014 | 0.00003 | 0.000002 |
| \(\Delta_K\ge\) (singles + pairs) | 0.0538 | 0.0125 | 0.0030 | 0.00075 | 0.00019 | 0.000012 |

Triples and larger \(e\) add more, so these are **lower bounds** on \(\Delta_K\). Pairs added about 23%; extrapolating, \(\Delta_3\approx0.015\)–\(0.02\) (HEURISTIC). Consistency check with F1's Monte Carlo for \(k=3\) (median 0.987, 5% quantile 0.815, 1% quantile 0.752) gives a standard deviation of about 0.1, i.e. \(\operatorname{Var}\approx0.01\)–\(0.02\).

The tail from primes \(>2\cdot10^4\) is \(\le\sum_{q>2\cdot10^4}w(q)\eta_q^{2K-2}/d_q\), negligible at these sizes (heuristic, not bounded rigorously).

**Reading (HEURISTIC until \(\Delta_K\) has a rigorous upper bound).** If \(\Delta_3\le0.02\), then under UHL⁺ at most 2% of odd \(n\) fail with 3 powers, and in the local model the set of \(r\) killed at \(K=3\) has measure \(\le2\%\). A rigorous upper bound needs \(\eta_e\) bounds on the uncomputed \(e\) (Lemma P plus Lemma R tails). That is a finite computation plus an explicit Romanoff tail; it has not been done.

## The open core, stated precisely

- **(OC-pointwise)** NC_K for **every** \(n\) with a fixed head needs G1's cluster lemma: Fourier decay \(\max_{\operatorname{supp}\xi=e}|\varphi_e(\xi)|\le e^{-\varepsilon}\) for concentrated moduli \(e\mid2^T-1\) with \(e>T^{1/\delta}\). No mass argument avoids it (CLIQUE §6).
- **(OC-density)** Density zero at a fixed \(K\ge K_{\rm univ}\) needs only \(S(Y)\to0\). This is a purely arithmetic Romanoff-type statement, with the single-prime part proved and the multi-prime part checked numerically.

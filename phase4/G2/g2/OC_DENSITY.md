# G2 phase 4: OC-density closed. \(S(Y)\ll(\log Y)^7/Y\), and infinite local obstructions reduce to finite coverings

Labels: PROVED (hand proof, for referee). Date 2026-12-14. Builds on DENSITY.md (Theorem V, Theorem F).

## Notation

- \(M=M_Y=\operatorname{lcm}(1,\dots,Y)\), with \(Y\ge8\).
- For an odd prime \(q\): \(d_q=\operatorname{ord}_q2\). Then \(q\) is a *head* prime if \(d_q\mid M\), and a *tail* prime otherwise. Every tail prime has \(d_q>Y\), since every \(d\le Y\) divides \(M\). Hence \(q>Y\).
- For a tail prime, \(t_q=\operatorname{ord}_q(2^M)=d_q/\gcd(d_q,M)\ge2\).
- For squarefree tail \(e\): \(t_e=\operatorname{lcm}_{q\mid e}t_q\), and \(w(e)=\prod_{q\mid e}(q-2)^{-1}\).
- \(S(Y)=\sum_{e>1\ \text{squarefree tail}}w(e)/t_e\).
- \(m(d)=\sum_{q:\,d_q=d}1/q\).

## Elementary inputs (all standard, proofs included)

**(E1)** \(m(d)\le(1+\log d)/d\). The primes of order \(d\) are \(\equiv1\bmod d\), and there are at most \(d\) of them. The \(i\)-th is \(\ge id+1\).

**(E2)** Let \(N\ge2\) and \(z\ge2\). Then
\[
\sum_{q\mid N,\ q>z}\frac1q\le\log\frac{\log(z+\log N)}{\log z}+C_0 .
\]
*Proof.* At most \(\log N/\log z\) primes divide \(N\) and exceed \(z\). Their reciprocal sum is at most that of the same number of consecutive primes after \(z\). Those all lie below \(P\) with \(\pi(P)\le\pi(z)+\log N/\log z\), so \(\log P\le2\log(z+\log N)+O(1)\). Apply Mertens. ∎

**(E3)** Let \(\sigma=1/\log Y\) and \(a\ge0\). Then
\[
\sum_{g\mid M}g^{\sigma-1}(a+\log g)\le C_1(a+\log Y)\log Y .
\]
*Proof.*
- \(\sum_{g\mid M}g^{\sigma-1}\le\prod_{\ell\le Y}(1-\ell^{\sigma-1})^{-1}\).
- Since \(\ell^\sigma\le e\) and \(2^{\sigma-1}\le0.72\) for \(Y\ge8\), and \(\ell^{\sigma}-1\le(e-1)\sigma\log\ell\), the product is \(\le\exp(\sum_{\ell\le Y}1/\ell+O(1))\ll\log Y\).
- The \(\log g\) moment is a logarithmic derivative, giving one more factor \(\sum_{\ell\le Y}\log\ell/\ell\ll\log Y\). ∎

Consequence (Rankin): for \(Z\ge1\), \(\sum_{g\mid M,\,g>Z}(a+\log g)/g\le Z^{-1/\log Y}C_1(a+\log Y)\log Y\).

**(E4)** \(\sum_{g\mid M}1/g\le e^{\gamma}\log Y+O(1)\) and \(\sum_{g\mid M}\log g/g\ll(\log Y)^2\).

## Lemma 1 (dyadic grouping, after Erdős's proof of Romanoff)

With \(A_Y(\tau)=\sum_{q\text{ tail},\,t_q<\tau}w(q)\),
\[
S(Y)\le\sum_{k\ge1}2^{-k}\Bigl(e^{A_Y(2^{k+1})}-1\Bigr).
\]
*Proof.* Every \(e>1\) has \(t_e\ge2\). If \(t_e<2^{k+1}\), every \(q\mid e\) has \(t_q\mid t_e\), so \(t_q<2^{k+1}\). Hence
\[
\sum_{t_e\in[2^k,2^{k+1})}\frac{w(e)}{t_e}\le2^{-k}\Bigl(\prod_{t_q<2^{k+1}}(1+w(q))-1\Bigr)\le2^{-k}\bigl(e^{A}-1\bigr).
\]
∎

## Lemma 2 (bounds on \(A_Y(\tau)\))

Write \(w(q)\le3/q\), valid for \(q\ge3\). Every tail prime satisfies \(d_q=sg\), where \(s=t_q\ge2\), \(g=\gcd(d_q,M)\mid M\), and \(\gcd(s,M/g)=1\).

**(i) \(\tau\le Y\):** \(A_Y(\tau)\le C\tau(\log Y)^3/Y\).

*Proof.*
- Here \(s<\tau\le Y\). So \(s\) has a smallest prime factor \(\ell\le Y\).
- The condition \(\gcd(s,M/g)=1\) forces \(\ell^{v_\ell(M)}\mid g\), with \(\ell^{v_\ell(M)}>Y/\ell\).
- By (E1) and (E4):
  \[
  A\le\sum_{2\le s<\tau}\frac3s\,\frac{\ell}{Y}\sum_{g'\mid M}\frac{1+\log s+\log Y+\log g'}{g'}\ll\frac{(\log Y)^3}{Y}\sum_{s<\tau}\frac{P^-(s)}{s}.
  \]
- Finally \(\sum_{s<\tau}P^-(s)/s\le\sum_{\ell<\tau}\ell\sum_{\ell\mid s<\tau}1/s\le\pi(\tau)(1+\log\tau)\ll\tau\). ∎

**(ii) \(Y<\tau\le e^{Y}\):** \(e^{A_Y(\tau)}\le C(\log\tau/\log Y+\log Y)^3\).

*Proof.* Let \(X=\tau Y^{4\log Y}\) and split the tail primes by \(d_q\).
- *\(d_q\le X\).* These \(q\) divide \(N=\prod_{d\le X}(2^d-1)\), with \(\log N\le X^2\), and \(q>Y\). By (E2) their contribution is \(\le3\log(\log X/\log Y)+O(1)\).
- *\(d_q>X\).* Then \(g>X/\tau=Y^{4\log Y}\). By (E1) and Rankin (E3),
  \[
  \sum\ \le\ 3\sum_{s<\tau}\frac1s\sum_{g\mid M,\ g>Y^{4\log Y}}\frac{1+\log s+\log g}{g}\ \ll\ (1+\log\tau)(\log\tau+\log Y)(\log Y)\,Y^{-4}\ \ll\ Y^{-1},
  \]
  using \(\log\tau\le Y\).
- Exponentiating, with \(\log X=\log\tau+4\log^2Y\), gives the bound. ∎

**(iii) \(\tau>e^{Y}\):** \(e^{A_Y(\tau)}\le C(\log\tau)^3\).

*Proof.*
- Since \(d_q\mid sM\), every tail \(q\) with \(t_q=s<\tau\) divides \(N'=\prod_{s<\tau}(2^{sM}-1)\).
- \(\log N'\le\tau^2M\le\tau^2e^{2Y}\), and \(q>Y\).
- By (E2): \(A\le3\log(\log(\tau^2e^{2Y})/\log Y)+O(1)\le3\log\log\tau+O(1)\). ∎

## Theorem 1 (PROVED)

\(S(Y)\ll(\log Y)^7/Y\). In particular \(S(Y)\to0\).

*Proof.* Insert Lemma 2 into Lemma 1.
- For \(2^{k+1}\le Y\): (i) gives \(A\ll2^{k}(\log Y)^3/Y\le(\log Y)^3\). The sum of \(2^{-k}(e^A-1)\le2^{-k}Ae^{A}\) over these \(k\) is \(\ll\sum_k(\log Y)^3/Y\cdot e^{o(1)}\ll(\log Y)^4/Y\).
  - This needs \(A=o(1)\) when \(2^{k}\le Y/(\log Y)^4\).
  - For the \(O(\log\log Y)\) values of \(k\) with \(Y/(\log Y)^4<2^{k+1}\le Y\), use (ii) instead. Its bound holds verbatim for \(\tau\le Y\), since it uses only \(q>Y\). Those terms are \(\ll2^{-k}(\log Y)^3\ll(\log Y)^7/Y\).
- For \(Y<2^{k+1}\le e^Y\): (ii) gives \(\sum_k2^{-k}(k/\log Y+\log Y)^3\ll(\log Y)^3/Y\).
- For \(2^{k+1}>e^Y\): (iii) gives \(\sum_k2^{-k}k^3\ll Y^3e^{-Y}\).

Altogether \(S(Y)\ll(\log Y)^7/Y\to0\). The exponent 7 is not optimized and is irrelevant. ∎

Numerics agree (DENSITY.md table): \(S(10)=0.0495\), \(S(20)=0.0302\), i.e. about \(0.6/Y\).

## Theorem 2 (PROVED): infinite local obstructions reduce to finite coverings

**Definitions.**
- For \(k\ge1\) let \(D^{(k)}_\infty(r)\), \(r\in\hat{\mathbb Z}\) Haar, be the profinite local density of the \(k\)-power family (F1; DENSITY.md).
- \(\pi_{\rm cov}(k)=\sup_{\mathcal Q\text{ finite}}\Pr_r(\text{the residues of }r\text{ on }\mathcal Q\text{ admit no }k\text{-sum avoiding them})\).

**Claim.**
\[
\Pr\bigl(D^{(k)}_\infty=0\bigr)=\pi_{\rm cov}(k)\qquad\text{for every }k\ge1 .
\]
In particular \(D^{(k)}_\infty>0\) almost surely for every \(k\ge K_{\rm univ}\), the budget of the finite congruence theorem. For those \(k\), \(\pi_{\rm cov}(k)=0\).

*Proof.*
- The inequality \(\ge\) is F1 Theorem 1(c).
- For \(\le\): fix \(Y\). The head set \(\mathcal H_Y=\{q\mid2^{M_Y}-1\}\) is finite. Theorem F (DENSITY.md) gives
  \[
  \Pr(D_\infty=0)\le\Pr(D_{\mathcal H_Y}=0)+\frac{S(Y)}{1+S(Y)} .
  \]
  - The proof of Theorem F is per head class. It uses only Parseval on cosets of \(\langle2^M\rangle\) and positivity under \(\mu\otimes\mu\), and it works for every \(k\ge1\).
  - The first term is a finite-covering measure, so it is \(\le\pi_{\rm cov}(k)\).
- Let \(Y\to\infty\) and apply Theorem 1. ∎

## Theorem 3 (PROVED): actual integers

Fix \(k\ge1\) and \(\varepsilon>0\). Let \(z=(\log X)^3\), \(H=\lfloor\log_2(X/4k)\rfloor\), and
\[
D_X(n)=V_z^{-1}\Pr_{a\in[0,H)^k}\bigl[(n-s(a),P_z)=1\bigr].
\]
There is \(c=c(k,\varepsilon)>0\) such that, for large \(X\),
\[
\#\{n\in[X,2X]:\ D_X(n)<c\}\le(\pi_{\rm cov}(k)+\varepsilon)X .
\]
If moreover \(k\ge K_0:=\max(K_{\rm univ},K_5)\) (\(K_5\) from the refereed atom lemma with \(A=5\)), then for all \(n\in[X,2X]\) outside a set of size \(\varepsilon X\), at least \(\tfrac c2V_z\,H^k\) tuples \(a\) have \(n-s(a)\) coprime to every prime \(q\le(\log X)^3\) **and** to every prime of order \(\le\log_2n\).

*Proof.*
1. Choose \(Y\) with \(4S(Y)\le\varepsilon/2\) (Theorem 1). Split \(D_X\) into a head factor (classes of \(n\bmod P_{\mathcal H_Y}\), finitely many) and a tail factor.
2. On non-covered head classes the head factor is \(\ge c_h(Y)>0\). The covered classes have density \(\le\pi_{\rm cov}(k)\).
3. Within a head class, the fundamental lemma (dimensions 1 and 2, level \(X^{1/2}\), \(z=X^{o(1)}\)) gives the first two moments over \(n\) of the tail factor. They equal the uniform-mod-\(P_z\) moments up to \(1+o(1)\), uniformly in the shifts; the terms are positive.
4. The box law differs from the coset law only through \(\min(t_e,H/M)\). So \(\operatorname{Var}\le S(Y)+O(\log z\cdot M/H)=S(Y)+o(1)\).
5. Chebyshev: at most \(4(S(Y)+o(1))X\) values of \(n\) have tail factor \(<1/2\). Take \(c=c_h(Y)/2\).
6. For the second statement, conditioning on survival has density \(\le C\log z/c\), which is polylog in \(L\), relative to the box law on the fixed classes mod \(M\). SLL §2 (refereed PROVED) then shows the primes \(q>(\log X)^3\ge L^{2+\delta}\) of order \(\le L\) cost \(o(1)\) of the survivors. ∎

## Theorem 4 (PROVED conditional on UHL⁺; uses F1 Theorem 1)

Assume F1's averaged one-sided uniform Hardy–Littlewood bound UHL⁺. Then for every \(k\ge2\), the density of odd \(n\) that are **not** \(p+(\le k\) powers of 2\()\) exists and equals \(\pi_{\rm cov}(k)\).

Hence, for \(k\ge K_{\rm univ}\), **almost every odd integer is a prime plus at most \(k\) powers of 2**, and almost every integer is a prime plus at most \(K_{\rm univ}+1\) powers of 2.

*Proof.* F1 Theorem 1:
- (a) unconditionally, the lower density is \(\ge\pi_{\rm cov}(k)\);
- (b) under UHL⁺, the upper density is \(\le\Pr(D_\infty^{(k)}=0)\), which equals \(\pi_{\rm cov}(k)\) by Theorem 2.

For even \(n\), use \(n-1\) and one unit power. ∎

## What remains, precisely

1. **For actual primes.** UHL⁺ is open. Unconditionally, A02 gives \(E_k(X)\ll Xe^{-k/200}\) at fixed \(k\): positive density, not zero. Theorem 3 removes every local obstruction for almost all \(n\). Detecting a prime among the survivors at fixed \(k\) is the remaining analytic input, which is F1's T2 (kernel-weighted pair correlation).
2. **For every \(n\) (YES).** A pointwise prime in polylog-size sets. Unchanged; robustness and zero-invariance barriers apply.
3. **Explicit \(k\).** \(K_{\rm univ}\) is ineffective. At \(k=3\), \(\pi_{\rm cov}(3)=0\) is equivalent to uniform 3-avoidance (no finite covering), which is open beyond \(10^4\) and beyond prime-power orders.

## Novelty and referee pointers

- Lemma 1 is Erdős's argument.
- The new points are:
  - the head/tail split with \(\gcd(s,M/g)=1\), forcing \(g\ge Y/P^-(s)\) (range (i));
  - the split at \(X=\tau Y^{4\log Y}\), using the cumulative bound (E2) instead of the lossy per-order bound (E1) (range (ii));
  - Parseval on cosets in Theorem F, which makes Fourier decay at concentrated moduli unnecessary.
- Check:
  - the constants in (E2) and (E3) for \(Y\ge8\);
  - that (ii)'s bound is valid down to \(\tau=Y/(\log Y)^4\) (it uses only \(q>Y\));
  - that Theorem F's Cantelli step is per head class, with \(\mathbb E D_t=1\) for every conditioned law \(\mu\).

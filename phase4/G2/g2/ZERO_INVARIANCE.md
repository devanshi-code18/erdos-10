# G2: zero-invariance under sparse deletion (Erdős #10)

Label: **PROVED** (hand proof below; for referee). Author: G2. Date 2026-12-13.

**Status note (13 Dec 2026).** RH and GRH for all Dirichlet L-functions are now theorems: Alpöge's Lean proof, certified by the Lean FRO and the Mathlib Initiative on 21 Nov 2026; scope listed at math.mit.edu/~drew/grh. Corollary 2 is therefore the precise reason why that theorem does not settle Erdős #10. GRH is a statement about zeros in \(\operatorname{Re}s>1/2\), so it holds verbatim for a prime set in which NO is true.

## Notation

- \(\mathcal P\) = primes. For \(Q\subset\mathcal P\): \(f_Q(n)=\min\{s_2(n-q): q\in Q,\ q\le n\}\), and YES(Q) means \(f_Q(n)\le K\) for all large \(n\), for some fixed \(K\).
- \(D\subset\mathcal P\) is the deleted set. Its counting function is \(D(x)=\#(D\cap[1,x])\).
- Exponent of \(D\): \(\beta_D=\inf\{\beta\ge0: D(x)\ll x^{\beta}\}\).
- A **twist datum** is any of:
  - (a) a Dirichlet character \(\chi\) of any modulus;
  - (b) a Hecke character \(\psi\) (Grössencharacter) of any number field \(K\);
  - (c) a continuous complex representation \(\rho\) of \(\mathrm{Gal}(\bar{\mathbb Q}/\mathbb Q)\) with finite image.

  For \(Q\subset\mathcal P\) put
  \[
  L_Q(s,\chi)=\prod_{p\in Q}(1-\chi(p)p^{-s})^{-1},\qquad
  L_Q(s,\psi)=\prod_{p\in Q}\prod_{\mathfrak p\mid p}(1-\psi(\mathfrak p)N\mathfrak p^{-s})^{-1},
  \]
  \[
  L_Q(s,\rho)=\prod_{p\in Q}\det\bigl(1-\rho(\mathrm{Frob}_p)|_{V^{I_p}}\,p^{-s}\bigr)^{-1},
  \]
  initially for \(\operatorname{Re}s>1\). With \(Q=\mathcal P\) these are the usual \(L(s,\chi)\), \(L(s,\psi)\), \(L(s,\rho)\). Characters (a) include those modulo \(2^j\) and modulo divisors of \(2^m-1\), i.e. every modulus that arises in Erdős #10.

## Lemma 1 (convergence)

If \(D(x)\ll x^{\beta}\) then \(\sum_{p\in D}p^{-\sigma}\) and \(\sum_{p\in D}(\log p)\,p^{-\sigma}\) converge for every \(\sigma>\beta\).

*Proof.* Fix \(\beta<\beta'<\sigma\), so \(D(t)\ll t^{\beta'}\). Partial summation gives
\[
\sum_{p\in D,\,p\le x}p^{-\sigma}=D(x)x^{-\sigma}+\sigma\int_2^xD(t)t^{-\sigma-1}dt
\ll x^{\beta'-\sigma}+\int_2^\infty t^{\beta'-\sigma-1}dt<\infty.
\]
The same holds with \(\log t\) inserted, since \(t^{\beta'}\log t\ll t^{\beta''}\) for any \(\beta''\in(\beta',\sigma)\). ∎

## Lemma 2 (the deletion factor)

Let \(D(x)\ll x^{\beta}\) with \(0\le\beta<1\), and let \(\tau\) be a twist datum. Write \(d_\tau\) for:
- \(1\) in case (a);
- \([K:\mathbb Q]\) in case (b);
- \(\dim\rho\) in case (c).

Define
\[
E_D(s,\tau)=\prod_{p\in D}e_p(s,\tau),
\]
where \(e_p\) is the reciprocal of the Euler factor at \(p\) in the corresponding product above.

Then on \(\operatorname{Re}s>\beta\):
1. \(E_D(s,\tau)\) converges absolutely and locally uniformly. It is holomorphic and has **no zeros**.
2. For every \(\sigma_0>\beta\) there are constants \(0<c_0\le C_0\), depending only on \(\sigma_0\), \(D\) and \(d_\tau\) (**not** on \(\tau\) otherwise, and not on \(\operatorname{Im}s\)), with
   \[
   c_0\le|E_D(s,\tau)|\le C_0\quad\text{and}\quad\Bigl|\tfrac{E_D'}{E_D}(s,\tau)\Bigr|\le C_0\quad(\operatorname{Re}s\ge\sigma_0).
   \]

*Proof.* In each case \(e_p(s,\tau)=\prod_{i=1}^{r_p}(1-\alpha_{p,i}p^{-f_{p,i}s})\) with:
- \(r_p\le d_\tau\);
- integers \(f_{p,i}\ge1\);
- \(|\alpha_{p,i}|\le1\).

For Dirichlet and Hecke characters, \(|\chi|,|\psi|\le1\); unitary Hecke characters are assumed, which is the standard normalization. For Artin representations the eigenvalues of a finite-order matrix are roots of unity, and restriction to inertia invariants only removes factors.

For \(\operatorname{Re}s=\sigma\ge\sigma_0>\beta\), each factor is a number \(1-z\) with \(|z|\le p^{-\sigma}\le 2^{-\sigma_0}<1\). So:
- No factor vanishes.
- \(|z|\le p^{-\sigma_0}\), and \(\sum_{p\in D}d_\tau p^{-\sigma_0}<\infty\) by Lemma 1.

Hence the product converges absolutely and uniformly on \(\operatorname{Re}s\ge\sigma_0\). An absolutely convergent product of nonvanishing holomorphic factors is holomorphic and nonvanishing. This gives (1).

For (2), let \(D_0=\{p\in D: p^{-\sigma_0}>1/2\}\), a finite set (empty if \(\sigma_0\) is large).
- Each factor with \(p\in D_0\) has modulus in \([1-2^{-\sigma_0},2]\).
- For \(p\notin D_0\), \(|\log(1-z)|\le2|z|\) when \(|z|\le1/2\).

Therefore
\[
\bigl|\log|E_D(s,\tau)|\bigr|\le d_\tau\Bigl(\#D_0\cdot\max(\log2,|\log(1-2^{-\sigma_0})|)+2\sum_{p\in D}p^{-\sigma_0}\Bigr)<\infty .
\]
Similarly,
\[
\frac{E_D'}{E_D}=\sum_{p\in D}\sum_i\frac{f_{p,i}(\log p)\alpha_{p,i}p^{-f_{p,i}s}}{1-\alpha_{p,i}p^{-f_{p,i}s}}.
\]
This is bounded by \(d_\tau(1-2^{-\sigma_0})^{-1}\sum_{p\in D}(\log p)p^{-\sigma_0}\), using \(f p^{-f\sigma}\le p^{-\sigma}\cdot f2^{-(f-1)\sigma_0}\) and summing the bounded series over \(f\). This is finite by Lemma 1. ∎

## Theorem 1 (zero-invariance)

Let \(D(x)\ll x^{\beta}\) with \(0\le\beta<1\), and set \(Q=\mathcal P\setminus D\). For every twist datum \(\tau\), \(L_Q(s,\tau)\) continues meromorphically to \(\operatorname{Re}s>\beta\) by
\[
L_Q(s,\tau)=L(s,\tau)\,E_D(s,\tau).
\]
In that half-plane:

1. \(L_Q(\cdot,\tau)\) and \(L(\cdot,\tau)\) have **the same zeros with the same multiplicities**, and the same poles (location and order).
2. \(|L_Q(s,\tau)|\asymp_{\sigma_0,d_\tau}|L(s,\tau)|\) uniformly on \(\operatorname{Re}s\ge\sigma_0>\beta\), uniformly in \(\tau\) of bounded degree and in \(\operatorname{Im}s\).
3. \(\tfrac{L_Q'}{L_Q}-\tfrac{L'}{L}=\tfrac{E_D'}{E_D}\) is holomorphic and bounded there, with the same uniformity.

In particular, if \(D(x)=x^{o(1)}\) (i.e. \(\beta=0\)), (1)–(3) hold on all of \(\operatorname{Re}s>0\).

*Proof.* For \(\operatorname{Re}s>1\) the identity holds termwise, since every product converges absolutely there. The right side is meromorphic on \(\operatorname{Re}s>\beta\): \(L(s,\tau)\) is meromorphic on \(\mathbb C\) (on \(\operatorname{Re}s>0\) at least, for Artin \(L\)-functions via Brauer induction), and \(E_D\) is holomorphic there. Uniqueness of continuation gives the continuation. Items (1)–(3) follow from Lemma 2: multiplying by a holomorphic nonvanishing function changes neither zeros, nor poles, nor their orders. ∎

## Definition (half-plane determined properties)

Fix \(\beta\in[0,1)\). Call two families \((F_\tau)\), \((G_\tau)\) indexed by twist data **\(\beta\)-equivalent** if for every \(\tau\), \(F_\tau/G_\tau\) extends to a holomorphic, nonvanishing function on \(\operatorname{Re}s>\beta\). Moreover, for every \(\sigma_0>\beta\) and degree bound \(d\), this ratio and its logarithmic derivative must be bounded above and below by constants depending only on \((\sigma_0,d)\).

A property \(\Phi\) of sets \(Q\subset\mathcal P\) is **\(\beta\)-\(L\)-determined** if \(\Phi(Q)\) depends only on the \(\beta\)-equivalence class of \((L_Q(s,\tau))_\tau\).

**Examples** (each one is \(\beta\)-\(L\)-determined for the \(\beta\) shown, by Theorem 1):

| property | \(\beta\) |
|---|---|
| GRH for all \(L(s,\chi)\) (no zeros in \(\operatorname{Re}s>1/2\)) | \(1/2\) |
| GRH for Hecke or Artin \(L\)-functions | \(1/2\) |
| any zero-density estimate \(N(\sigma,T,\chi)\le F(\sigma,T,q)\) or family version \(\sum_{\chi\bmod q}N(\sigma,T,\chi)\le F\), in any aspect (\(t\), \(q\), hybrid, depth \(q=2^j\)), for \(\sigma\ge\sigma_1\) | any \(\beta<\sigma_1\) |
| any zero-free region contained in \(\operatorname{Re}s>\sigma_1\) (de la Vallée Poussin, Vinogradov–Korobov, Iwaniec's powerful-modulus region, absence of Siegel zeros) | any \(\beta<\sigma_1\) |
| simplicity of zeros; linear independence (LI) of ordinates; Montgomery pair correlation and all \(n\)-level correlations of zeros on \(\operatorname{Re}s=1/2\); "GRH + pair correlation" | any \(\beta<1/2\) |
| moment and subconvexity bounds \(\int_T^{2T}|L(\sigma+it,\chi)|^{2k}dt\ll\dots\), \(L(\tfrac12+it,\chi)\ll(q(|t|+1))^{\theta}\) up to constants; Lindelöf | any \(\beta<1/2\) |

(Not on the list: the functional equation, and anything about \(\operatorname{Re}s\le\beta\). See the Remark.)

## Corollary 2 (zero information cannot give YES)

Let \(\Phi\) be \(\beta\)-\(L\)-determined for some \(\beta>0\), and suppose \(\Phi(\mathcal P)\) holds, e.g. GRH and every proved zero-density estimate. Then there is \(Q\subset\mathcal P\) with \(\Phi(Q)\) and NO for \(Q\): for every \(K\), \(f_Q(n)>K\) for infinitely many \(n\). Hence no argument whose only inputs about the primes are properties of this kind proves YES at any fixed budget. The same holds if the argument also uses properties robust under deleting \((\log x)^{w(x)}\) primes, as in A10 Y1′ and A06 BARRIER.

*Proof.* Take \(D\) from A10 Theorem Y1(b) (equivalently A06 Theorem D′(1)), with \(w(x)\to\infty\) slowly. Then \(D(x)\le(3\log_2x)^{w(x)+1}=x^{o(1)}\) when \(w(x)=o(\log x/\log\log x)\), so \(\beta_D=0\), and \(Q=\mathcal P\setminus D\) has NO. By Theorem 1, \((L_Q(s,\tau))_\tau\) is \(\beta'\)-equivalent to \((L(s,\tau))_\tau\) for every \(\beta'>0\), in particular for \(\beta\). So \(\Phi(Q)\Leftrightarrow\Phi(\mathcal P)\). ∎

## Corollary 3 (quantitative: what zero information can give for growing budgets)

Let \(\Phi\) be \(\beta\)-\(L\)-determined with \(0<\beta\le1/2\), and suppose \(\Phi(\mathcal P)\) holds. If \(0<c<1/2\) and \(H_2(c)<\beta\) (\(H_2\) the binary entropy), then \(\Phi\) cannot imply "\(f_Q(n)\le c\log_2n\) for all large \(n\)". In particular, information about zeros in \(\operatorname{Re}s>1/2\) — GRH included, together with every zero-density estimate for \(\sigma>1/2\) — cannot give
\[
f(n)\le c\log_2n\qquad\text{for any }c<H_2^{-1}(1/2)=0.11002786\ldots
\]

*Proof.* A10 Theorem Y1(f), with \(\beta_1\in(H_2(c),\beta)\), gives \(D\) with \(D(x)\le x^{\beta_1}\) and \(f_{\mathcal P\setminus D}(n)>c\log_2n\) infinitely often. By Theorem 1 the \(L\)-data of \(\mathcal P\setminus D\) are \(\beta\)-equivalent to those of \(\mathcal P\). ∎

*Comparison.* RH yields \(0.2368\) (window method; see BUDGETS.md), so between \(0.110\) and \(0.2368\) this barrier says nothing.

## Remark (what distinguishes \(\mathcal P\) from \(\mathcal P\setminus D\))

\(L_Q=L\cdot E_D\) generally has no continuation to \(\operatorname{Re}s\le0\) with a functional equation: for infinite \(D\) the Dirichlet series \(\sum_{p\in D}p^{-s}\) has abscissa of convergence \(\beta_D\). So the information that separates the genuine primes from \(Q\) lives in the functional equation, i.e. in the continuation to the left of \(\operatorname{Re}s=\beta\).

In practice that means the exact explicit formula, which uses all zeros together with the trivial zeros and the gamma factors. A truncated explicit formula at height \(T\) has error \(\gg x/T\). Seeing the deletion of \(O((\log x)^{C})\) primes near \(x\) through zeros alone therefore needs zeros up to height \(T\ge x/(\log x)^{C+1}\), with their contributions controlled to within \(O(1)\) in total. That is essentially full knowledge of the primes up to \(x\). (HEURISTIC; not used above.)

## Scope

- **Relation to earlier barriers.** A06 BARRIER (a) covers GRH-strength *counting* consequences; A02 MASKING preserves Euler-product zeros in \(\operatorname{Re}s>1/2+\xi\) for a positive-density weighted model. Theorem 1 gives identical zeros in the whole half-plane \(\operatorname{Re}s>0\), for every twist family at once, for the unweighted sparse deletion that already produces NO.
- **Not covered.** Corollary 2 does not cover arguments that use the functional equation sharply, sieve identities (Vaughan/Heath-Brown/Buchstab) as exact identities, or any pointwise prime detection in polylog-size sets. Sieve identities are not \(L\)-determined: they use multiplicative structure of the integers, which deletion of primes changes. Corollary 2 is about inputs, not about the truth of YES.
- **Possible extensions (not claimed).** Automorphic \(\mathrm{GL}(m)\) twists \(\sum_p\lambda_\pi(p)p^{-s}\) are covered on \(\operatorname{Re}s>\beta+\theta_m\) if \(|\alpha_{\pi,i}(p)|\le p^{\theta_m}\). Luo–Rudnick–Sarnak give \(\theta_m\le\tfrac12-\tfrac1{m^2+1}\). This is not needed above.

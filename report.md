# Erdős Problem #10

::: {.lede}
**Research report · 12 December 2026**

A fixed number of powers of two gives prime representations for a positive fraction of the integers in every fixed arithmetic progression. A pointwise guarantee for every sufficiently large integer remains open.
:::

## The question

For an integer \(n\ge2\), let
\[
f(n)=\min_{\substack{p\le n\\p\ \text{prime}}}\operatorname{wt}_2(n-p),
\]
where \(\operatorname{wt}_2\) counts the ones in binary. Erdős #10 asks whether \(f(n)\) is eventually bounded by a constant. The definition permits \(2^0=1\) and repeated powers. Carrying repeated powers into the next bit shows that the minimum number of terms equals binary weight. [Problem statement](https://www.erdosproblems.com/10)

## Results

**Uniform congruence avoidance.** There is an even integer \(K\) such that, for every finite set \(P\) of odd primes and any forbidden residues \(r_p\bmod p\), some \(K\) positive exponents satisfy
\[
\sum_{i=1}^K 2^{a_i}\not\equiv r_p\pmod p
\qquad\text{for every }p\in P.
\]
The proof establishes existence of \(K\). The same \(K\) works independently of the size and choice of \(P\). Adding multiples of the least common multiple of the orders of \(2\) makes the exponents distinct if desired.

**Prime representations in progressions.** Every infinite arithmetic progression of positive integers contains arbitrarily large numbers that are a prime plus at most \(K+1\) powers of two. To see the link, adjust the target by \(1\) if needed to make it odd. Select \(K\) even powers using the theorem at the odd prime factors of the progression modulus. Subtracting their sum leaves a reduced residue class. Dirichlet's theorem supplies arbitrarily large primes in that class. The unit term accounts for the possible parity adjustment.

**Bounded powers and a growing set of divisors.** Fix any \(B>1\). There are constants \(J_B\) and \(c_B>0\) such that, for every sufficiently large odd \(n\), a sum \(s\le n/2\) of at most \(J_B\) even powers leaves \(n-s\) free of prime factors up to \(c_B(\log\log n)^B\). The same conclusion for even inputs follows with one unit term, using \(n-1\). There is also an exact period consequence. For any integer \(1\le T\le\log_2(n/(2K))\), one can keep each of the \(K\) exponents in \([1,T]\) and make \(n-s\) coprime to \(2^T-1\).

**Three powers with explicit scope.** Three distinct positive exponents suffice when every \(p\in P\) has prime-power multiplicative order for \(2\). Three distinct positive exponents also suffice for arbitrary assignments at all odd primes through \(10{,}000\), by an exact integer and rational certificate. The Lean certificate proves the finite statement through \(37\).

**Nearby prime representations in progressions.** A single fixed budget works for a positive fraction of each fixed progression in every sufficiently large interval \([X,2X]\), with the prime within \(\exp(\sqrt{\log X})\) of the input. Allowing a wider window produces many distinct nearby prime remainders. [Theorem and proof](#nearby-primes-in-every-progression)

**Exact minimum budgets.** Lean verifies that \(208{,}730{,}613{,}375\) needs three powers and its successor needs four. [Certificate](#an-explicit-pair-of-minimum-budgets)

**Pairwise coprime remainders for every large input.** With one fixed budget, every sufficiently large \(n\) has many pairwise coprime odd remainders whose prime factors all exceed \(\lfloor\exp(c\sqrt{\log\log n})\rfloor\). The proof avoids every prime whose order for \(2\) is at most this cutoff. [Theorem and proof](#pairwise-coprime-remainders-with-a-larger-cutoff) · [Earlier pointwise sieve](#a-larger-pointwise-sieve-with-bounded-exponents)

**First minimum budget four.** Two exhaustive checks give \(1{,}117{,}175{,}146\) as the first input requiring four powers. Lean proves the exact budget at that input and its predecessor. Four powers suffice through \(2^{35}\) by exhaustive computation. [Search and proof](#the-first-integer-requiring-four-powers)

## Lean verification

::: {.verification}
**Lean 4.10.0 · standard library only · trust level 0**

The six proof modules compile from clean sources. The audit shows only standard Lean foundational axioms for the checked results. The finite certificates use kernel reduction via <code>decide</code>.
:::

| Statement checked in Lean | Exact scope |
|---|---|
| [Block amplification and the polylogarithmic equivalence](lean/Erdos10.lean) | An exception at budget \(h+d\) forces at least \(w^d\) distinct exceptions at \(h\) whenever \(2^{wd}\le n\) and \(w>0\). Eventual fixed-budget coverage is equivalent to a polylogarithmic exception bound at some fixed budget. |
| [Positive representatives for a common period](lean/Erdos10.lean) | Exponents reduce to \([1,T]\) with the same length and the same shift residue. The new shift is at most \(K2^T\). |
| [Parity lift and the exceptional prime \(2\)](lean/Applications.lean) | A failure for two powers at \(n\equiv31\bmod 32\) forces a failure for three at \(n+1\). The proof checks the obstruction \(30\bmod32\) for at most three powers. |
| [Arithmetic progression and Mersenne consequences](lean/Applications.lean) | The progression deduction takes finite congruence avoidance and Dirichlet's theorem as premises. The Mersenne deduction takes finite congruence avoidance as a premise. |
| [Three powers through \(37\)](lean/FiniteCertificate.lean) | One triple of distinct positive exponents avoids arbitrary independent residues at every odd prime through \(37\). Lean verifies the covering data and the proof that the checker implies the statement. |
| [Exact minimum budgets at two consecutive integers](lean/ExplicitExceptions.lean) | The checker excludes budgets two and three, respectively, and verifies representations at the next budgets, including primality of the shared prime. |
| [Exact budgets at \(1{,}117{,}175{,}145\) and \(1{,}117{,}175{,}146\)](lean/FirstFour.lean) | Lean proves both exact minima. The two exhaustive C++ programs check the earlier range. |
| [Pairwise coprime remainders](lean/CoprimeRemainders.lean) | An exact greatest-common-divisor identity for two remainders, and coprimality for any block of exponents under finite Mersenne avoidance. |

The complete uniform congruence theorem, the nearby-prime density result, and the pointwise sieve estimates have conventional proofs below. The analytic inputs are cited and the Boolean approximation used for the coprime remainder theorem is derived in its proof. The general prime-power-order result has a conventional proof and a small exact enumeration. The cutoff at \(10{,}000\) uses the supplied C++ and Python checker.

### How to reproduce the verification

Download the proof source bundle and run the script with Lean 4.10.0. It builds in a temporary directory, checks all imported modules at trust level 0, and prints the axiom audit. [Lean bundle](lean-proofs.zip) · [Checker script](lean/check.sh) · [Axiom declarations checked](lean/Audit.lean) · [Recorded verification output](lean/verification.txt)

~~~bash
unzip lean-proofs.zip
bash lean/check.sh /path/to/lean
~~~

The finite Lean proof uses 16 bundles of eight triples. For each of the \(1{,}155\) combined residues at \(3,5,7,11\), Lean checks that an entire bundle avoids the four residues. Each of the seven additional primes can exclude at most one member of that bundle because its eight residues are distinct there. At least one triple survives. The source also checks that the prime list covers every odd prime at most \(37\).

## The remaining gap

The congruence theorem can choose exponents as large as their common period. An input \(n\) has only \(O(\log n)\) usable exponent positions. The bounded-exponent sieve respects this limit and controls prime divisors up to \(\lfloor\exp(c\sqrt{\log\log n})\rfloor\). It gives a growing pairwise coprime subfamily of candidate remainders. To certify an individual remainder by trial division would require excluding its prime divisors up to its square root. [Composite blocks with disjoint factors](#long-blocks-of-composite-coprime-remainders)

The exceptional-set formulation gives a second target. Let \(E_h(X)\) count integers at most \(X\) that fail at budget \(h\). Proving \(E_h(X)=O((\log X)^A)\) for any fixed \(h,A\) would settle the problem. Lower-density estimates tolerate much larger exceptional sets. The sparse-deletion construction below shows why ordinary averaged distribution estimates are insensitive to the shifts of an individual input.

A pointwise approach can target primes of size comparable to the input. If the conjecture holds at budget \(h\), one additional power suffices to force \(p\ge c_hn\). More powers force many separated prime remainders. To pursue this route, bound failures within the translated families of subtractions \(n-s\) with \(s\) a sum from disjoint exponent intervals. If \(n\) fails at the larger budget, every member of such a family fails at the smaller one. [Comparable-prime criterion](#a-comparable-prime-criterion)

**Any eventual budget must be at least four.** Ding, Sun, and Zhao construct \(X^{1-o(1)}\) odd composite failures through \(X\) for two powers. These failures also exclude one power because a positive even power splits into two equal powers. An odd-prime representation of the even successor with three powers would use a unit bit, whose removal would give a representation of the odd input with at most two. The prime \(2\) can account for only \(O((\log X)^3)\) successors. [Ding, Sun, and Zhao, proof of Theorem 1.1](https://arxiv.org/html/2607.05357v1#S3) · [Independent construction](#an-independent-construction-of-lower-budget-exceptions)

## Proof guide

The modular proof writes \(d(p)=\operatorname{ord}_p(2)\) and exposes the prime-power coordinates of the exponent period in increasing order. Each congruence becomes decided at the largest prime factor of \(d(p)\). A Fourier moment bound controls one congruence when its order is small relative to \(p\). When the order is large, joint Fourier bounds control pairs of congruences sharing the same order coordinate. The proof slightly reweights each coordinate to avoid low-density sets of bad choices and bounds the total probability of failure by a summable series.

The bounded-exponent proof first fixes the congruences decided by small prime factors of \(d(p)\). It then adds powers whose exponents range over a short progression that leaves those congruences fixed. Fourier bounds for a bounded number of primes, followed by finite inclusion-exclusion, give the growing divisor cutoff.

## Proof of uniform congruence avoidance

The inputs are the proved subgroup exponential-sum estimate, Balog–Szemerédi–Gowers with polynomial bounds, and Plünnecke–Ruzsa. The distortion argument follows the method for covering systems. The two-prime step can use either Bourgain's estimate for arbitrary moduli or the derivation below using the prime-field version. [Prime-field estimate](https://arxiv.org/abs/2401.04756) · [Bourgain theorem for arbitrary moduli](https://arxiv.org/pdf/1509.03768#page=3) · [Covering systems](https://arxiv.org/abs/1307.0874)

### Bounds for one order

For an odd prime $p$, let $d=d(p)\ge2$. Every prime of order $d$ divides $2^d-1$ and is $1$ modulo $d$. There are at most $d$ such primes, and ordering them increasingly therefore gives

$$\sum_{p:d(p)=d}\frac1p\le\frac{1+\log d}{d}.\tag{1}$$

For every fixed $A>2$ there is an even $K_A$ and a constant $C_A$ such that, for even $K\ge K_A$, every additive atom of the sum of $K$ independent uniform elements of arbitrary cosets of a subgroup $H\subset\mathbb F_p^*$ of size $d$ is at most

$$\frac1p+C_A d^{-A}.\tag{2}$$

For $p<d^{2A+2}$, the ordinary Bourgain–Glibichuk–Konyagin bound gives $|\widehat\mu(t)|\le C p^{-\eta_A}$ for $t\ne0$, where $\mu$ is uniform on $H$. Use this bound at a fixed $K_A$ with $K_A\eta_A>A$ and use monotonicity of each Fourier power at larger $K$. This gives a normalized absolute Fourier moment at most $1/p+C_A d^{-A}$. Hölder transfers the bound to arbitrary cosets, because scaling a coset representative permutes frequencies.

For $p\ge d^{2A+2}$, the same moment without the $1/p$ term follows from the flattening argument below.

1. Let $\nu=\mu^{*m}$ and $L=\|\nu\|_2^{-2}\in[d,d^A]$. All measures use counting normalization except for the Fourier average over $\mathbb F_p$. A failure of flattening is $\|\nu*\nu\|_2\ge d^{-\delta}\|\nu\|_2$. Truncate to the $H$-invariant set $U=\{x:d^{-4\delta}/L\le\nu(x)\le d^{4\delta}/L\}$. The low part has $\ell^2$ norm at most $d^{-2\delta}\|\nu\|_2$ and the high part has $\ell^1$ mass at most $d^{-4\delta}$. Young's inequality shows that, for $d$ sufficiently large in terms of the fixed $\delta$, the middle-part self-convolution has $\ell^2$ norm at least $d^{-\delta}\|\nu\|_2/2$.
2. Since $\nu|_U\le d^{4\delta}1_U/L$, $E(U)=\|1_U*1_U\|_2^2\ge d^{-18\delta}L^3/4$. Also $|U|\le Ld^{4\delta}$ by its lower weight cutoff and $|U|\ge 4^{-1/3} Ld^{-6\delta}$ by $E(U)\le|U|^3$. The Balog–Szemerédi–Gowers theorem gives $B\subset U$ with $n=|B|\ge d^{-C\delta}L$ and $|B-B|\le d^{C\delta}n$, for an absolute constant $C$ and sufficiently large $d$.
3. Cauchy–Schwarz applied to the $H$-dilates of $B$ inside $U$ gives $d^{-1}\sum_{h\in H}|B\cap hB|\ge n^2/|U|$. At least $dn/(2|U|)$ values of $h$ satisfy $|B\cap hB|\ge n^2/(2|U|)$. Taking $B\cap hB$ as the intermediate set in the Ruzsa triangle inequality shows $|B-hB|\le 2d^{2C\delta}(|U|/n)n$ for these $h$. Thus there are at least $d^{1-O(\delta)}$ initial scalars with $|B-hB|\le d^{O(\delta)}n$.
4. If $|B-B|\le Dn$ and $|B-aB|,|B-bB|\le Rn$, the same property holds for $a+b$, $a-b$, $ab$ and $a^{-1}$, with $R$ replaced by a fixed polynomial in $R,D$, when the inverse is defined. For addition use Ruzsa covering to put $-aB\subset X_a+(B-B)$ and $-bB\subset X_b+(B-B)$ with $|X_a|,|X_b|\le R$. Then $|B-(a+b)B|\le R^2|3B-2B|\le R^2D^5n$ by Plünnecke–Ruzsa. Negating the cover similarly handles $-a$. For multiplication use $aB$ as intermediate in the Ruzsa triangle, and inversion follows by scaling. The scalar $1$ has bound $Dn$.
5. Starting with the above scalar set $S$, either $(S-S)/(S-S)$ fills $\mathbb F_p$ or some $\xi$ in that ratio set satisfies $\xi+1\notin(S-S)/(S-S)$, because $1$ generates the additive group. In the latter case $|S+(\xi+1)S|=|S|^2$. Each such step uses a bounded number of the scalar operations in the preceding paragraph. For at most $J_A$ steps, with $J_A$ independent of $\delta$ once $|S|\ge d^{1/2}$, this gives at least $n^2$ eligible scalars. Here $n\le d^{A+4\delta}$ and $p\ge d^{2A+2}$. Every resulting scalar has $|B-hB|\le d^{C_A'\delta}n$.
6. For any set of at least $n^2$ scalars, one has at most $2n^2$ collisions in $B-hB$ for at least one $h$. For each $h$ there are $n^2$ diagonal collisions, and every quadruple with distinct entries from the second factor determines at most one $h$. Then Cauchy–Schwarz forces $|B-hB|\ge n^2/2$, contradicting the bound in step 5 if the fixed $\delta$ is sufficiently small in terms of $A$. Thus $L$ increases by a factor of at least $d^{2\delta}$ at every convolution doubling while $L\le d^A$. After a fixed number of doublings this yields $\|\mu^{*m}\|_2^2\le d^{-A}$, which is the normalized absolute Fourier moment of order $2m$. The bounded values of $d$ are covered by increasing $C_A$.

### The small order factors

Fix $A=4$, and call $p$ dense if $p<d(p)^{10}$. Call the remaining primes sparse. Choose a large constant $Q$ later and let $\rho_Q$ be the product of $1-1/p$ over all odd primes whose orders have all prime factors at most $Q$. For $Q$ sufficiently large,

$$\rho_Q\gg (\log Q)^{-2}.\tag{3}$$

To see this, set $x=\exp((\log Q)^2)$ and $\sigma=1/\log Q$. The sparse reciprocal sum over all orders is at most $\sum_{d\ge2}d^{-9}$. For dense $p>x$ the corresponding orders exceed $x^{1/10}$, so by (1) their contribution is bounded by

$$\sum_{\substack{d>x^{1/10}\\P^+(d)\le Q}}\frac{1+\log d}{d}\ll \sigma^{-1}x^{-\sigma/10}\prod_{\ell\le Q}(1-\ell^{-1+2\sigma})^{-1}=o(1).$$

Here and below $\ell$ indexes primes in products. The Euler product is $(\log Q)^{O(1)}$ by $\ell^{2\sigma}\le e^2$ and Mertens. The primes at most $x$ give a product at least the Mertens product over all such primes, which proves (3).

Let $P$ be any finite set of odd primes and $r_p$ arbitrary residues. Sample $K$ exponent residues independently and uniformly modulo the least common multiple of the relevant orders. The event for $p$ is $A_p=\{\sum_i2^{a_i}=r_p\pmod p\}$. For fixed $Q$ choose a cutoff $D$ such that, over all $Q$-smooth orders $d>D$, the sum of (2) is below $\rho_Q/4$. This is possible by (1) and the convergence of the smooth Euler products at any fixed positive exponent. Over the fixed set of all primes of $Q$-smooth order at most $D$, the random walk given by summing independent powers is uniformly mixing on the additive CRT ring, since its one-draw support contains consecutive residues $1,2$. Choose a fixed even $K\ge K_A$ so its total variation distance from uniform is below $\rho_Q/4$. The resulting bound holds uniformly for every subset of these primes and every assignment of forbidden residues, by projection. For this comparison one may enlarge the sampling modulus to include all orders in the fixed head. Projection back to the coordinates for the primes in $P$ leaves their distribution unchanged. The probability of avoiding every $A_p$ with $Q$-smooth $d(p)$ is therefore at least $\rho_Q/2$. Condition on this event in the small prime-power coordinates. Its density relative to their original law is at most $2/\rho_Q$.

### The remaining layers

Write the sample space as a product over order primes $q$, with coordinate $(\mathbb Z/q^{v_q}\mathbb Z)^K$ where $v_q=\max_{p\in P}\nu_q(d(p))$. The small coordinates $q\le Q$ use the conditioned law above. A dense prime $p$ with $d(p)=q^j u$ and $P^+(u)<q$ belongs to layer $q$, where $P^+(u)$ is the largest prime factor of $u$ and $P^+(1)=1$. For $q>Q$, let $f_p$ be the conditional probability of $A_p$ for a uniform next coordinate given the smaller coordinates. Let $\alpha_q$ be the conditional probability of the union of the layer's dense events. Then $\alpha_q\le\sum_p f_p$ over the layer.

Given the history with bad fraction $\alpha$, choose the $q$ coordinate using the following conditional density relative to uniform. Put $\delta_q=q^{-1/4}$. If $\alpha\le\delta_q$, choose uniformly among the good values. Otherwise put density $1/(1-\delta_q)$ on good values and $(\alpha-\delta_q)/(\alpha(1-\delta_q))$ on bad values. The resulting bound on the probability of a bad value at this stage is

$$\mathbb E\frac{(\alpha_q-\delta_q)_+}{1-\delta_q}\le\frac{\mathbb E\alpha_q^2}{\delta_q(1-\delta_q)}.\tag{4}$$

Define $\theta(n)=\prod_{\ell\mid n,\,\ell>Q}(1-\ell^{-1/4})^{-1}$. Every nonnegative function of only the coordinate prime factors of $n$ has expectation under the resulting law at most $(2/\rho_Q)\theta(n)$ times its expectation under independent uniform coordinates. Indeed the conditional density bound at each later coordinate survives conditioning on any subset of the history, since a mixture of dominated laws is dominated by the same constant. Iterate on the function's coordinate set. The same bound applies to the history of any stage.

For uniform history the expected $f_p$ is $O(1/p)$ by the ordinary exponential-sum bound on the full order $d(p)$ of a dense prime. Pointwise, fixing the smaller coordinates gives each exponent one residue class modulo $u$. Uniform sampling modulo $q^{v_q}$ projects to uniform sampling modulo $q^j$. The one-draw laws are thus cosets of a subgroup of order $q^j$. By (2), $f_p\le 1/p+C_Aq^{-jA}$ pointwise. The diagonal is bounded by $\mathbb E f_p^2\ll p^{-1}(p^{-1}+q^{-A})$.

For two distinct dense primes $p,p'$ in layer $q$, write $d=q^j u$, $d'=q^{j'}u'$, $g=\gcd(u,u')$. To evaluate $\mathbb E f_p f_{p'}$, sample the history once and use independent uniform $q$ coordinates for the two primes. Each of the $K$ positions gives an independent uniform point in the multiplicative subgroup

$$\{(2^a\bmod p,2^b\bmod p')\colon a\bmod d,\ b\bmod d',\ a\equiv b\pmod g\}\subset (\mathbb Z/(pp')\mathbb Z)^*.$$

Its projections have orders $d>p^{1/10}$ and $d'>(p')^{1/10}$. The two-prime bound below gives a power saving $(pp')^{-\eta}$, up to a fixed constant, for an additive character nonzero in both components. Equivalently, these characters are primitive modulo $pp'$, and the subgroup has size at least $\max(d,d')>(pp')^{1/20}$, so Bourgain's arbitrary-modulus bound applies directly. For an additive character nonzero only at one prime, use its single-prime estimate. Fourier inversion then gives $\mathbb E f_p f_{p'}\ll 1/(pp')$ for even $K$ above a fixed threshold. All constants stay uniform at larger $K$ by monotonicity of absolute Fourier powers, so this lower bound on $K$ can be imposed before choosing $Q$.

Let $W_q=\sum_{p\ \mathrm{dense},\ P^+(d(p))=q}\theta(d(p))/p$. The distorted expectation of a pair costs at most $(2/\rho_Q)\theta(\operatorname{lcm}(u,u'))\le(2/\rho_Q)\theta(u)\theta(u')$. The diagonal only costs one such weight. Therefore

$$\mathbb E\alpha_q^2\ll\rho_Q^{-1}(W_q^2+q^{-A}W_q).$$

From (1) and $\theta(q)\le2$, the weighted layer mass satisfies

$$W_q\le\sum_{j\ge1}\frac{\theta(q)}{q^j}\sum_{u:P^+(u)<q}\frac{\theta(u)}u(1+j\log q+\log u)\ll\frac{(\log q)^3}{q}.$$

For the inner sum without the logarithm, the Euler product is $\prod_{\ell<q}(1-1/\ell)^{-1}(1+(\theta(\ell)-1)/\ell)\ll\log q$, since the extra factor product converges uniformly in $Q$ by $\theta(\ell)-1\le2\ell^{-1/4}$. Inserting $\log u$ costs at most a factor $O(\sum_{n<q}(\log n)/n)=O((\log q)^2)$ from the derivative of the prime-power geometric series.

By (3) and (4) the sum of the dense leaks is at most $C(\log Q)^2\sum_{q>Q}q^{1/4}(W_q^2+q^{-A}W_q)=o(1)$. For each sparse prime with layer $q>Q$, (2), $p\ge d^{10}$, and the marginal density bound give probability of $A_p$ at most $C\rho_Q^{-1}\theta(d)d^{-A}$. Using $\theta(d)\le d$, the bound $d$ on the number of primes of order $d$, and $A=4$, the sum of the sparse leaks is at most $C(\log Q)^2\sum_{d>Q}d^{-2}=o(1)$. Choose $Q$ so the two leak bounds sum to less than $1$, and then fix the even $K$ needed for the small order factors. The final probability that none of the forbidden congruences occurs is positive uniformly over $P$ and its residues. Choose positive exponent representatives by adding multiples of the sampling modulus.

### The two-prime bound from the ordinary prime-field estimate

Let $R=\mathbb F_p\times\mathbb F_{p'}$ with $p\ne p'$ and $N=pp'$. Let $H\subset R^*$ be a subgroup with $|\pi_1H|\ge p^{1/10}$ and $|\pi_2H|\ge(p')^{1/10}$, and $\mu$ its uniform measure. For each additive character nonzero in both components, $|\widehat\mu|\ll N^{-\eta}$ for an absolute $\eta>0$.

Assume $p\le p'$. If $p\le(p')^{1/20}$, conditioning on the first projection leaves in the larger field a uniform coset of the projection kernel. This kernel injects into the larger field and has size at least $|\pi_2H|/p\ge(p')^{1/20}$. The ordinary prime-field estimate bounds the conditional Fourier coefficient by a fixed negative power of $p'$, hence of $N$. Otherwise both prime factors are at least $N^{1/21}$. In the rest of the proof take fixed constants $\lambda=1/21$, $\kappa=\lambda/10$ so that $p,p'\ge N^\lambda$ and $|\pi_i H|\ge N^\kappa$.

First take a fixed number $m_0$ of additive convolutions so both marginals of $\nu=\mu^{*m_0}$ have atom bounds $O(1/p)$ and $O(1/p')$. This follows from the ordinary prime-field estimate, and remains true at all subsequent convolution doublings. Also $L=\|\nu\|_2^{-2}\ge|H|\ge N^\kappa$ throughout, by Young's inequality and $\|\mu\|_\infty=1/|H|$. Suppose $L\le N^{1-\gamma}$ for some fixed $0<\gamma<\kappa/2$, but $\|\nu*\nu\|_2\ge N^{-\delta}\|\nu\|_2$. Use the midlevel truncation and Balog–Szemerédi–Gowers argument from the one-order bound with $N$ in place of $d$. It gives an $H$-invariant set $U$ on which $\nu\ge N^{-4\delta}/L$, and $B\subset U$ with $n=|B|\ge L N^{-O(\delta)}$, $n\le LN^{4\delta}$ and $|B-B|\le nN^{O(\delta)}$. The marginal atom bounds imply that each fiber of $B$ over its $i$th coordinate has at most $nN^{O(\delta)}/p_i$ elements. For example its size is bounded by $O(LN^{4\delta}/p_i)$ by summing the lower bound for $\nu$ over the fiber.

The overlap argument produces a set $S\subset H$ of $|H|N^{-O(\delta)}$ scalars $h$ with $|B-hB|\le nN^{O(\delta)}$. Each projection of $S$ has size at least $N^{\kappa-O(\delta)}$, because a projection fiber of $H$ has size $|H|/|\pi_iH|$. Scalar closure still applies in $R$, using only inversion of units. In the multiplication step for a nonunit, the two Ruzsa covers from the one-order proof give $-abB\subset aX_b+(aB-aB)\subset aX_b+X_a-X_a+(2B-2B)$, so $|B-abB|\le R_0^3D^5n$ if $R_0n$ is the bound for $|B-aB|$ and $|B-bB|$ and $Dn$ bounds $|B-B|$. The other closure steps are unchanged.

Every element of $R$ is obtained from $S$ and $1$ by a bounded number of these operations, where the bound depends only on $\kappa$ once $\delta$ is small. To produce a nonzero zero divisor, start applying the ratio-set pivot to $S$. A nonzero nonunit difference supplies the desired element. If all such differences are units, the ratio pivot over $R$ works exactly as in a field, because $1$ generates the additive CRT group and every collision would give a ratio with a unit denominator. Thus one obtains a zero divisor from a full ratio set or after squaring the size a bounded number of times. Suppose the one obtained is $z=(0,z_2)$ with $z_2\ne0$. Choose $T\subset S$ with one representative per first coordinate, and let $T_0=T$ and $T_{j+1}=T+zT_j$. If the second projection is injective on $T_j$, then multiplication by $z$ preserves its cardinality, and the different first coordinates in $T$ separate the translates in $T_{j+1}$. Hence $|T_{j+1}|=|T||T_j|$. In boundedly many steps this forces a nonzero difference $y=(y_1,0)$. The unit inverse of $z+y$ gives the two idempotents $z/(z+y)=(0,1)$ and $y/(z+y)=(1,0)$. Project $S$ by each idempotent and apply the ratio pivot in each field. The inversion of a first-coordinate element $(a,0)$ with $a\ne0$ can be implemented by inverting $(a,1)$ and subtracting $(0,1)$, and similarly for the other coordinate. Each coordinate field becomes available in boundedly many steps, and addition gives all of $R$. Therefore $|B-sB|\le nN^{O(\delta)}$ for all $s\in R$.

Average the number of collisions in $B-sB$ over uniform $s\in R$. For two differences $x-x'$ and $y-y'$, when the second difference is nonzero in both coordinates the collision probability is $1/N$. When it is zero in both, the only collisions are the $n^2$ diagonal ones. When it is zero only in coordinate $i$, the first difference must also be zero in that coordinate. Thus those contributions are at most $(n\max\text{ fiber}_i)^2/p_j\ll n^4N^{O(\delta)}/(p_i^2p_j)$, where $j\ne i$. For $\delta$ small compared to $\lambda$, the total average is $O(n^2+n^4/N)$. By Cauchy–Schwarz, some $|B-sB|\gg\min(n^2,N)$. This contradicts the upper bound from scalar closure since $N^{\kappa-O(\delta)}\le n\le N^{1-\gamma+4\delta}$, upon choosing $\delta$ small in terms of $\kappa,\gamma,\lambda$.

Consequently $L$ grows by at least $N^{2\delta}$ at each convolution doubling until it exceeds $N^{1-\gamma}$. This takes a fixed number of steps. If $\nu=\mu^{*m}$ at this point, an additive character $t$ with both components nonzero has a full $H$-orbit of $|H|$ characters on which $\widehat\mu$ agrees by multiplicative invariance. Therefore

$$|H|\,|\widehat\mu(t)|^{2m}\le\sum_t|\widehat\mu(t)|^{2m}=N/L\le N^\gamma.$$

As $|H|\ge N^\kappa$ and $m$ is bounded, this gives the claimed power saving. Bounded values of $N$ are absorbed in the constant.

## Three powers for prime-power orders

If every order \(d(p)\) is a prime power, the theorem holds with \(K=3\). For a fixed odd prime base \(q\), two powers suffice for all orders \(q^a\). The Chinese remainder theorem merges choices across different order bases, since their periods are coprime. Prescribing the third exponent in an odd-base group and shifting each target by the value of that power lets the two-power result supply the other two exponents.

Write \(t=d(p)\), \(H=\langle2\rangle\subset\mathbb F_p^\times\), and \(\mu\) for the uniform measure on \(H\). The bound used for two draws is
\[
\mu^{*2}(c)\le p^{-1}+4t^{-4/3}\qquad(c\ne0).
\]
For \(p<t^{4/3}\), expand \(1_H\) into the average of the \(m=(p-1)/t\) multiplicative characters trivial on \(H\), extended by zero at zero. For \(c\ne0\), the count of pairs is the average of the corresponding Jacobi sums times unit phases. The pair of principal characters contributes \((p-2)/m^2\le t^2/p\). A single principal character gives the Jacobi sum \(-1\), and two nonprincipal characters with principal product give \(-\chi(-1)\), by the change of variable \(u\mapsto u/(1-u)\). The remaining Jacobi sums have magnitude \(\sqrt p\) by \(J(\chi,\psi)=G(\chi)G(\psi)/G(\chi\psi)\). This identity follows by grouping the product of the two Gauss sums by the sum of their arguments. A nonprincipal Gauss sum has magnitude \(\sqrt p\), by expanding its squared magnitude and grouping by the ratio of its arguments. Thus the two-draw probability is at most \(1/p+\sqrt{p}/t^2\).

For \(p\ge t^{4/3}\), count the normalized first coordinates \(X\) satisfying \(X^t=(1-X)^t=c^{-t}\). For \(t<27\) the count is at most \(t\). Otherwise put \(M=\lfloor t^{1/3}\rfloor\), \(A=M^2\), and \(D=\lfloor 7M^2/10\rfloor\). Take a polynomial of the form
\[
\Psi(X)=\sum_{0\le a<A,\ 0\le b,d<M}\lambda_{abd} X^{a+tb}(1-X)^{td}.
\]
For each \(0\le j<D\), multiplying \(\Psi^{(j)}\) by \(X^j(1-X)^j\) leaves, for each term, \(X^{tb}(1-X)^{td}\) times a polynomial of degree at most \(A-1+j\). Replace this factor by \(c^{-t(b+d)}\) and require every resulting coefficient to vanish. These are at most \(DA+D(D-1)/2<AM^2\) homogeneous linear conditions, so there is a nonzero vector of coefficients.

The polynomial is nonzero. In the least block \(b\) with a nonzero coefficient, divide out \(X^{tb}\), and change basis from \(X^a(1-X)^{td}\) to \((1-X)^{td+i}\) for \(0\le i<A\). Exponents \(td+i\) are distinct and less than \(p\), since \(A\le t\) and \(tM\le p\). The matrix of derivatives of orders \(0\) through \(AM-1\) at zero is invertible by the Vandermonde determinant for the falling factorial polynomials. Thus this block has vanishing order below \(AM\le t\). Later blocks cannot cancel it. Every counted \(X\) has multiplicity at least \(D<p\) in \(\Psi\). The root count is at most
\[
\frac{2t(M-1)+A-1}{D}\le \frac{180}{53}t^{2/3}+\frac{90}{53}<4t^{2/3}.
\]

If \(t=q^a\) for odd \(q\), then \(-1\notin H\), so two draws never give zero. The \(i\)-th prime of order \(t\) is at least \(2ti+1\), and the number of primes is at most \(t\log 2/\log(2t+1)\) by their product dividing \(2^t-1\). Use the trivial two-draw bound \(1/t\) or the bound just proved. The total bad probability at a single order is at most the smaller of
\[
U(t)=\frac{\log 2}{\log(2t+1)},\qquad
V(t)=\frac{1+\log t}{2t}+\frac{4\log 2}{t^{1/3}\log(2t+1)}.
\]
For \(q\ge5\), sum \(U\) for \(a=1,2\) and \(V\) for \(a\ge3\). Both functions decrease, so \(q=5\) bounds all cases. The three contributions \(U(5)+U(25)\), the reciprocal-prime tail, and the two-draw error tail are respectively below \(0.466,0.032,0.242\). For \(q=3\), there are at most \(1,1,2\) primes of orders \(3,9,27\), by comparing the product of the smallest possible primes \(2ti+1\) to \((2^t-1)/(2^{t/3}-1)\). The total is at most \(1/3+1/9+2/27\) there. Then \(U(81)<0.137\), and the two terms of the tail of \(V\) from \(t=243\) contribute below \(0.022,0.235\). In each case the sum is below \(1\).

For \(q=2\), three draws give, for every residue \(c\),
\[
\mu^{*3}(c)\le p^{-1}+4t^{-4/3}+t^{-2}.
\]
Averaging the two-draw bound over the third draw incurs at most \(t^{-2}\) from the single possible zero argument, since \(\mu^{*2}(0)=1/t\). For \(t=2^a\ge128\), the primes of order \(t\) divide \(2^{t/2}+1\) and are \(1\bmod 2t\), because \(p\equiv1\bmod8\) makes \(2\) a square modulo \(p\). Their count is at most \(0.51t\log 2/\log(2t+1)\). The tails of the three terms for \(a\ge7\) are below \(0.052,0.246,0.001\).

For clarity, the tail comparisons above use the following bounds with \(t_0=q^a\), for \(b\ge a\). The first is exact.
\[
\begin{split}
\sum_{b\ge a}\frac{1+\log(q^b)}{2q^b}
&=\frac1{2t_0}\left(\frac q{q-1}(1+\log t_0)+\frac q{(q-1)^2}\log q\right),\\
\sum_{b\ge a}\frac{4\log 2}{(q^b)^{1/3}\log(2q^b+1)}
&\le\frac{4\log 2}{t_0^{1/3}\log(2t_0+1)(1-q^{-1/3})},\\
\sum_{b\ge a}\frac{\log 2}{q^b\log(2q^b+1)}
&\le\frac{\log 2}{t_0\log(2t_0+1)}\frac q{q-1}.
\end{split}
\]
For the dyadic tail multiply the second and third bounds by \(0.51\). For \(t\le64\), the prime factors of the relevant Fermat numbers are \(3,5,17,257,65537,641,6700417\). Products and primality can be checked by integer multiplication and trial division. Enumerating the \(t^3\) ordered triples from \(H^3\) gives respective largest residue counts \(3,13,33,57,105,597,201\), with \(t=2,4,8,16,32,64,64\). The sum of these seven probabilities is \(86867/131072<0.663\). The total union bound in the dyadic case is below \(0.962\).

## Exact computation through 10,000

For every assignment of residues at all odd primes \(p\le 10{,}000\), some sum of three powers of two avoids every residue. The companion source files reproduce the exact arithmetic certificate. From the <code>exact</code> directory, compile `counts11.cc` with `c++ -std=c++17 -O3 counts11.cc -o counts11` and run `python3 check_cover.py`. [Checker](exact/check_cover.py) · [Peeling](exact/peel.py) · [Histograms](exact/counts11.cc) · [Checker bundle](exact-checker.zip) · [Recorded exact output](exact/verification.txt)

The checker works backwards through 281 removals of groups of primes. At each removal, choose one order-prime \(q\) and a threshold \(e\). All removed orders contain \(q\) to an exponent exceeding \(e\), and all remaining orders have exponent at most \(e\). Fix each chosen exponent modulo the least common multiple of all non-\(q\) parts of the orders and \(q^e\). Lift it freely in the \(q\) coordinate. For a removed prime of order \(t\), each of the three terms is now uniform on a coset of the same subgroup \(H\), of size \(d=q^{\nu_q(t)-e}\). The congruence at any previously avoided prime stays avoided. If \(d=2\), two cosets have at most one sum with two representations, at zero, and every other sum has at most one. Averaging against the third coset gives a probability bound \(3/8\). For general \(d\), the largest atom is at most both \(1/d\) and \(\sqrt{E(H)}/d^{5/2}\), where \(E(H)\) is the number of equal ordered pair sums from \(H\). The second bound follows by Cauchy–Schwarz on the two cosets' difference counts and then by Cauchy–Schwarz when averaging the pair-sum counts over the third coset. The sum of rational upper bounds is below \(1\) at every removal.

The 168 primes left by the removals include \(3,5,7,11\). Condition on avoiding the specified residues there, an event computed exactly for all \(42\) representatives of simultaneous doubling modulo \(3\cdot5\cdot7\cdot11\). The conditional histogram for each remaining prime uses the distribution of triples of exponents modulo \(\operatorname{lcm}(60,d(p))\). The checker sums the exact largest conditional residue probabilities and verifies that the worst sum is below \(191/200\). Simultaneous multiplication of candidate sums and target residues by a power of \(2\) preserves the uniform exponent law, so the \(42\) cases cover all assignments at the four small primes.

## Sparse shifts and the exceptional set

The modular theorem quantifies over arbitrary residues, which can require large exponents. For a fixed exponent cap \(B\), list the \(O_K(B^K)\) shifts using at most \(K\) terms and assign a different odd prime to each shift. Give that prime the shift's residue. These assignments block every shift with the cap, and the primes needed are at most \(O_K(B^K\log B)\). The target \(n\) in Erdős #10 ties all forbidden residues together and also sets the exponent cap. A prime-detection proof can use this relation.


Let \(E_h(X)\) count positive integers at most \(X\) lacking a representation at budget \(h\). Erdős #10 is equivalent to \(E_h(X)=O((\log X)^C)\) for some fixed \(h,C\). To prove the converse, choose an integer \(d>C\). If \(n\) is exceptional for \(h+d\), subtract any sum \(s\) of \(d\) distinct powers with exponents below \(\lfloor\log_2(n/2)\rfloor\). Every resulting \(n-s\) is exceptional for \(h\). There are \(\gg_d(\log n)^d\) distinct such \(n-s\), a contradiction for large \(n\).

The distinction from density results can be made exact. For integers \(i\ge1\), set \(L_i=2^i\) and \(n_i=2^{L_i}-1\). Delete from the primes every \(n_i-s\) with \(s\ge0\) of binary weight at most \(i\). Stage \(i\) deletes at most \((L_i+1)^i\) primes, each at least \(2^{L_i-i}-1\). The number deleted up to \(X\) is therefore \(\exp(O((\log\log X)^2))=X^{o(1)}\), yet \(n_i\) is exceptional for budget \(i\) in the resulting subset of the primes. This perturbation preserves the high-density representation bound as the fixed budget grows, since each deleted prime changes at most \(O_h((\log X)^h)\) covered inputs at budget \(h\). It also preserves standard progression estimates of Bombieri–Vinogradov strength and additive exponential-sum estimates with errors of positive power size. The prime-specific information still needed is a pointwise bound on the sparse families of bounded-exponent shifts. [Survey of the density bound](https://arxiv.org/html/2503.22700v4)

## Proof of the bounded-exponent sieve level

For each fixed \(B>1\) there are constants \(J_B\) and \(c_B>0\) such that for every sufficiently large odd \(n\), some sum of at most \(J_B\) even powers \(s\le n/2\) makes \(n-s\) coprime to every prime at most \(c_B(\log\log n)^B\). For even \(n\), apply the result to \(n-1\) and append \(2^0\).

To see this, choose a fixed number \(r\) of additional powers as specified below, and set \(E=\lfloor\log_2(n/[2(K+r)])\rfloor\) and \(U=c\log E\), with \(c\) small in terms of \(B\). Set \(z=U^B\) and let
\[
L=\prod_{\ell\le U,\ \ell\ \text{prime}}\ell^{\lfloor\log_\ell z\rfloor}.
\]
Then \(\log L\le \pi(U)\log z=O_B(U)\), so \(L\le E^{1/2}\). Use the modular theorem at the target \(n-2r\) to avoid the primes \(p\le z\) with \(d(p)\mid L\). Reduce the \(K\) chosen exponents to \([1,L]\). Append \(r\) independent powers \(2^{1+jL}\) with \(j\) uniform over all nonnegative indices such that \(1+jL\le E\). At the primes already avoided, each new power is \(2\) modulo \(p\). At any other \(p\le z\), its order \(d(p)\le z\) has a prime divisor exceeding \(U\), so \(\operatorname{ord}_p(2^L)>U\).

Fix an odd integer \(T\). For a set \(S\) of at most \(T\) of the latter primes, put \(m=\prod_{p\in S}p\). One appended power modulo \(m\) has total variation distance \(O(z^T/E^{1/2})\) from uniform on \(2\langle2^L\rangle\), since the period divides \(\prod_{p\in S}d(p)\le z^T\). In the uniform model, every nontrivial additive character is primitive on the modulus \(m'\) formed by the primes in its nonzero coordinates. The projected subgroup has at least \(U\) elements and \(m'\le U^{BT}\). Bourgain's estimate therefore gives an absolute Fourier bound \((m')^{-\eta}\) with \(\eta>0\) depending only on \(B,T\). For \(r\) sufficiently large, the probability of hitting prescribed residues at all primes in \(S\) is \((1+o(1))/m\), uniformly over \(S\). Indeed, after Fourier inversion the nontrivial contribution relative to \(1/m\) is at most \(z^T U^{-\eta r}\), and passing to the actual \(r\)-draw law changes the joint probability by \(O(rz^T/E^{1/2})=o(1/m)\).

The total reciprocal sum of these primes is at most \(\log B+o(1)\) by Mertens' theorem. Bonferroni through degree \(T\) gives a lower bound on the probability of avoiding all their residues. Its finite sum differs by \(o(1)\) from the corresponding sum for independent events of probabilities \(1/p\), since every fixed-order sum of products of the \(1/p\) is bounded. The independent avoidance probability is at least \(1/B-o(1)\) and its difference from the degree-\(T\) sum is bounded by \((\log B+1)^{T+1}/(T+1)!\). Choose an odd \(T\) making this less than \(1/(2B)\), then fix \(r\) for that \(T\). This leaves positive probability of avoiding every prime \(p\le z\), with each exponent bounded by \(E\). Sieve levels of this size can still leave composite remainders. [Bourgain theorem for arbitrary moduli](https://arxiv.org/pdf/1509.03768#page=3)

## A growing budget for actual primes

The disjoint-interval estimate in Järviniemi's preprint also gives a direct bound on representations with an actual prime. Let \(F(n)=\min_{p\le n}\mathrm{wt}_2(n-p)\), where \(\mathrm{wt}_2\) is the number of ones in binary. Then
\[
F(n)\le 0.258\log_2 n+O\!\left(\sqrt{\log n\,\log\log n}\right).
\]

Write \(X=n/2\), \(m=\lceil 0.45\log_2n\rceil+1\), \(D=2^m\), and \(M=\lfloor\log_2(n/(4D))\rfloor\). For each \(M\)-bit integer \(a\) with exactly \(\lfloor0.033\log_2 n\rfloor\) ones, choose the interval
\[
[t_a,t_a+t_a^{0.45}],\qquad t_a=n-D(a+1)\in[X,2X].
\]
The intervals are disjoint. Stirling's formula gives their number as \(n^{0.1800947\ldots+o(1)}\), since \(0.55H_2(0.033/0.55)>0.18009\) for binary entropy \(H_2\). Theorem 3.2 bounds the number of such disjoint intervals having at most \(d_0t_a^{0.45}/\log X\) primes by \(O(X^{0.18+\nu})\) for every fixed \(\nu>0\), with \(d_0>0\) depending on \(\nu\). Choose \(\nu<0.00009\), giving a richer interval. Any prime \(p>t_a\) there has \(n-p=Da+b\) for some \(0\le b<D\). There are \(O(D/(\log n)^2)\) values of \(b\) with more than \(m/2+O(\sqrt{m\log\log n})\) ones, by the binomial tail bound. Some prime in the richer interval has \(b\) outside this tail. Its contribution from the two binary blocks is at most \(0.033\log_2 n+m/2+O(\sqrt{m\log\log n})\). This adapts the argument in §9.2 to a window relative to the given \(n\). [Järviniemi, Theorem 3.2 and §9.2](https://arxiv.org/abs/2212.10965v2)

## Nearby primes in every progression

Let \(K\) be the budget in the uniform congruence theorem. Fix a progression \(r\bmod M\) and an integer \(d\ge1\). For every sufficiently large \(X\) and every \(H_0(M,d)\le H\le X/4\), put
\[
\Lambda=\frac{(\log H)^d}{\log X}.
\]
There are \(\gg_{M,d} X\Lambda/(1+\Lambda)\) integers \(n\in[X,2X]\) in the progression with at least \(c_{M,d}\Lambda\) distinct primes \(p\in[n-H,n]\) such that \(n-p\) is a sum of at most \(K+d+1\) powers of two. These primes differ pairwise by at least \(\sqrt H\).

For \(d=2\), taking \(H=\exp(\sqrt{\log X})\) gives a positive fraction of the progression in every sufficiently large dyadic interval, each with a prime within \(H\). Taking \(H=X^{1/2}\) gives a positive fraction with \(\gg_M\log X\) distinct primes. The \(\exp((\log X)^{1/d})\) scale is the counting threshold for this construction. With a fixed initial shift and \(d\) free powers, primes up to \(2X\) can cover at most \(O_d(X(\log H)^d/\log X)\) inputs at distance at most \(H\).

### First and second moments

Write \(M=2^vM_o\) with \(M_o\) odd, and let \(T=\operatorname{ord}_{M_o}(2)\), with \(T=1\) for \(M_o=1\). Choose a fixed \(a_0\ge\max(1,v)\) and \(u\in\{0,1\}\) with \(r-u\) odd. By uniform congruence avoidance at the odd prime factors of \(M\), there is a fixed sum \(s_0\) of \(K\) even powers such that
\[
c=r-u-s_0-d\,2^{a_0}
\]
is coprime to \(M\). The sum of \(d\) powers with exponents congruent to \(a_0\bmod T\) and at least \(v\) is congruent to \(d\,2^{a_0}\bmod M\).

Partition the exponent interval from \(\lceil\frac12\log_2 H\rceil\) through \(\lfloor\log_2(H/(4d))\rfloor\) into \(d\) disjoint intervals of nearly equal lengths. Let \(\mathcal S\) be the sums obtained by choosing one exponent congruent to \(a_0\bmod T\) from each interval. These sums are distinct by binary expansion. Choose \(H_0\) large enough for every residue \(r\bmod M\) and for every exponent in these intervals to be at least \(v\). Then each \(s\in\mathcal S\) is at most \(H/4\), the sum \(s_0+u\) is at most \(H/4\), and \(|\mathcal S|\asymp_{M,d} (\log H)^d\). Every \(s\) is a multiple of \(2^{\lceil\frac12\log_2 H\rceil}\).

Let \(R(n)\) count the representations \(n=p+u+s_0+s\) with \(s\in\mathcal S\) and prime \(p\in[X,3X/2]\), \(p\equiv c\bmod M\). All these \(n\) lie in \([X,2X]\) and \(r\bmod M\). The prime number theorem in the fixed progression gives
\[
\sum_n R(n)\asymp_{M,d} X\Lambda.
\]
For the second moment, the diagonal has the same count. Products indexed by \(\ell\) below run over primes. Each pair of distinct shifts \(s,s'\) contributes at most
\[
\ll \frac{X}{(\log X)^2}\, W(s-s'),
\qquad
W(D)=\prod_{\substack{\ell\mid D\\\ell>2,\ \ell\ \mathrm{prime}}}
     \left(1+\frac1{\ell-2}\right)
\]
by the Brun–Selberg upper bound for prime pairs. Here the residue condition on the primes can be dropped for the upper bound. To see uniformity in the nonzero even difference \(D\), the two forms are \(t\) and \(t+D\), with \(\nu_\ell=1\) forbidden residue if \(\ell\mid D\) and \(\nu_\ell=2\) otherwise. The Selberg sieve with level \(z=X^{1/16}\) gives \(O(X/G+z^6)\), where
\[
G=\sum_{\substack{m\le z\\m\ \mathrm{squarefree}}}\prod_{\ell\mid m}\frac{\nu_\ell}{\ell-\nu_\ell}.
\]
The counting error for a squarefree modulus \(m\) is \(O(\prod_{\ell\mid m}\nu_\ell)\), and the absolute sieve weights are at most \(\prod_{\ell\mid m}(1-\nu_\ell/\ell)^{-1}\le m\), giving the \(z^6\) error by summing over two weights. To lower bound \(G\), restrict primes to \(\ell\le z^\epsilon\) for a small absolute \(\epsilon>0\). Normalizing the resulting product weights makes each prime occur with probability \(\nu_\ell/\ell\). The mean of \(\log m\) is \(O(\epsilon\log z)\), so at least half the weight is on \(m\le z\). The resulting product is \(\gg(\log X)^2/W(D)\) by Mertens' theorem.

We average \(W(s-s')\) directly. For odd squarefree \(m\), put \(w(m)=\prod_{\ell\mid m}1/(\ell-2)\) and \(o(m)=\operatorname{ord}_m(2)\), with \(o(1)=1\). The series \(\sum_m w(m)/o(m)\) converges. Indeed all \(m\) with \(o(m)\le Y\) divide the product \(Q(Y)=\prod_{j\le Y}(2^j-1)\), whose logarithm is \(O(Y^2)\). Mertens' theorem bounds the product of \(1+1/(\ell-2)\) over \(\ell\le Y^2\) by \(O(\log(2Y))\). The primes \(\ell>Y^2\) dividing \(Q(Y)\) contribute a bounded factor, since their number is \(O(Y^2/\log(2Y))\). Hence \(\sum_{o(m)\le Y}w(m)\ll\log(2Y)\), and dyadic summation gives convergence.

Fixing all exponents except one in \(s\) gives \(s-s'=2^a+b\) with \(b\) fixed and \(|2^a+b|\ll H\). For \(2^a+b\ne0\), primes above \(y=(\log H)^2\) contribute a bounded factor to \(W(2^a+b)\), since at most \(O(\log H/\log y)\) such primes divide the difference. Expand the remaining product as a sum of \(w(m)\) over divisors \(m\) made from odd primes up to \(y\). For each \(m\), the congruence \(2^a\equiv-b\bmod m\) either has no solutions or has one exponent class modulo \(o(m)\). Hence
\[
\sum_{\substack{0\le a\le\log_2 H\\2^a+b\ne0}} W(2^a+b)
\ll (\log H)\sum_m\frac{w(m)}{o(m)}
    +\prod_{2<\ell\le y}\left(1+\frac1{\ell-2}\right)
\ll \log H .
\]
There are \(O_d((\log H)^{2d-1})\) assignments of the fixed exponents. This bounds \(\sum_{s\ne s'}W(s-s')\ll_d(\log H)^{2d}\), so \(\sum_n R(n)^2\ll_{M,d} X(\Lambda+\Lambda^2)\).

Choosing \(c_{M,d}>0\) small enough ensures that the inputs with \(R(n)<c_{M,d}\Lambda\) account for at most half the first moment. Cauchy–Schwarz gives \(\gg_{M,d}X\Lambda/(1+\Lambda)\) remaining inputs. Each distinct shift gives a different prime for fixed \(n\), with the asserted separation from the common power-of-two divisor of the shifts.

## A comparable-prime criterion

The conjecture is equivalent to eventual fixed-budget representation with primes \(p\ge c n\) for some constant \(c>0\). In one direction this follows by dropping the lower bound on \(p\). For the other, assume budget \(h\) represents every sufficiently large integer. One additional power suffices to impose the bound.

Choose a fixed integer \(L=(h+1)(h+2)+h\). For large \(n\), let \(B=2^{\lfloor\log_2 n\rfloor-L}\) and \(q=\lfloor n/B\rfloor\). Then \(2^L\le q<2^{L+1}\), and \(B>2^{-L-1}n\). We choose \(a=0\) or a power of two at most \(2^{L-1}\) so that both \(q-a\) and \(q-a-1\) have binary weight greater than \(h\). If \(q\) already has at least \(h+2\) ones, take \(a=0\), since subtracting one loses at most one one. Otherwise there are at most \(h\) ones below the leading bit, so there is a run of at least \(h+2\) zero bits there. If the run starts at position \(j\), take \(a=2^j\). Borrowing fills this run with ones in \(q-a\), and \(q-a-1\) still has at least \(h+1\) ones.

Represent \(n-Ba\ge n/2\) as \(p+t\) with \(t\) of binary weight at most \(h\). If \(p<B\), the quotient \(\lfloor t/B\rfloor\) is one of \(q-a,q-a-1\), depending on the low bits. Both possibilities contradict the weight bound, since division by a power of two only drops bits. Thus \(p\ge B\), and \(n=p+t+Ba\) uses at most \(h+1\) powers.

A stronger necessary condition gives a test for a pointwise approach. Use a fixed \(\eta\in(0,1)\) and \(B=2^{\lceil\eta\log_2n\rceil}\). Let \(q=\lfloor n/B\rfloor\) and \(m=\lfloor\log_2(n/(2B))\rfloor\). Apply the assumed budget \(h\) at \(n-Ba\) for each \(m\)-bit integer \(a\) of weight \(d>h\), producing at most \(h+d\) powers for \(n\). In each interval \([jB,(j+1)B)\), a prime can occur in these representations only when \(q-a-j\) or \(q-a-j-1\) has weight at most \(h\). There are \(O_h(m^h)\) such \(a\) per interval because \(q<2^{m+2}\). The \(\binom md\) inputs therefore force \(\gg_{h,d,\eta}(\log n)^{d-h}\) occupied intervals. Choosing every other occupied interval supplies that many primes separated by at least \(B\). This argument uses full eventual coverage as a premise. The moment estimate above establishes separation for a positive fraction in each progression.

An exception at budget \(h+d\) also forces a specific local pattern of exceptions at budget \(h\). For integers \(0\le a<b\) with \(2^b\le n/2\), subtract the sums of \(d\) distinct powers with exponents in \([a,b)\). The \(\binom{b-a}{d}\) results are distinct, all lie in \([n-2^b,n]\), and all are \(n\bmod 2^a\). Each fails at budget \(h\), since a representation there could be extended by the subtracted powers. Ruling out this entire configuration uniformly for some fixed \(h,d\) and a choice of \(a,b\) at each large \(n\) would establish eventual coverage.

## An explicit pair of minimum budgets

The adjacent integers \(208{,}730{,}613{,}375\) and \(208{,}730{,}613{,}376\) have minimum budgets three and four, respectively. The search used the progression \(65535(32j+1)\). Its members are \(31\bmod32\), and each is divisible by \(3,5,17,257\). For distinct positive exponents \(a<b\) with \(16\nmid b-a\), the prime from that list with order \(2^{\nu_2(b-a)+1}\) divides \(2^a+2^b\). This reduces the search to single powers, pairs with gap divisible by \(16\), and the exceptional case involving the prime \(2\). The search also checks that a factor is strictly smaller than its remainder.

The proof checks the odd target against all possible shifts with at most two powers, allowing repeats and the unit power. Every remainder at least \(2\) has a proper divisor among the 40 supplied witnesses. Lean applies the modulo \(32\) successor theorem to exclude three powers for the even target. For the matching upper bounds, both targets use the prime \(2{,}571{,}658{,}879\). Add \(2^{19}+2^{36}+2^{37}\) for the odd target, and add one more unit for the even target. Lean verifies primality by bounded trial division. [Lean source](lean/ExplicitExceptions.lean)

## A larger pointwise sieve with bounded exponents

There are absolute constants \(K\in\mathbb N\) and \(c,C>0\) such that every sufficiently large odd \(n\) has
\[
\gg\frac{(\log n)^K}{(\log\log n)^C}
\]
distinct remainders \(n-s\ge n/2\), with \(s\) a sum of \(K\) distinct positive powers of two, for which no prime factor is at most
\[
\exp\!\bigl(c(\log\log n)^{1/3}\bigr).
\]
In fact these remainders avoid every odd prime \(p\) with \(\operatorname{ord}_p(2)\le \exp(c(\log\log n)^{1/3})\), including primes larger than the displayed cutoff. Even inputs cost one additional unit. The argument is uniform in the forbidden residues and uses the budget \(K\) from the preceding congruence proof.

### Probability of survival in the complete residue model

Let \(Z\ge3\) and let \(P\) be any set of odd primes with \(d(p)=\operatorname{ord}_p(2)\le Z\). Assign a forbidden residue at each \(p\). Write \(U\) for the independent uniform law on all prime-power coordinates of the \(K\) exponent residues, and \(G\) for the event that the sum avoids all assigned residues. We first show
\[
U(G)\ \ge\ (\log(3Z))^{-C_0}
\tag{5}
\]
for an absolute constant \(C_0\).

Use the distorted law \(\nu\) of the uniform congruence proof. Choose its fixed cutoff \(Q\) large enough that the total probability of the later leaks is at most \(1/2\), so \(\nu(G)\ge1/2\). The first coordinates, for \(q\le Q\), have density at most \(2/\rho_Q\) relative to \(U\). At a later coordinate \(q\), if the current layer has bad fraction \(\alpha_q\) given the history, the conditional density is bounded by
\[
\frac{1}{1-\min(\alpha_q,\delta_q)}.
\]
Indeed, when \(\alpha_q\le\delta_q\) it is the uniform law on the good values, and in the other case its maximum is at most \(1/(1-\delta_q)\). Since \(\delta_q\le1/2\), the conditional relative entropy is at most \(2\alpha_q\). The chain rule and the marginal distortion estimate from the congruence proof give
\[
D(\nu\Vert U)
\le \log(2/\rho_Q)+2\sum_{q>Q}\mathbb E_\nu\alpha_q
\ll_Q 1+\sum_{\substack{p\in P\\p<d(p)^{10}}}\frac{\theta(d(p))}{p}.
\]
Here \(\theta\) is the product of the distortion factors, and only the dense primes occur in the layer fractions \(\alpha_q\). The sparse primes were included in the leak bound for \(\nu(G)\).

For \(p<d(p)^{10}\) we have \(p\le Z^{10}\) and \(\theta(d(p))\le\theta(p-1)\). Expand \(\theta(m)=\sum_{a\mid m}g(a)\), where \(g\) is supported on squarefree integers with all prime factors above \(Q\), and \(g(q)=\delta_q/(1-\delta_q)\ll q^{-1/4}\). For all \(a\ge1\), the Brun–Titchmarsh inequality and partial summation give
\[
\sum_{\substack{p\le x\\p\equiv1\bmod a}}\frac1p
\ll \frac{1+\log\log(3x)}{\varphi(a)}.
\]
For \(a>1\), the range \(p\le2a\) contributes at most \(1/a\), and on the remaining range integrate \(1/[t\log(t/a)]\). The case \(a=1\) is Mertens' bound. The Euler product \(\sum_a g(a)/\varphi(a)=\prod_{q>Q}(1+g(q)/(q-1))\) converges. Thus \(D(\nu\Vert U)\ll 1+\log\log(3Z)\). Applying relative entropy to the two outcomes \(G,G^c\) gives \(D(\nu\Vert U)\ge \nu(G)\log(1/U(G))-\log 2\), proving (5).

### Encoding the congruences by Boolean formulas

For each order prime \(q\), let \(q^{v_q}\) be the largest \(q\)-power dividing some \(d(p)\). There is one coordinate modulo \(q^{v_q}\) for each of the \(K\) exponents. Let \(m\) be the total number of coordinates, so \(m\le KZ\). If \(P\) is empty the avoidance is automatic. Otherwise, encode a coordinate of modulus \(D=q^{v_q}\le Z\) by \(b=\lceil\log_2(8mD)\rceil\) bits, read as an integer \(t\in[0,2^b)\). The integer \(\lfloor Dt/2^b\rfloor\) stores the \(q\)-adic digits of the coordinate in reverse order, using exactly \(v_q\) digits. It follows that fixing the coordinate modulo \(q^j\) is equivalent to fixing a prefix of those reversed digits. The corresponding values of \(t\) form one contiguous interval. An integer interval inside \([0,2^b)\) is a union of at most \(2b+1\) dyadic intervals, each specified by a prefix of the \(b\) bits.

At a prime \(p\), any forbidden exponent tuple modulo \(d(p)\) amounts to \(K\omega(d(p))\) such coordinate constraints. Thus its Boolean indicator is an OR of at most \((2\max b+1)^{K\omega(d(p))}\) terms, each a conjunction of literals. There are at most \(d(p)^K\) forbidden tuples. Also \(|P|\le\sum_{d\le Z}d\), since primes of order \(d\) divide \(2^d-1\). The bound \(\omega(d)\ll \log(3Z)/\log\log(3Z)\) for \(d\le Z\) follows by comparing the product of distinct primes to a factorial. Hence the indicator \(F\) of avoiding all the forbidden residues is a CNF, the complement of the OR of all the forbidden terms, of size \(Z^{O_K(1)}\). The number \(N\) of bits is \(O_K(Z\log(3Z))\).

### Transferring survival to short exponents

Let \(V\) be the fair independent bit law, and \(R\) the lift of \(U\) that draws the bits of each coordinate uniformly within the preimage of its assigned residue. Each preimage has size differing from \(2^b/D\) by at most one. The relative density of \(R\) with respect to \(V\) is everywhere at most \((1-1/(8m))^{-m}\le2\), and \(\mathbb E_R F=U(G)\).

The Bazzi–Razborov theorem says that \(k\)-wise independent fair bits fool size-\(S\) DNFs and CNFs to error \(\varepsilon\) for \(k=O(\log^2(S/\varepsilon))\). Equivalently there is a polynomial \(P_-\) of degree at most \(k\) with \(P_-\le F\) on the cube and \(\mathbb E_V(F-P_-)\le\varepsilon\). For this direction of the equivalence, minimize \(\mathbb E F\) over probabilities with the same moments as \(V\) through degree \(k\). Finite linear programming duality gives the lower polynomial with that objective value. Take \(\varepsilon=(\log(3Z))^{-C_0}/8\) and \(k=O_K((\log(3Z))^2)\). Then \(\mathbb E_R(F-P_-)\le2\varepsilon\). [Bazzi–Razborov theorem](https://eccc.weizmann.ac.il/report/2008/081/download)

Now choose the \(K\) actual exponents independently and uniformly from \([1,E]\) and apply the same conditional lift to bits, giving law \(R_E\). A monomial in at most \(k\) bits touches coordinates whose combined modulus for any one exponent is at most \(Z^k\). In \([1,E]\), each residue modulo \(M\) occurs \(E/M+O(1)\) times. By the Chinese remainder theorem, each joint marginal on the touched coordinate blocks under the short-exponent law has relative error \(O_K(Z^k/E)\) from the complete model if \(Z^k\le E/2\). Using the same lift transfers this bound to its bit marginals. In the multilinear \(\{-1,1\}\)-basis all coefficients of \(P_-\) are at most \(\mathbb E_V|P_-|\le1+\varepsilon\) in absolute value, since \(P_-\le F\) pointwise. There are at most \((N+1)^k\) monomials. Consequently
\[
\bigl|\mathbb E_{R_E}P_- - \mathbb E_R P_-\bigr|
\ll_K \frac{(N+1)^kZ^k}{E}.
\]
This is at most \(\varepsilon\) for sufficiently large \(Z\) if \(\log E\ge C_1(\log(3Z))^3\), for a sufficiently large absolute \(C_1\). Combining these inequalities gives
\[
\mathbb E_{R_E}F\ge \tfrac12(\log(3Z))^{-C_0}.
\tag{6}
\]

There is also room to avoid all remaining primes with \(Z<d(p)\le E\) and \(p\ge d(p)^{10}\). Taking the parameter \(A=4\) in the single-order estimate (2) gives probability \(O_K(d(p)^{-4})\) for their forbidden events under the short-exponent law, since each marginal modulo \(d(p)\le E\) costs at most a factor of \(2\) relative to uniform. There are at most \(d\) primes of order \(d\), so their total probability is \(O_K(Z^{-2})\), smaller than (6).

For odd \(n\), choose \(E=\lfloor\log_2(n/(2K))\rfloor\), \(Z=\lfloor\exp(c(\log\log n)^{1/3})\rfloor\), and use the residue of \(n\) at each prime. Take \(c\) small enough for \(\log E\ge C_1(\log(3Z))^3\). Every resulting shift is at most \(n/2\). The probability of a repeated exponent is \(O_K(1/E)\), which is also smaller than (6). For distinct exponents, the only tuples producing the same shift are its \(K!\) permutations, by uniqueness of binary digits. Counting the surviving tuples proves the asserted lower bound, with \(C\) enlarged if necessary. For an even \(n\), apply the odd case to \(n-1\) and add the unit power.

The interval sampling argument applies with each exponent in its own interval of \(E\) consecutive positive integers, since the modulus count is uniform in the starting point. In disjoint intervals let \(A\) be the set of good tuples and \(\delta\gg(\log(3Z))^{-C_0}\) its density. Sample \(s\) independent entries from each interval. The probability that all \(s^K\) combinations land in \(A\) is at least \(\delta^{s^K}\). For this bound, condition on the first \(K-1\) samples of \(s\) entries, use Jensen on the \(s\) choices from the last interval, and apply the same bound to the fibers of \(A\) in dimension \(K-1\). Jensen over those fibers yields the stated power of \(\delta\). When \(\log E\ge C_1(\log(3Z))^3\), take \(s\) of order \((\log E/\log\log E)^{1/K}\) with a small fixed constant factor. Then \(\delta^{s^K}\ge E^{-1/2}\) and the probability of a repeat within an interval is \(O_K(s^2/E)=o(E^{-1/2})\). Consequently one can find \(s\) distinct choices in each block whose entire Cartesian product consists of good tuples.

## The first integer requiring four powers

Two exhaustive integer computations give \(1{,}117{,}175{,}146\) as the first \(n\ge2\) whose minimum budget is four. Its odd predecessor is the first odd \(n\ge3\) whose minimum budget is three.

For odd-prime representations of odd integers, place the odd primes in a bit vector, with index \(i\) representing \(2i+1\). A power \(2^a\) with \(a\ge1\) shifts this bit vector by \(2^{a-1}\) places. The first computation uses a segmented Eratosthenes sieve and two successive sets of shift-OR operations. The second uses a single unsegmented sieve and ORs the original prime vector for each distinct shift of weight at most two. Both find coverage by odd primes at budget two from \(3\) through \(1{,}117{,}175{,}143\). The even successors have budget at most three by adding a unit, and \(2\) is prime.

The next odd input is \(1{,}117{,}175{,}145=9{,}874{,}793+2^{12}+2^{25}+2^{30}\). Lean verifies the primality of \(9{,}874{,}793\) and certifies that every possible remainder at budget two is below \(2\) or has a proper divisor. An odd-prime representation of the even successor at budget three would reduce to two powers at the odd input. For the prime \(2\), the remainder at the even input is \(360\bmod512\). Lean checks that at most three powers cannot produce that residue. Adding one unit to the displayed representation gives the matching budget four. [Exhaustive search](exact/first_four.cc) · [Independent verifier](exact/verify_first_four.cc) · [Run output](exact/first-four-verification.txt) · [Lean proofs for the two inputs](lean/FirstFour.lean)

A third dilation in the segmented computation verifies budget four for every integer from \(2\) through \(2^{35}=34{,}359{,}738{,}368\). The program accepts the upper limit and budget as arguments. [Reproduction log](exact/first-four-verification.txt)

## Pairwise coprime remainders with a larger cutoff

There are absolute constants \(K\in\mathbb N\) and \(c,C>0\) with the following property. For every sufficiently large odd integer \(n\), put \(Z=\lfloor\exp(c\sqrt{\log\log n})\rfloor\). There are
\[
\gg \frac{(\log n)^K}{(\log\log n)^C}
\]
distinct remainders in \([n/2,n]\) obtained by subtracting \(K\) distinct positive powers of two. Each remainder is odd and avoids every prime \(p\) for which \(\operatorname{ord}_p(2)\le Z\). This includes all odd primes up to \(Z\). Among the remainders one can choose a pairwise coprime subfamily of size
\[
\gg \frac{Z}{(\log\log n)^C}.
\]
The same statements hold for even \(n\) with one additional unit. One can also choose a pairwise coprime subfamily of the same size entirely in \([n-\exp(\sqrt{\log n}),n]\), with all perfect powers excluded. Take \(K\ge4\) as allowed by the uniform congruence theorem. The proof uses its quantitative survival bound (5) and derives the transfer to short intervals directly.

### A lower polynomial for Boolean avoidance

Suppose \(B\) is an OR of \(m\ge1\) terms, each of which is an AND of at most \(w\ge1\) literals. On a cube with independent fair bits, for each \(0<\varepsilon<1/2\) there is a polynomial \(P\) of degree \(O(w\log(m/\varepsilon))\) such that \(P\le1-B\) pointwise and
\[
\mathbb E(1-B-P)\le\varepsilon.
\]
Here are the details of the low-degree approximation and the one-sided construction. The latter uses Razborov's construction. [Bazzi–Razborov proof](https://eccc.weizmann.ac.il/report/2008/081/download)

Independently leave each bit live with probability \(\tau=1/(64w)\). Otherwise fix it to a fair value. Order the terms and the literals within each term, discarding contradictory terms and repeated literals. For a restriction, form a decision tree that stops when some term is true or all terms are false. Otherwise it queries the live bits of the first term that has yet to be falsified, all in a single block, and iterates after committing their values.

If the tree has depth at least \(t\ge1\), take a deterministically chosen path segment from the root and stop at the first completed block that reaches \(t\) queries. There are \(s\in[t,t+w-1]\) queries through that boundary. Turn those \(s\) live bits into fixed bits, giving each the value that satisfies its own selected term. Record for each query its position in the term, its actual path value, and a bit marking the end of a block. There are at most \((4w)^s\) records. The new restriction and record recover the original. At each decoding step, all terms earlier than the selected term are still falsified by originally fixed bits or by the previously restored path bits. The selected term is the first satisfied term because its live bits have all been set to satisfy it. Its recorded positions identify the bits and the record gives their path values for the next decoding step. After decoding all blocks, mark all the recovered bits live. The ratio between the probabilities of the original and new restrictions is \((2\tau/(1-\tau))^s\). Summing over records gives
\[
\Pr(\text{tree depth}\ge t)
\le \sum_{s=t}^{t+w-1}\left(\frac{8w\tau}{1-\tau}\right)^s
\le 2\cdot4^{-t}.
\]

Expand \(B=\sum_S\widehat B(S)\chi_S\) in the orthonormal basis of products of signed bits. Conditional on the live set \(I\), the mean squared norm of the degree-at-least-\(t\) part of the restricted function is
\[
\sum_{|S\cap I|\ge t}\widehat B(S)^2.
\]
This follows by expanding the coefficient of each live monomial and averaging over the fixed bits, which annihilates cross terms. A decision tree of depth below \(t\) has degree below \(t\) because each leaf is an AND of fewer than \(t\) queried literals. Every restricted Boolean function has squared norm at most one. On the other hand, if \(|S|>4t/\tau\), the number \(|S\cap I|\) is binomial with mean at least \(4t\) and variance at most its mean, so Chebyshev gives \(\Pr(|S\cap I|\ge t)\ge1/2\). It follows that truncation at degree \(d=\lceil4t/\tau\rceil\) gives squared error at most \(4\cdot4^{-t}\).

Write the terms as \(A_1,\ldots,A_m\), and put \(B_{<i}=\bigvee_{j<i} A_j\). Choose degree-\(d\) approximations \(g_i\) to \(B_{<i}\) with squared error at most \(\varepsilon/m^3\), using \(t=O(\log(m/\varepsilon))\). Define \(J=\sum_i A_i(1-g_i)\). The identity \(B=\sum_i A_i(1-B_{<i})\) and the triangle inequality give \(\mathbb E(J-B)^2\le\varepsilon/m\). Set
\[
Q=2J-J^2+(1-J)^2\sum_i A_i .
\]
Where \(B=0\), all terms and \(J\) vanish. Where \(B=1\), we have \(Q-B=(\sum_i A_i-1)(1-J)^2\ge0\). In both cases the excess is at most \(m(J-B)^2\). Thus \(P=1-Q\) has the required inequality, error, and degree at most \(3w+2d\).

### Encoding the order constraints

Let \(Z\ge3\) and let \(\mathcal P\) be a nonempty set of odd primes with \(d(p)=\operatorname{ord}_p(2)\le Z\). Use any assigned forbidden residue at each prime. Write \(U\) for the independent uniform law on the prime-power coordinates of each of the \(K\) exponents, and \(G\) for complete avoidance. Equation (5) gives \(U(G)\ge\delta_0\), where \(\delta_0=(\log(3Z))^{-C_0}\).

For each prime \(q\) dividing an order, let \(v_q=\max_{p\in\mathcal P}\nu_q(d(p))\). For each exponent, split the \(v_q\) base-\(q\) digits of its residue into successive blocks with upper endpoints \(1,2,4,8,\ldots\), starting with the least significant digit and truncating the final block. A block with index \(h\ge0\), nominal endpoint \(T_h=2^h\), and length \(\ell\) has \(D=q^\ell\) possible values. Use \(b=\lceil\log_2(D/\eta_{q,h})\rceil\) bits, where \(\eta_{q,h}=1/(32Kq^2(h+1)^2)\). Map their integer value \(u\) to \(\lfloor Du/2^b\rfloor\). Each block value has either \(\lfloor2^b/D\rfloor\) or \(\lceil2^b/D\rceil\) preimages.

Represent these \(b\) bits by a surjective linear map \(A\) from \(L=32(b+\lceil T_h\log_2 q\rceil)\) bits over \(\mathbb F_2\). Choose \(A\) such that each nonzero vector in its row space has weight at least \(T_h\log_2 q\). To see that such a matrix exists, take a matrix with independent fair entries. For any nonzero row combination its \(L\) output entries are fair and independent. If \(W\) is their total weight, then \(\mathbb E 2^{-W}=(3/4)^L\) and \(\Pr(W\le L/4)\le (2^{1/4}3/4)^L\). Summing this bound over fewer than \(2^b\) combinations gives a probability below one. A matrix outside that event has full row rank and the required row weights. Also \(L=O_K(T_h\log_2 q)\). Use a separate collection of bits for every block of every exponent.

The event for a prime \(p\) uses only exponent residues modulo \(d(p)\). Reading the first \(j\) digits in a \(q\)-coordinate uses blocks whose nominal endpoints sum to at most \(4j\), including when the last block is truncated. Thus that event depends on \(O_K(\log d(p))\) input bits. Express it as an OR, listing every assignment of those bits that hits the forbidden residue as one term. The OR \(B\) of all forbidden events has width \(O_K(\log(3Z))\) and at most \(Z^{O_K(1)}\) terms, since the primes of order \(d\) all divide \(2^d-1\) and therefore number at most \(d\). Write \(F=1-B\).

Let \(V\) be the fair law on all the input bits. From a tuple of residues sampled under \(U\), independently lift each block value by choosing uniformly within its full preimage under the linear map and rounding. Call the resulting law \(R\). Under \(V\), the output of each linear map is fair and each preimage of a block value has relative probability at least \((1-\eta_{q,h})/D\). Under \(U\), the block values are independent and uniform. It follows that the density \(R/V\) is bounded above by the product of \((1-\eta_{q,h})^{-1}\) over all blocks and exponents. The sum of their \(\eta_{q,h}\) is below \(1/4\), so \(R/V\le2\) and \(\mathbb E_R F=U(G)\).

### Controlling which moduli occur in the polynomial

Take \(\varepsilon=\delta_0/8\) and use the lower polynomial with degree \(k=O_K((\log(3Z))^2)\). On each block average it over translations by the kernel of that block's linear map, using all blocks independently. Denote the averaged polynomial by \(P\). These translations preserve \(F\) and \(V\), so \(P\le F\) and \(\mathbb E_V(F-P)\le\varepsilon\). The averaging preserves degree. In the signed-bit expansion it keeps only those monomials whose vector of bit positions in each block lies in that linear map's row space. Indeed averaging a character over the kernel annihilates it except when it is trivial on the kernel, and the orthogonal complement of the kernel is the row space. If a monomial uses a block \((q,h)\), its degree contribution there is at least \(T_h\log_2 q\).

For one such monomial and the \(i\)-th exponent, form \(M_i=\prod_q q^{j_{i,q}}\), where \(j_{i,q}\) is the actual endpoint of its highest used block in the \(q\)-coordinate, or zero if none is used. The monomial depends only on bits whose lifted distribution is determined by the exponents modulo the \(M_i\). Its highest block in each coordinate pays at least \(j_{i,q}\log_2 q\) in degree. Consequently \(\sum_i\log_2 M_i\le k\). For a given tuple of the \(M_i\), all available bit positions in the blocks up to their endpoints number \(O_K(\sum_i\log_2 M_i)=O_K(k)\). Each \(M_i\le2^k\), so across at most \(2^{Kk}\) tuples, there are at most \(2^{O_K(k)}\) surviving monomials.

Now sample the \(K\) exponents independently from intervals of \(E\) consecutive positive integers and lift their block values as above, to obtain \(R_E\). A residue modulo \(M_i\) occurs \(E/M_i+O(1)\) times in its interval. Under \(U\) the same marginal is uniform by the Chinese remainder theorem. When \(2^k\le E/2\), the joint marginal for these residues under short sampling has relative error \(O_K(2^k/E)\) from the uniform model, and the common conditional lift preserves that bound. Thus the mean of each surviving signed-bit monomial differs by \(O_K(2^k/E)\) between \(R_E\) and \(R\). Each coefficient of \(P\) has magnitude at most \(\mathbb E_V|P|\le1+\varepsilon\), since \(0\le F\le1\) and \(P\le F\). Using the monomial count,
\[
\left|\mathbb E_{R_E}P-\mathbb E_R P\right|\le \frac{2^{O_K(k)}}{E}.
\]
For \(\log E\ge C_1(\log(3Z))^2\) with \(C_1\) sufficiently large, this is at most \(\varepsilon\). The density bound gives \(\mathbb E_R(F-P)\le2\varepsilon\). It follows that \(\mathbb E_{R_E}F\ge\delta_0-3\varepsilon\ge\delta_0/2\).

### Counting remainders with disjoint factors

Take \(E=\lfloor\log_2(n/(4K))\rfloor\) and all intervals equal to \([1,E]\). Choose \(c>0\) small enough that the short-sampling inequality holds for the stated \(Z\). Use the odd number \(n\) or \(n-1\) for the forbidden residue assignment according to parity. Every resulting remainder is at least \(n-1-K2^E\ge n/2\) for large \(n\). Repeated exponents cost probability at most \(\binom K2/E=o(\delta_0)\). The remaining successful tuples have density \(\gg\delta_0\), and each populated binary shift has exactly \(K!\) ordered representations with distinct exponents. This proves the count of distinct remainders.

Fix the first \(K-1\) exponents so that \(\gg\delta_0 E\) good choices remain for the last exponent, by averaging over these first positions. Divide \([1,E]\) into blocks of \(Z\) consecutive exponents. Since \(Z=o(\delta_0 E)\), discarding an incomplete final block costs fewer than half the good choices for sufficiently large \(n\). One complete block then contains \(\gg\delta_0 Z\) good choices. In this block any two distinct exponents \(a<b\) yield remainders whose difference in absolute value is \(2^a(2^{b-a}-1)\). An odd prime common to the two would have order dividing \(b-a<Z\). Both remainders avoid such a prime and both are odd, so their greatest common divisor is one. Finally \(\delta_0\gg(\log\log n)^{-C}\) for a fixed \(C\), giving the second count.

Lean verifies the exact greatest-common-divisor identity used here. When the first remainder is odd and \(a\le b\) with \(2^b\le m\),
\[
\gcd(m-2^a,m-2^b)=\gcd(m-2^a,2^{b-a}-1).
\]
It also verifies the consequent pairwise coprimality of the remainders for any set of exponents in a common block under the stated avoidance premises. [Lean proof](lean/CoprimeRemainders.lean)

For the shorter window, take \(H=\exp(\sqrt{\log n})\) and \(E=\lfloor\tfrac12\log_2 H\rfloor\). After decreasing \(c\) by an absolute factor, the same transfer applies and each shift, including a possible unit, is at most \(K\sqrt H+1\le H\). For a fixed power \(t\ge2\), consecutive positive \(t\)-th powers from \(n/2\) onward differ by at least \(2\sqrt{n/2}\). Therefore \([n-H,n]\) contains at most one per exponent \(t\), and at most \(O(\log n)\) perfect powers in total. After discarding repeated exponents, each remainder has at most \(K!\) contributions. The perfect powers thus account for \(O_K(\log n)=o(\delta_0 E^K)\) tuples, since \(K\ge4\). The averaging and block selection apply to the surviving tuples with the same bounds. If the resulting members are all composite, they each have at least two distinct prime divisors and those divisor sets are disjoint. The step to a prime remainder for every sufficiently large input remains open.

## Long blocks of composite coprime remainders

For every fixed \(K\ge1\), there are arbitrarily large odd \(n\) with a block of \(L\asymp\sqrt{\log n}\) remainders in \([n-\exp(\sqrt{\log n}),n]\) that are pairwise coprime and composite. Every one of them avoids primes of order at most \(L\) for \(2\) and has a prime factor of valuation one. The shifts use exactly \(K\) distinct powers, with one varying exponent in the block.

For an integer \(L\ge2\), put \(M_0=\prod_{d=1}^L(2^d-1)\). Every odd prime whose order is at most \(L\) divides \(M_0\). Choose \(2L\) distinct primes \(p_1,q_1,\ldots,p_L,q_L\), one in each of the doubling intervals between \(2^L\) and \(2^{3L}\), using Bertrand's postulate. None divides \(M_0\), because each factor \(2^d-1\) is smaller than \(2^L\). The Chinese remainder theorem prescribes an odd integer \(m\) with
\[
m\equiv0\pmod{M_0},\qquad
m\equiv2^a+p_a\pmod{p_a^2},\qquad
m\equiv2^a\pmod{q_a}
\quad(1\le a\le L).
\]
The total modulus is less than \(2^{16L^2}\) since \(M_0<2^{L(L+1)/2}\) and each auxiliary prime is less than \(2^{3L}\). Choose \(m\) between \(2^{16L^2}\) and \(2^{16L^2+1}\). Each \(m-2^a\) is composite, with distinct factors \(p_a,q_a\), and \(p_a\) divides it exactly once. It is odd and coprime to \(M_0\). A common prime factor for two remainders would have order at most \(L\) by the exponent difference argument, so all the remainders are pairwise coprime.

Set \(s_0=\sum_{j=1}^{K-1}2^{L+j}\) and \(n=m+s_0\). The shift \(s_0+2^a\) has exactly \(K\) ones and leaves the remainder \(m-2^a\). For each fixed \(K\) and large \(L\) these shifts are at most \(2^{L+K}\le\exp(\sqrt{\log n})\), and \(L\asymp\sqrt{\log n}\). Thus even a larger family than the guaranteed coprime subfamily can consist entirely of composite remainders within a single block.

## An independent construction of lower-budget exceptions

For each fixed integer \(b\ge4\), there are arbitrarily large \(X\) for which \([X,2X]\) contains \(\gg_b X^{1-1/b}\) odd integers congruent to \(31\bmod 32\) that have no representation using a prime and at most two powers of two. Their even successors require at least four powers. The known stronger quantitative result uses additional estimates. [Ding, Sun, and Zhao, Theorem 1.1](https://arxiv.org/html/2607.05357v1#S3)

Set \(A=8\prod_{t=1}^b(1+2^t)\). By divergence of the prime reciprocal sum in a reduced residue class, select a finite set \(\mathcal L\) of primes \(\ell\equiv-1\bmod A\) with reciprocal sum as large as needed below. Each \(\ell\equiv7\bmod 8\) makes \(2\) a quadratic residue and has \((\ell-1)/2\) odd. Thus \(d_\ell=\operatorname{ord}_{\ell}(2)\) is odd. Each \(u=1+2^t\), \(1\le t\le b\), is also a quadratic residue modulo \(\ell\). By quadratic reciprocity for Jacobi symbols,
\[
\left(\frac{u}{\ell}\right)
=(-1)^{(u-1)/2}\left(\frac{\ell}{u}\right)
=(-1)^{(u-1)/2}\left(\frac{-1}{u}\right)=1 .
\]

Let \(j\) tend to infinity through multiples of all the orders \(\operatorname{ord}_{d_\ell}(2)\). Set \(D=2^j\), \(X=2^{bD}\), and \(W_0=2^D-1\). Then \(D\equiv1\bmod d_\ell\), so \(2^D\equiv2\bmod\ell\). Each prime factor of \(W_0\) has order dividing the power of two \(D\) and hence lies outside \(\mathcal L\). Impose the conditions
\[
n\equiv0\pmod{W_0},\qquad n\equiv31\pmod{32},\qquad
n\equiv r_\ell\pmod\ell\quad(\ell\in\mathcal L),
\]
where each \(r_\ell\) is an independently chosen uniform nonzero quadratic residue. Each choice defines one class modulo \(W=32W_0\prod_{\ell\in\mathcal L}\ell\), containing \(X/W+O(1)\) integers in \([X,2X]\). For fixed \(\mathcal L\), \(W\asymp_b X^{1/b}\) and \(W\le X^{1/3}\) for large \(X\).

For an odd prime representation of an odd \(n\), the shift is even. After carrying, a shift of binary weight at most two is zero, one even power, or two distinct even powers \(2^a+2^{a+h}\) with \(a,h\ge1\). The zero shift leaves a number divisible by \(W_0\) and larger than \(W_0\). If \(D\nmid h\), write \(h=2^r v\) with \(v\) odd and \(r<j\). The factor \(2^{2^r}+1\) divides both \(W_0=\prod_{u=0}^{j-1}(2^{2^u}+1)\) and \(1+2^h\). Therefore if the remainder in this case is prime it must divide \(W\). Discard all inputs equal to such a prime plus any of the \(O((\log X)^2)\) shifts with weight at most two. There are at most \(\log_2 W\) prime factors of \(W\), so this costs \(O((\log X)^3)\) inputs. The prime \(2\) accounts for at most \(O(\log X)\) odd inputs, because a positive odd shift of weight at most two is \(1\) or \(1+2^a\).

The remaining shifts are single even powers and the shifts \(2^a(1+2^{tD})\), \(1\le t\le b\). There are \(O_b(\log X)\) of them because every allowed exponent is at most \(bD+1\). For each \(\ell\in\mathcal L\), each such shift is a nonzero quadratic residue modulo \(\ell\), since \(2^{tD}\equiv2^t\bmod\ell\). Thus the probability that a fixed shift avoids divisibility by every \(\ell\) is \(\prod_{\ell\in\mathcal L}(1-2/(\ell-1))\). For a choice of residues with all those checks satisfied, the prime would lie in a single class modulo \(W\). If this class is reduced, Brun–Titchmarsh bounds its prime count through \(2X\) by \(O(X/(\varphi(W)\log X))\). A nonreduced class can contribute only previously discarded primes dividing \(W\).

Summing the expected counts over the remaining shifts and dividing by \(X/W\) gives an upper bound
\[
C_b\frac{W_0}{\varphi(W_0)}
\prod_{\ell\in\mathcal L}\frac{1-2/(\ell-1)}{1-1/\ell}
\]
for a constant \(C_b\) independent of \(\mathcal L\). The ratio \(W_0/\varphi(W_0)\) is uniformly bounded. Each order \(d=2^r\), \(r\ge1\), has at most \(d\) primes, each \(1\bmod d\), so the sum of their reciprocals is at most \((1+\log d)/d\), summable over these orders. The factor for \(\ell\) in the displayed product is \(1-(\ell+1)/(\ell-1)^2\le 1-1/\ell\). Choose \(\mathcal L\) with sufficiently large reciprocal sum to make the upper bound below \(1/4\). Then some residue assignment has at most \((X/W)/4\) inputs covered by the remaining shifts. The discarded inputs are \(o(X/W)\), so \(\gg_b X^{1-1/b}\) inputs in that class are exceptions.

If an odd prime represented the even successor at budget three, the normalized binary shift would have a unit bit. Removing it yields a representation of the odd exception at budget two. If the prime were \(2\), the successor minus \(2\) would be \(30\bmod32\), with four ones among its low five bits. Both possibilities are excluded.

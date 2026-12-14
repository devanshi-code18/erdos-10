# Erdős #10: the dense middle sieve for actual head survivors

## PROVED — Main theorem (complete model)

Let $H\to\infty$, $Z=\exp((\log H)^{c'})$ with fixed $0<c'<1$, $T=H^\eta$ with fixed $\eta>0$, and $X=T^{10}$. All sieving primes are odd; put $d_p=\operatorname{ord}_p(2)$. Fix any sufficiently large even $K$ as specified below. Take any finite head $P_0$ with $d_p\le Z$, and any dense middle set $Q'$ with

$$Z<q<X,\qquad \max(Z,q^{1/10})<d_q<T.$$

Write $B_p=\{\sum_{j=1}^K2^{a_j}\equiv t_p\pmod p\}$ for arbitrary targets $t_p$, and let $U$ be uniform on $(\mathbb Z/M\mathbb Z)^K$, where $M$ is the least common multiple of all the selected orders. Let

$$G=\bigcap_{p\in P_0}B_p^c,\qquad U(G)\ge(\log Z)^{-C_0}$$

for a fixed $C_0>0$. Then, uniformly over the prime sets and targets,

$$U\left(G\cap\bigcap_{q\in Q'}B_q^c\right)\ \ge\ (1-o(1))\,U(G)\prod_{q\in Q'}(1-1/q).\tag{MS′}$$

In particular $c=1/2$ works for all sufficiently large $H$. No product-of-primes budget is needed. The conclusion includes middle orders wholly dividing the head period and arbitrary overlaps among middle orders. It is a result only for complete exponents, not for independent integers in $[0,H)$.

## CHECKED — Inputs and order of quantifiers

1. **Single-prime Fourier bound.** Use the prime-field Bourgain–Glibichuk–Konyagin theorem at exponent $1/20$; see [Kowalski, Theorem 1.1](https://arxiv.org/pdf/2401.04756). Its nonzero-frequency saving is $O(p^{-\nu})$ for a fixed $\nu>0$. Choose $K$ such that $K\nu\ge2$. If the $K$ terms are independent and uniform on any respective multiplicative cosets of a subgroup of size at least $p^{1/20}$, then each additive atom has probability $1/p+O_K(p^{-2})$, uniformly in the target. Translation to each coset only rescales additive frequencies, and the product of the $K$ normalized Fourier coefficients bounds the error after inversion. In particular $U(B_p)\ll_K1/p$ for any dense prime $p<d_p^{10}$; bounded $p$ can be absorbed in the constant.
2. **Sparse head atom bound.** Use the existing project estimate (2) with exponent 4 in *Erdős Problem #10: private research report*, “Bounds for one order”: for all even $K\ge K_4$, $U(B_p)\le 1/p+C_4 d_p^{-4}$ for all $p$. Here it is needed only for $p\ge d_p^{10}$, where the result is $U(B_p)\ll d_p^{-4}$. This is the previously established one-order estimate, not a conjectural joint atom bound. No Fourier estimate on a composite modulus is used in the new proof.
3. **Prime counting.** Use [Brun–Titchmarsh](https://ar5iv.labs.arxiv.org/html/1201.1777#S1) in the form $\pi(x;m,1)\ll x/(\varphi(m)\log(x/m))$ for $x>m$, and Mertens' estimates for primes.

Fix this $K$ first, then the $C_0$ for the head lower bound (5) at that $K$, then the exponent $B>c'C_0+4$ used below. The lower bound on $U(G)$ is an input of MS′; the argument does not assume that a bound proved only at a smaller $K$ automatically transfers. The project proof of (5) uses the same fixed threshold convention for the absolute Fourier moments and the small-head mixing step.

## PROVED — Choosing which exponent coordinates to leave free

If $Q'$ is empty there is nothing to prove. Otherwise $Z<T$. Put $Y=(\log H)^B$. For an integer $d$, denote its $Y$-smooth part by $s_Y(d)$, and put $R_Y(d)=d/s_Y(d)$. Call $q\in Q'$ good if $R_Y(d_q)\ge\sqrt{d_q}$.

The remaining middle primes have negligible total hit mass. Indeed a prime of order $d$ divides $2^d-1$ and is $1\pmod d$. There are at most $d$ such primes, and the $j$-th smallest is at least $1+jd$, so

$$\sum_{p:d_p=d}\frac1p\le\frac{1+\log d}{d}.\tag{1}$$

For every bad middle prime, $d_q=sm$ where $s=s_Y(d_q)>\sqrt{d_q}>\sqrt Z$. By (1), allowing all $m\le T$ and using $1+\log d_q\le 1+\log T$,

$$\sum_{q\in Q'\text{ bad}}\frac1q\ll (1+\log T)^2\sum_{\substack{s>\sqrt Z\\s\ \text{$Y$-smooth}}}\frac1s$$

$$\le (1+\log T)^2 Z^{-1/(2\log Y)}\prod_{\ell\le Y}\left(1-\ell^{-1+1/\log Y}\right)^{-1}.\tag{2}$$

Here and below $\ell$ denotes a prime in exponent space. This is Rankin's bound at $1/\log Y$. The product is $(\log Y)^{O(1)}$: for large $Y$ we have $\ell^{1/\log Y}\le e$ and $\ell^{-1+1/\log Y}\le2^{-1/2}$, so its logarithm is $O(\sum_{\ell\le Y}1/\ell)$. The negative exponent $-\log Z/(2\log Y)=-(\log H)^{c'}/(2B\log\log H)$ dominates every fixed multiple of $\log\log H$. Thus (2) is $o((\log H)^{-D})$ for every fixed $D>0$. Each discarded prime is dense at its full order, so its unconditional hit probability is $O_K(1/q)$ by input 1. A final union bound will therefore cost $o((\log H)^{-D})$.

By the Chinese remainder theorem the blocks $(a_j\bmod \ell^{v_\ell(M)})_{j\le K}$, indexed by primes $\ell\mid M$, are independent under $U$. A test $B_p$ depends only on the blocks with $\ell\mid d_p$. For a good middle prime define

$$I(q)=\{\ell>Y:\ell\mid d_q\},\qquad b_q=1/q+C_K/q^2,$$

where $C_K$ is large enough for input 1. After fixing **all** blocks outside $I(q)$, for each $j$ the residue of $a_j$ modulo $s_Y(d_q)$ is fixed, and its residue modulo $R_Y(d_q)$ is uniform. Consequently the values $2^{a_j}$ are independent and uniform on possibly distinct cosets of the subgroup generated by $2^{s_Y(d_q)}\pmod q$, of size $R_Y(d_q)\ge\sqrt{d_q}>q^{1/20}$. Thus on every outside fiber

$$U(B_q\mid\text{blocks outside }I(q))\le b_q.\tag{3}$$

It is not necessary for any block in $I(q)$ to be absent from the head or from other middle orders. The issue is only how much those other tests cost when temporarily removed.

## PROVED — The total hit weight of tests touching one large block

For each $\ell>Y$, define the touching weight

$$W_\ell=\sum_{\substack{p\in P_0\cup Q'\\\ell\mid d_p}} U(B_p).$$

The head and middle sets are disjoint by order. Dense primes in the sum are at most $X$: for a dense head prime, $p<d_p^{10}\le Z^{10}<X$, and middle primes are in the stated range. Every such $p$ is $1\pmod\ell$. Input 1 and Brun–Titchmarsh give

$$\sum_{\substack{p\le X\\p\equiv1\pmod\ell}}\frac1p\ll \frac{1+\log\log(3X)}{\ell-1}.\tag{4}$$

For clarity, there is at most one prime of this class at most $2\ell$. For the rest, partial summation and Brun–Titchmarsh give an integral bounded by a constant times $(\ell-1)^{-1}\int_{2\ell}^{X}dt/(t\log(t/\ell))$ plus the upper endpoint term, which proves (4); when $X<2\ell$ use only the first part.

For sparse head primes, input 2 and the at-most-$d$ cardinality bound give

$$\sum_{\substack{p\in P_0,\ p\ge d_p^{10}\\\ell\mid d_p}}U(B_p)\ll_K\sum_{\ell\mid d}d\,d^{-4}\ll_K\ell^{-3}.\tag{5}$$

Thus $W_\ell\ll_K(1+\log\log(3X))/(\ell-1)+\ell^{-3}$. Since $|I(q)|\le\log T/\log Y$ for good $q$ and every $\ell\in I(q)$ exceeds $Y$, we get the uniform, deliberately weaker bound

$$D_q:=\sum_{\ell\in I(q)} W_\ell\ll_{K,\eta}\frac{(\log H)(1+\log\log H)}Y.\tag{6}$$

No distribution of prime factors of $p-1$ is needed beyond (4). A clique may be large in cardinality; it is the unconditional weight of overlapping tests that matters.

## PROVED — The lower sieve by local deletion

Order the good middle primes $q_1,\ldots,q_m$ arbitrarily and let $E_0=G$, $E_i=E_{i-1}\cap B_{q_i}^c$. For step $i$, form $F_i$ from the conjunction defining $E_{i-1}$ by deleting every head or already imposed middle test whose order has a prime factor in $I(q_i)$. Then:

- $E_{i-1}\subseteq F_i$, and $F_i$ is measurable on the blocks outside $I(q_i)$.
- $F_i\setminus E_{i-1}$ is contained in the union of the deleted hit events. Hence $U(F_i)\le U(E_{i-1})+D_{q_i}$.

By (3), $U(E_{i-1}\cap B_{q_i})\le U(F_i\cap B_{q_i})\le b_{q_i}U(F_i)$. We do **not** claim that $B_{q_i}$ has probability at most $b_{q_i}$ after conditioning on $E_{i-1}$. Instead,

$$U(E_i)\ge(1-b_{q_i})U(E_{i-1})-b_{q_i}D_{q_i}.$$

For large $H$ all $b_q<1$. Iterating and bounding each subsequent product of $1-b_q$ by 1 on the additive errors gives

$$U(E_m)\ge U(G)\prod_{q\text{ good}}(1-b_q)-\sum_{q\text{ good}} b_qD_q.\tag{7}$$

By Mertens, $\sum_{q\text{ good}}b_q\ll 1+\log\log(3X)$. The sum in (7) is therefore $O_{K,\eta}((\log H)(1+\log\log H)^2/Y)$ by (6). Also $\sum_{q>Z}q^{-2}=O(1/Z)$ by comparison to the integer sum. Hence

$$\prod_{q\text{ good}}(1-b_q)\ge (1-O_K(1/Z))\prod_{q\text{ good}}(1-1/q)\ge (1-O_K(1/Z))V,$$

where $V=\prod_{q\in Q'}(1-1/q)$. Mertens also gives $V\gg_\eta 1/\log H$. The assumed head bound gives $U(G)V\gg_\eta(\log H)^{-c'C_0-1}$. By the choice of $B$, the additive error in (7) is $o(U(G)V)$. Subtract the unconditional total hit mass from (2) to restore all bad middle primes; it is also $o(U(G)V)$. This proves MS′, with a uniform relative error.

## PROVED — Why the earlier construction cannot be turned into a covering by head residues

In the arbitrary-head counterexample, every middle order divided $M_Z=\operatorname{lcm}(1,\ldots,\lfloor Z\rfloor)$. An arbitrary measurable $G$ could therefore be chosen as the union of the middle hits. The property of an actual head survivor event is different: deleting only the head tests that share a specified set of exponent blocks makes the enlarged event independent of those blocks, and the enlargement costs at most the sum of the hit weights of the deleted tests. Equations (4)–(7) quantify this property even after adjoining any number of middle avoidance tests. Conditioning on the whole head period at once would hide it.

The earlier prime sets have bit cost $O(Z^2+Z^v\log Z)=o(H)$ for a fixed $v<3$, so the product cap was not their obstruction. Nevertheless no choice of head residues on those sets, or on any other admissible head obeying the same density bound, can cover its survivors in the complete model using the prescribed dense middle range. Enlarging the product budget alone does not help there. This does not rule out a finite-interval covering; the proof depends on exact product structure of the exponent blocks, and replacing $U$ by sampling in $[0,H)$ is not justified by this argument.

## CHECKED — Independent referee

A private independent referee checked the proof above, taking the project atom estimate and prime-field Fourier bound as inputs. Verdict: PASS. The check covered the outside-block conditioning, the deletion inequality, the smooth-order tail, the sparse-head weight, parameter order, and the relative error budget. The complete-model restriction is essential to the proof as written. No public posting, external contact, or computation was needed.

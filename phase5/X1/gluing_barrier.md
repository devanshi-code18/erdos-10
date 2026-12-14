# Erdős #10: two barriers to unrestricted MS♮

**CHECKED — Findings.** A few common-period blocks cannot capture the unrestricted dense middle-prime mass, even with empty head and logarithmic prime-product cost $o(H)$. Separately, in the range where fixed-depth joint Fourier estimates are valid, a single logarithmic size interval gives a nonvanishing gap between every pointwise lower and upper sieve polynomial of the prescribed level. This applies to the actual complete-model exponent law, not just its independent product benchmark. The two arguments and their distinct scopes follow. Independent referee for these new arguments: pending.

## CHECKED — Setup and order counting

Fix $0<c'<1$, $Z=\exp((\log H)^{c'})$, $\eta>0$ and $b=2+\gamma>2$ fixed. The permitted dense range is $Z<d_q<H^\eta$ and $q<d_q^b$, where $d_q=\operatorname{ord}_q(2)$. The head is empty throughout, so its survivor indicator $1_G$ is 1. These examples satisfy the covering budget for every fixed $A>0$. All logarithms except $\log_2$ are natural.

Every prime of order $d$ divides $2^d-1$ and is $1$ modulo $d$. There are at most $d$ of them, and the $j$-th smallest is at least $1+jd$. Thus

$$\sum_{q:d_q=d}1/q\le(1+\log d)/d.\tag{1}$$

Also, the product of the distinct primes with order at most $D$ divides $\prod_{d\le D}(2^d-1)$, whose logarithm is $O(D^2)$. Consequently, for primes in a dyad $(x,2x]$, the reciprocal mass of those with $d_q\le\max\{Z,(2x)^{1/b}\}$ is

$$\ll \frac{Z^2+x^{2/b}}{x\log x}.\tag{2}$$

This estimate accounts for every failure of $d_q>Z$ or $q<d_q^b$ in that dyad. For $x\ge Z^3/2$ and $x\le H^v$ with fixed $v$, the sum of (2) over $O(\log H)$ dyads is $o(1)$: both $Z^{-1}$ and $Z^{-3(1-2/b)}$ dominate every fixed reciprocal power of $\log H$. Lower/upper partial dyads can be bounded by their full dyads. This avoids any assumption on the fine distribution of multiplicative orders.

## CHECKED — Barrier 1: a quantitative lower bound on the number of transferable period blocks

Fix $0<v<\min(1,\eta)$. Take $Q_*=\{ Z^3<q\le H^v:q\text{ prime},\ d_q>Z,\ q<d_q^b\}$. All these orders are $<H^\eta$ because $d_q<q$. The prime-product cost satisfies

$$\log_2\prod_{q\in Q_*}q\ll H^v\log H=o(H).$$

By (2) and Mertens,

$$\sum_{q\in Q_*}1/q=(1-c')\log\log H+O(1).\tag{3}$$

For a fixed $C>0$, consider any **one** proposed common-period block with an integer $L$ satisfying $\log L\le(\log H)^C$. Allow even the more generous near-period convention

$$d_q/\gcd(d_q,L)\le\sqrt Z$$

for every member; exact divisibility is a special case. A box-transferable polynomial period $L\le H^{1/2-\varepsilon}$, or a head-monomial period $H^{o(1)}$, is well within this allowance. For each member put $g=\gcd(d_q,L)$ and $u=d_q/g$. Then $g\mid L$, $g>\sqrt Z$, and $u\le\sqrt Z$. From (1) and the harmonic sum over $u$,

$$\sum_{q\text{ in block}}1/q\ll(1+\log H)^2\sum_{\substack{g\mid L\\g>\sqrt Z}}1/g.$$

Write $Y=(\log H)^{C+2}$ and $\sigma=1/\log Y$. Rankin's inequality bounds the divisor sum by

$$Z^{-\sigma/2}\prod_{\ell\mid L}(1-\ell^{-1+\sigma})^{-1},$$

where $\ell$ runs over primes. For $\ell\le Y$, we have $\ell^\sigma\le e$ and $\ell^{-1+\sigma}\le2^{-1/2}$ for large $H$; Mertens bounds their product by $(\log Y)^{O(1)}$. For $\ell>Y$, monotonicity gives $\ell^{-1+\sigma}\le e/Y$, and there are at most $\log L/\log 2$ such primes, so their product is bounded. Absorbing the polylogarithmic factors, for all sufficiently large $H$ the block mass is at most

$$\exp\left(-\frac{(\log H)^{c'}}{3(C+2)\log\log H}\right).\tag{4}$$

This is uniform over $L$ and over the selected middle primes. Equations (3)–(4) imply that even to cover a fixed positive fraction of the reciprocal mass below the budget, the number of these blocks must grow at least as $\exp(\Omega((\log H)^{c'}/\log\log H))$. This rules out $O(1)$ or $O(\log\log H)$ blocks, including overlapping covers and covers allowed to discard a vanishing fraction of the mass. It is an arithmetic coverage failure, before any near-independence estimate. It does not rule out larger-period constructions or the substantially different independent-prime boxes of [the Jacobsthal manuscript, §7](https://wcook04.github.io/plectis-atlas/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026.html): those boxes are families of short progression nodes, not a few common exponent periods for the whole sieve. For scale, the component estimate in (4) applies well beyond periods admissible for actual box transfer.

## CHECKED — Barrier 2: a matching aperture is impossible at fixed level in the joint-mixing range

Fix $a=1/2-\varepsilon>0$, the exponent of the prescribed level $H^a$. Choose fixed $0<u<v<\min(1,\eta)$ with $v/u=17/16$. Take $Q$ to be the primes $H^u<q\le H^v$ in the above dense middle range. By (2) and Mertens, its reciprocal mass tends to $\lambda_0=\log(17/16)\in(0,1/8)$ and $V(Q)=\prod_{q\in Q}(1-1/q)\to e^{-\lambda_0}$. The prime-product cost is again $o(H)$. Let $B_q$ be the forbidden sum event with arbitrary fixed targets and $F=1_{\cap_{q\in Q}B_q^c}$.

Sieve polynomials of the stated form have numeric coefficients (which may depend on $H$ and the targets) and are supported on squarefree products of selected primes at most $H^a$. Since every selected prime exceeds $H^u$, their multilinear degree in $x_q=1_{B_q}$ is at most the fixed integer $m=\lfloor a/u\rfloor$. Put $r=m+1$. The following argument allows arbitrary real coefficients; it does not require pointwise sandwiching on Boolean patterns that do not occur for actual exponents.

### CHECKED — All low-weight hit patterns have positive, quantitatively controlled probability

Use a fixed sufficiently large $K$ depending on $b,u,m$. We claim, uniformly for all $S\subseteq Q$, $|S|\le m+2$, and all targets,

$$U\left(\bigcap_{q\in S}B_q\right)=(1+o(1))\prod_{q\in S}1/q.\tag{5}$$

Here $U$ is the complete exponent model. To check the quantifier on $K$, for any additive character on $\prod_{q\in S}q$ reduce to its conductor $c$, a product of at most $m+2$ of the selected primes. At a nontrivial conductor, the character is primitive and the cyclic subgroup generated by 2 has order at least $\max_{q\mid c} d_q>c^{1/(b(m+2))}$. Apply [Bourgain's arbitrary-modulus primitive-frequency estimate, as stated in Kim, Theorem 2.3](https://arxiv.org/pdf/1509.03768#page=3), with exponent $1/(2b(m+2))$, obtaining a normalized saving $O(c^{-\delta})$ for an absolute $\delta>0$ once these parameters are fixed. By independence of the $K$ exponents, the relative additive atom error, after Fourier inversion, is at most $O_K(\sum_{c>1}c^{1-K\delta})$. There are at most $2^{m+2}-1$ conductors and each is at least $H^u$, so $K\delta>2$ proves uniformity in (5). A complete period divisible by all orders makes the one-coordinate subgroup law exactly uniform. This is precisely the fixed-depth joint-mixing regime; the proof makes no claim at a smaller $K$ where (5) has not been shown.

Write $p_S=\prod_{q\in S}1/q$. For any $S$ with $|S|\le r$, one more hit test still falls in (5). A union bound gives

$$U(\{q:x_q=1\}=S)\ge U(\text{hit all of }S)-\sum_{q\notin S}U(\text{hit all of }S\cup\{q\})\ge p_S/2$$

for all sufficiently large $H$, since $\sum_{q\in Q}1/q<1/8$ eventually. Thus all Boolean patterns of weight at most $r$, with all other hits absent, actually occur. No assumptions are made on the other patterns.

### CHECKED — Finite differences force a fixed lower error and a fixed upper error

Suppose $w^-\le F\le w^+$ pointwise on actual exponent tuples. Set $g^-=F-w^-$ and $g^+=w^+-F$, each nonnegative. Evaluate these functions on hit pattern $S$, denoted by $g^\pm(S)$. For every $r$-set $T\subseteq Q$, the degree bound gives, for either polynomial,

$$\sum_{S\subseteq T}(-1)^{|S|}w^\pm(S)=0.$$

Indeed each monomial misses at least one coordinate of $T$, or vanishes on all of these patterns. The analogous alternating sum for $F$ is 1. Hence $\sum_{S\subseteq T}g^\pm(S)\ge1$ for each sign. Multiply by $p_T$ and sum over $T$ of size $r$. With $\lambda=\sum_{q\in Q}1/q<1$, the coefficient of $p_Sg^\pm(S)$ on the resulting left side is at most $\lambda^{r-|S|}/(r-|S|)!\le1$. Using the actual chamber lower bound above yields

$$\mathbb E_U g^\pm\ge\tfrac12\sum_{|T|=r}p_T=\frac{\lambda_0^r}{2r!}+o(1).\tag{6}$$

The last identity follows by expanding $\lambda^r$: ordered tuples with a repeated prime have total weight $O_r((\max_{q\in Q}1/q)\lambda^{r-1})=o(1)$. Equation (6) holds even with unrestricted coefficients. The same proof in the independent Bernoulli product benchmark needs no Fourier or $K$ assumption, because exact pattern probabilities are $p_S\prod_{q\notin S}(1-1/q)\ge p_S/2$.

When the head is empty, the proposed MS♮ matching condition from the referee formulation, §3(c)(ii) would force $\mathbb E_U(w^+-w^-)=o(1)$ on this family: $V(Q)$ tends to a positive constant and $\mathbb E_U w^-\le1$. Equation (6) contradicts that condition in the actual joint-mixing regime, before asking for tail independence. The obstruction does not use a graph of overlapping orders, and changing the block decomposition cannot remove the degree bound. It does not exclude a positive lower floor, a fixed adjustable aperture, a level exponent allowing $m\to\infty$, or a different certificate not consisting of these pointwise divisor polynomials. Nor does the actual-law claim, which uses (5), rule out every possible smaller $K$; the independent product benchmark barrier has no such qualification.

## HYPOTHESIS — A reformulation to test

For a full middle range, replace the vanishing relative aperture by a sufficiently small **fixed** error budget, chosen before $H\to\infty$, and test whether the tail argument can tolerate it. The fixed-level obstruction above is consistent with making the aperture very small by changing the fixed level-to-cutoff ratio; it forbids requiring it to tend to zero at a fixed ratio in the product-mixing regime. A separate approach would still be needed to construct sign-correct global weights and control their mixed tail counts. The complete-model MS′ proof and the common-period case do not by themselves supply such weights.

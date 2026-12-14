# A09: a localized obstruction with optimal logarithmic order

A random residue choice followed by the Chinese remainder theorem removes the extra $\log\log X$ loss in the obstruction from `CANONICAL.md`. Randomness is only a finite averaging argument; the end result applies to actual primes, on every sufficiently large scale.

## 1. General finite shifts (PROVED)

Let $D$ be any set of $B$ distinct integer shifts of one parity, and prescribe the opposite parity to the target $n$. As $B\to\infty$, there is a modulus $W$ and a residue $a\bmod W$ of that target parity such that:

- $\log W\le(2e^{-\gamma_E}+o(1))B$, uniformly in $D$; $\gamma_E$ is Euler's constant.
- For each $d\in D$ there is an odd prime divisor of $n-d$ not exceeding $O(B)$, for every $n\equiv a\pmod W$.

Here an $o(1)$ depends only on $B$, not on the magnitude or positions of the shifts. In particular if $0\le d\le X/2$ and $B\le c\log X$ for a sufficiently small constant, this produces many $n\in[X,2X]$ with no representation $n=p+d$ for $d\in D$: all remainders are greater than their assigned odd prime factors. The obstruction applies in every interval contained in $[X,2X]$ of length much greater than $W$.

**Proof.** Take $y=B/(\log B)^2$ and, independently for every odd prime $p\le y$, choose a uniform class $a_p\bmod p$. For each fixed $d$, the probability of avoiding $d\equiv a_p\pmod p$ for all those primes is $\prod_{2<p\le y}(1-1/p)=(2e^{-\gamma_E}+o(1))/\log B$ by Mertens. Consequently some assignment leaves at most $R=(2e^{-\gamma_E}+o(1))B/\log B$ surviving shifts. Assign each survivor its own distinct prime in $(y,CB]$, with $C$ a large fixed constant; this is possible by the prime number theorem. Set its target residue equal to the surviving shift modulo that prime. The Chinese remainder theorem gives a single class satisfying all conditions, including the required target parity. For the product $W$ of 2 and all used odd primes,

$$\log W\le \log2+\sum_{p\le y}\log p+R\log(CB)\le (2e^{-\gamma_E}+o(1))B.$$

The finite-cover argument can also be made deterministic by greedily choosing each $a_p$ to remove at least the average number of remaining shifts. Small bounded $B$ is handled by assigning distinct fixed primes from the start. If an actual prime 2 were tested, all remainders in the application are greater than $X/2-1$, so it cannot help.

## 2. Exact adaptive dyadic obstruction (PROVED)

Let $k\ge0$ be the number of allowed nonparity low bits, $\delta=0$ for odd targets or $1$ for even targets, and $U=2^j$. Consider all $1\le m\le M$ and all windows $H\le2^m U$, asking for an odd prime with $s_2((n-p)\bmod2^m)\le k+\delta$. Let $X\to\infty$, fix $0<\tau\le1$, and assume $2^M U\le X/2$. If

$$\# D\le \left(\tfrac12 e^{\gamma_E}\tau-\varepsilon\right)\log X$$

for fixed $\varepsilon>0$ and with $D$ the exact canonical union of shifts, then there is a block-independent constant $c>0$ such that **every interval of length $X^\tau$ contained in $[X,2X]$ contains $\gg X^c$ bad targets** of the chosen parity. Indeed §1 yields $W\le X^{\tau-c}$, and every member of the constructed class in each interval is bad. The same class works throughout $[X,2X]$ for a given $X$; its construction can depend on $X$.

Here the exact $D$ count from `CANONICAL.md`, writing $A_m=\sum_{r=0}^k\binom{m-1}{r}$, is

$$|D|=A_M\quad(j=0),\qquad |D|=U+(U/2)\sum_{m=2}^M A_m\quad(j\ge1).$$

For $j\ge1$ and $M\to\infty$ this is $(1+o(1))UM^{k+1}/[2(k+1)!]$, uniformly in $j$. Hence the previous CRT obstruction $UM^{k+1}\ll_k\log X/\log\log X$ strengthens to $UM^{k+1}\ll_k\log X$ (for the stated valid absolute window). For fixed $j$ and $k\ge1$, this yields actual failures at the same order $M\asymp(\log X)^{1/(k+1)}$ where the positive-density theorem in `LACUNARY.md` starts, provided the leading constant is sufficiently small. The density theorem and the obstruction are compatible: positive coverage and many sparse failures coexist.

If $k=0$, fixed $j\ge1$, and $M\sim\beta\log_2 X$, this proves simultaneous failure across **polynomial-size** moduli all the way up to $X^{\beta+o(1)}$ for any

$$0<\beta<\min(1,e^{\gamma_E}\tau\log 2/U).$$

This includes an actual near-diagonal obstruction for a varying dyadic modulus and no nonparity low bits. It says nothing about an adaptive search with larger $k$ and similarly polynomial-size $q$: the number of shifts then grows as a higher power of $\log X$, outside §1. At $j=0$, $k\ge1$, the cardinality $A_M\sim M^k/k!$ gives the corresponding improved obstruction $M^k\ll_k\log X$.

## 3. What it does not show

For fixed $k$ and $M$ a positive fraction of $\log X$, this does not prove misses when $k\ge1$ and $j\ge1$. It does not disprove an unrestricted constant binary budget; a prime can sit in a different class or further from the input. The scale here is a sharp *order* for the density transition at fixed $k,j$, not a sharp leading constant for the full-coverage problem.

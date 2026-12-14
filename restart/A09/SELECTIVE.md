# Exact selective cancellation of dyadic conductors

This is a structural result for possible adaptive weights, not a bound on prime numbers. It strengthens the contiguous-conductor cutoff in `ADAPTIVE.md` to an arbitrary set of conductor levels.

Let $m\ge2$, $q=2^m$, $G=(\mathbb Z/q\mathbb Z)^\times$, $n\in\mathbb Z$ and $\delta\equiv n-1\pmod2$, $\delta\in\{0,1\}$. A weight is admissible if it is nonnegative, nonzero, supported on $n-t\bmod q$ with $0\le t<q$, $t\equiv\delta\pmod2$ and $s_2(t)\le k$. Normalize it to mass 1. Regard its law as the law of $T=t$; write $T_i$ for the bit at index $i$.

## Selected exact conductors (PROVED)

Given any set $S\subseteq\{2,\ldots,m\}$, there exists an admissible weight whose Fourier coefficients vanish on all characters of exact conductor $2^c$ for **each** $c\in S$ if and only if $|S|\le k-\delta$. In particular there is no unstated contiguity restriction in the necessary budget, and exact annihilation always means all characters at the selected levels. The minimum support size at the minimal budget is $2^{|S|}$, and a uniform subcube attains it.

**Proof.** For each $c$, project the measure to odd classes mod $2^c$. The characters of conductor smaller than $2^c$ are exactly those factoring through reduction mod $2^{c-1}$. By finite Fourier inversion, the projection has no coefficients of exact conductor $2^c$ if and only if it agrees on each pair $\{a,a+2^{c-1}\}$ of odd residues. Since $a=n-T$, this is exactly

$$\mathbb P(T_{c-1}=1\mid T\bmod2^{c-1})=\tfrac12$$

for every positive-probability prefix. In ascending order of $c\in S$, iterated conditioning shows that the selected bits are independent fair bits (they may not be independent of subsequent unselected bits). Every selected pattern has mass $2^{-|S|}$; the all-ones pattern forces at least $|S|+\delta$ ones and the distinct patterns force at least $2^{|S|}$ support positions. Conversely take $T=\delta+\sum_{c\in S}\xi_c 2^{c-1}$ for independent fair $\xi_c$. All the required marginals are exactly balanced, and every shift respects the bound. No assumption about the primes is used.

## Approximate version (PROVED)

Let $g_c=\varphi(2^c)$ and let $w_c$ be the projection of the normalized mass to odd residues mod $2^c$. Set

$$D_c=\sum_{\{a,a+2^{c-1}\}}|w_c(a)-w_c(a+2^{c-1})|.$$

For every set of $h$ distinct levels $S$,

$$\sum_{c\in S}D_c\ge h-2(k-\delta). \tag{1}$$

Indeed, on a pair indexed by the low bits of $T$, the summand is its mass times $|1-2\mathbb P(T_{c-1}=1\mid T\bmod2^{c-1})|$. Thus $D_c\ge1-2\mathbb E T_{c-1}$. The total expected nonparity weight is at most $k-\delta$. If the original weight has support size $s$, orthogonality on $G$ after projection, followed by Cauchy–Schwarz over the at most $s$ pairs with nonzero mass, gives

$$\sum_{\operatorname{cond}(\chi)=2^c}|\widehat w(\chi)|^2
=\tfrac12g_c\sum_{\{a,a+2^{c-1}\}}(w_c(a)-w_c(a+2^{c-1}))^2
\ge \frac{g_c D_c^2}{2s}. \tag{2}$$

In particular the same lower bound applies to the $\ell^1$ mass at that level because $|\widehat w|\le1$. This quantifies why an adaptive choice cannot make *most* conductors nearly balanced when $k$ is small: if the mean imbalance on $S$ is $\varepsilon$, then $k-\delta\ge(1-\varepsilon)h/2$. Equation (1) is weaker than the exact result at $D_c=0$; it only uses first moments.

There is another sharp small-imbalance obstruction. For selected levels $c_1<\cdots<c_h$ put $p_i=\mathbb P(T_{c_1-1}=\cdots=T_{c_i-1}=1)$. From the definition of $D_{c_i}$ and its conditional form above,

$$|p_i-p_{i-1}/2|\le D_{c_i}/2.$$

Iterating, if $h>k-\delta$ then $p_h=0$ and

$$\sum_{i=1}^h 2^{i-1}D_{c_i}\ge1.$$

In particular if all selected $D_c$ are below $1/(2^h-1)$ then exact all-ones absence is impossible. This addresses very small individual errors without taking a linear-length contiguous band.

## Optimal total imbalance (PROVED)

For any $h$ specified levels and $K=k-\delta\ge0$, the exact minimum of $\sum_{c\in S}D_c$ among admissible weights is

$$h-2\,\mathbb E\min(\operatorname{Bin}(h,1/2),K). \tag{3}$$

Only the number of levels matters. To attain it, set unselected bits other than parity to zero. Reveal selected bits in ascending order as independent fair coin flips until the $K$-th one, and set all subsequent bits to zero. Each fair step costs zero imbalance and each forced step costs one. The number of ones equals in law $\min(\operatorname{Bin}(h,1/2),K)$ and the total imbalance is $h$ minus twice the expected number of ones.

For optimality, conditioning only on prior selected bits can only reduce the cost, by conditional Jensen for $|1-2p|$. For this smaller cost let $V(t,K)$ be the optimum over the next $t$ selected positions. For $K>0$, its dynamic-programming candidates are $1+V(t-1,K)$, $\big(V(t-1,K)+V(t-1,K-1)\big)/2$, and $1+V(t-1,K-1)$: the objective for choosing probability $p$ of a one is affine on each of $[0,1/2]$ and $[1/2,1]$, so a minimum lies at $p=0,1/2,1$. The base cases are $V(t,0)=t$ and $V(0,K)=0$. The proposed formula for $t-1$ is nonincreasing in $K$ and the difference $V(t-1,K-1)-V(t-1,K)$ is at most 2, since the two capped binomial variables differ by at most 1. Thus the fair candidate always wins; induction proves optimality of the stopped-fair strategy and (3). This recovers exact annihilation only at $K\ge h$ and improves the crude bound (1) by the binomial tail term.

## Analytic scope

If an analytic method isolates a short list of obstructing conductor levels, the subcube eliminates them exactly, paying one power per level. It does not eliminate the critical-line term coming from the other levels. In particular the explicit-formula lower bound on the sum of absolute zero contributions in `ADAPTIVE.md` applies to the subcube too. To reach $H/q=n^{o(1)}$ one still needs cancellation of zeros across their phases or a genuinely different lower-bound method. A zero-free region at the known width does not imply this cancellation.

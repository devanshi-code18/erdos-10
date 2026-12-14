# Stability even at full averaged level and square-root pointwise error

This is a single-model obstruction for what counts-only consequences of strong conjectures can prove. It does not assert that the modified set has an Euler product or satisfies a hypothesis about zeros.

## Theorem (PROVED)

There is a single subset $\mathcal P_{1/10}$ of the actual primes such that infinitely many $n$ have no representation with any allowed $p\in\mathcal P_{1/10}$ at shift weight $\le(\log_2n)/10$. Nevertheless, changing to this subset preserves simultaneously:

1. Any cumulative or translated pointwise count bound with the usual square-root absolute error $O(\sqrt X(\log(qX))^C)$, uniformly in moduli and classes (endpoints at most $X$), whenever the bound holds for actual primes.
2. The full family of Elliott–Halberstam statements with every fixed level $Q\le X^{1-\varepsilon}$ and arbitrary logarithmic saving, if granted for actual primes. This includes maximal upper endpoints and permits the main term based on the overall prime count.
3. All the unconditional counting, short-interval, and fixed-order digital statements listed in `SHARPNESS.md` and `STRUCTURE.md` at $b=1/10$.

The exact model is that of `SHARPNESS.md` at $b=1/10$. It has no uniform sublogarithmic budget, not merely failure for one prescribed function $o(\log n)$.

**Proof.** The deleted set $E$ through $X$ has cardinality $B\le X^{H_2(1/10)+o(1)}$ and $H_2(1/10)<1/2$, as one verifies exactly from $10^{10}<2^5\,9^9$. A log-weighted AP count with any endpoints up to $X$ changes by at most $B\log X=o(\sqrt X)$, proving (1); prime powers can be left in the modified von Mangoldt function. Statement (3) was already proved.

For (2), write $M_q=\max_a\#\{p\in E:p\equiv a\pmod q\}$. Nonnegativity bounds the maximum deleted count in any shorter interval by $M_q$. For every $q$ with $M_q>0$, the term $M_q(M_q-1)$ counts ordered distinct pairs in one chosen class; therefore

$$\sum_{q\le Q}(M_q-1)_+^2\le \sum_{p\ne p'\in E}\tau(|p-p'|)\le B^2 X^{o(1)}.$$

Using the maximal order bound for the divisor function and Cauchy–Schwarz gives

$$\sum_{q\le Q}M_q\le Q+\sqrt Q\, B X^{o(1)}.$$

For every fixed $\varepsilon>0$ and $Q\le X^{1-\varepsilon}$ this is $O(X^{1-c_\varepsilon})$ for some $c_\varepsilon>0$, uniformly in all requested residues and endpoints; replacing logarithm-weighted counts costs only $\log X$. If the main term is instead changed to reflect the total number of undeleted primes, that perturbation contributes $O(B\log^2 X)$ after summing over $q$, since $\sum_{q\le Q}1/\varphi(q)\ll\log(2Q)$. This is also a power saving. No uniformity as $\varepsilon\downarrow0$ is claimed, just as in the usual form of Elliott–Halberstam.

**Many exceptions under the same counting envelopes.** For every fixed $0<\rho<1/2$, a model with properties (1)–(3) has some $b_0>0$ and at least $X^\rho$ distinct targets with no shift of weight $\le b_0\log_2 n$ in infinitely many dyadic-size blocks. Choose $\delta,b_0>0$ with $H_2(\delta)>\rho$ and $H_2(\delta+b_0)<1/2$ (possible by continuity and strict monotonicity below $1/2$). Use the same construction at anchored weight $b=\delta+b_0<b_*$. At an anchor $N=2^L-1$ take every $n=N-d$ with $d<2^{L-2}$ and $s_2(d)\le\lfloor\delta L\rfloor$. A witness $p$ at $n$ would imply $s_2(N-p)\le s_2(d)+s_2(n-p)\le bL$ by subadditivity, contradicting the deletion. Stirling counts $2^{(H_2(\delta)+o(1))L}$ such targets in $[2^{L-1},2^L)$. Statements (1)–(3) use only $H_2(b)<1/2$ and otherwise work without change. This strengthening concerns bad targets for a single prime subset; it is not a lower bound on the exceptional set for actual primes.

The same finite argument also applies to short-interval summed error bounds with maximum over locations and classes: with length $H$ and $Q\le H^{1-\varepsilon}$, the change is of power-saving order relative to $H$ whenever $H\ge X^{2H_2(b)+\eta}$, for fixed $\eta>0$. This optional statement uses the global deletion count and therefore does not require simultaneous concentration of the deletions in the intervals. It is more useful with a smaller $b$ (any fixed positive $b$ allowed by the argument).

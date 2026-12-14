# Constant-ratio adaptive windows: sharp density scale

The result is about a fraction of targets, not every target. It works with actual primes and requires no conjecture.

## Theorem (PROVED)

Fix a positive integer $k$ and a fixed dyadic progression of targets $n\equiv b\pmod{2^r}$ ($r\ge0$), and restrict to one parity (if needed take $r\ge1$). Write $\delta=0$ for odd $n$ and $1$ for even $n$. Fix integers $M,j\ge1$ with $2^{r+(k+2)M+j}\le X/4$, and put $U=2^j$ and $\lambda=U M^{k+1}/\log X$.

A proportion $\gg_{k,r}\min(1,\lambda)$ of the targets $X\le n\le2X$ have at least $c_{k,r}\lambda$ distinct prime witnesses for a dyadic-window representation. Each witness satisfies, for some $r+(k+1)M\le m<r+(k+2)M$,

$$0<n-p<2^{m+j},\qquad s_2((n-p)\bmod 2^m)\le k+\delta.$$

The high quotient is $<U$, so $F(n)\le k+\delta+j$ there. Conversely for **all** admissible exponents $1\le m\le r+(k+2)M$ in this same window range and at this budget on low bits, the proportion cannot exceed $O_{k,r}(\min(1,\lambda))$. Thus the order is sharp for positive density. In particular $j=1$ gives a constant ratio $H/q=2$ already at $m\asymp(\log X)^{1/(k+1)}$, with total budget $k+1$ on odd targets; if $m\le o((\log X)^{1/(k+1)})$ at a fixed ratio, coverage has density zero. The Erdős problem asks for all targets and is not decided by this theorem.

## Proof

Take, for each $i=1,\ldots,k$, a free exponent $a_i\in\{r+(i-1)M+1,\ldots,r+iM\}$. Independently take $r+(k+1)M\le m<r+(k+2)M$ and $U/2\le u<U$. Use the shifts

$$d=2^m u+\sum_{i=1}^k2^{a_i}.$$

These are all distinct: the top bit identifies $m$ (it is $m+j-1$), the remaining high bits identify $u$, and the disjoint low blocks identify the $a_i$. All are even and are divisible by $2^r$. There are $S=(U/2)M^{k+1}$, all bounded by $D=2^{r+(k+2)M+j}\le X/4$. First treat odd targets. Put $R(n)=\sum_d1_{\mathbb P}(n-d)$ for $n\equiv b\bmod2^r$ and $n$ odd. The prime number theorem in a fixed reduced class (or the ordinary theorem with parity automatic) gives $\sum_n R(n)\asymp_r S X/\log X$ uniformly over the shifts, since the prime-counting intervals have length $X$ and both endpoints are comparable to $X$.

For $d\ne d'$ the classical two-prime upper-bound sieve gives

$$\#\{n\in[X,2X]:n-d,n-d'\ \mathrm{prime}\}\ll\frac{X}{\log^2 X}\prod_{p\mid(d-d'),\ p>2}\left(1+\frac{1}{p-2}\right). \tag{1}$$

This is uniform in the even difference $0<|d-d'|\le D$ (the fixed progression can be omitted for an upper bound). The usual Selberg upper-bound sieve is applied to the two distinct linear forms, or one can use its standard statement for prime pairs at an even distance. The factor at 2 is an absolute constant here. For example, see the prime-pair sieve input in [Ding–Zhai, *A generalization of the Romanoff theorem*](https://ar5iv.labs.arxiv.org/html/2401.15892).

The mean of the product in (1) over ordered distinct pairs of these shifts is $O_k(1)$, uniformly in $M,U$. For an odd squarefree $f$, denote $w(f)=\prod_{p\mid f}(p-2)^{-1}$ and $o(f)=\operatorname{ord}_f(2)$ (put $w(1)=o(1)=1$). Expanding the product gives $\sum_{f\mid d-d'}w(f)$ over odd squarefree $f$. There are two regimes.

- If $U\ge M$, fix every label except the first $u$. Since $2^m$ is a unit mod $f$, the condition $f\mid d-d'$ restricts $u$ to one class. Its probability is at most $1/f+2/U$. Sum with weights $w(f)$ over $f\le D$. The sum $\sum_f w(f)/f$ converges by its Euler product. Also $\sum_{f\le D}w(f)\ll \log(2D)\ll_{k,r}M+j\ll_{k,r} U$, by Mertens and $j=\log_2 U$. Thus the result follows in this regime.
- If $U<M$, fix all labels except the first $a_1$. The condition on $a_1$ is either impossible or one class mod $o(f)$, giving probability at most $1/o(f)+1/M$. Since $j\ll M$, the second term is again harmless. For the first,

$$\sum_{f\text{ odd squarefree}}\frac{w(f)}{o(f)}<\infty.$$

To see this, for $o(f)\le Y$, $f$ divides $K_Y=\prod_{1\le v\le Y}(2^v-1)$. Its logarithm is $O(Y^2)$. For primes $p\mid K_Y$ with $p>Y^2$, $\sum 1/(p-2)=O(1/\log Y)$ by bounding their number by $\log K_Y/(2\log Y)$. For smaller primes Mertens gives $\prod_{2<p\le Y^2}(1+1/(p-2))\ll \log(2Y)$. Thus $\sum_{o(f)\le Y}w(f)\ll\log(2Y)$, and dyadic summation proves convergence.

Here the probabilities can overcount pairs with $d=d'$, but the product expansion was truncated at $f\le D$ and applied only to the distinct pairs. All weights are nonnegative, so overcounting is safe. Combined with (1) and the diagonal term, this proves $\sum_n R(n)^2\ll_{k,r} X(\lambda+\lambda^2)$. Choose $c_{k,r}>0$ small enough that the terms $R(n)<c_{k,r}\lambda$ account for at most half the first moment. Cauchy–Schwarz gives $\gg_{k,r} X\lambda/(1+\lambda)$ targets with $R(n)\ge c_{k,r}\lambda$. The units count or denominator of the progression is fixed and absorbed. On even targets apply the same result to odd $n-1$ in the corresponding dyadic progression and add the unit bit; the even differences before adding 1 are strictly below the even endpoint, so the window survives. The shift of the endpoints of the target block by one is harmless in the uniform first/second moment argument.

For the upper bound, the canonical-modulus count in `CANONICAL.md` gives $O_k(U M^{k+1})$ shifts at permitted parity. Each shift can reach $O(X/\log X)$ targets through a prime; the trivial bound is the number of targets. A fixed progression changes only the constant. This gives the claimed matching order. For odd inputs with budget $k+1$, even without progression, cardinality alone shows that allowing **all** shifts of at most $k+1$ ones with $d<H$ cannot give positive density if $\log H=o((\log X)^{1/(k+1)})$.

## Where this stops

The upper-bound sieve yields a second moment $O_{k,r}(X\lambda^2)$ when $\lambda\to\infty$, not a centered variance $o(X\lambda^2)$. Even that improved variance would address density one, not pointwise coverage. The actual CRT construction in `CANONICAL.md` already produces uncovered targets for every large dyadic scale when $M\ll_k(\log X/(U\log\log X))^{1/(k+1)}$ and $U\le (\log X)^\nu$, $\nu<1$. The two results give distinct sharp information: about positive density and about surviving pointwise exceptions. Neither is interchangeable with an averaged statement about residues.

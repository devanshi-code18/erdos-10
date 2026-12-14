# Fixed-budget coverage inside each short arithmetic progression (PROVED)

This transfer localizes the sharp density result in `LACUNARY.md`. It does not improve the all-target bound.

Let $k,j\ge1$ be fixed integers, $q=2^r$ a power of two with $r\ge1$, and $a$ an odd class. Let $I=(x,x+H]$ with $x\asymp X$, $H\le X/4$, $H/q\ge X^\kappa$ for some fixed $\kappa>0$. Assume a uniform lower bound

$$\#\{p\in I-d:p\equiv a\pmod q\}\gg H/(q\log X)$$

for $0\le d\le H/4$, $q\mid d$. Put $M=\lceil(\log X)^{1/(k+1)}\rceil$. Then a uniformly positive proportion of $n\in I$ with $n\equiv a\pmod q$ have a prime witness in the **same** class $a$, with

$$0<n-p<q\exp(C_k(\log X)^{1/(k+1)}),\qquad s_2(n-p)\le k+j.$$

There is such a witness with $d=n-p$ satisfying the dyadic test of `LACUNARY.md`, for $m$ in the range $r+(k+1)M\le m<r+(k+2)M$ and window ratio $2^j$; the maximum endpoint multiplies the constant by $2^j$ (absorbed for fixed $j$ and sufficiently large $X$). Even targets in class $a+1$ are obtained by applying the result on $I-1$ and adding a unit bit. In particular the hypothesis is supplied unconditionally, for all such endpoints and classes, by:

- Chen–Gupta–Li v2, Corollary 1.5, for any fixed slack $H/q\ge X^{17/30+\varepsilon}$ and $q$ any power of two for which $H\le X/4$;
- Alweiss–Luo, Theorem 2.3, for $H\ge C X^{21/40}$ and $q\le(\log X)^A$ with fixed $A$ (a comparable multiplicative constant $C$ absorbs the scale convention).

**Proof.** Use exactly the shifts of `LACUNARY.md` with the stated $r,k,M,j$. They are multiples of $q$, of total number $S=2^{j-1}M^{k+1}\asymp\log X$, and their maximum is $<q\exp(O_{k,j}((\log X)^{1/(k+1)}))=o(H)$. The first moment is $\gg S H/(q\log X)$. For the second moment let $v=(n-a)/q$, ranging over a real interval of length $Y=H/q$. If $d\ne e$ are two shifts, the needed primes are $a+q(v-d/q)$ and $a+q(v-e/q)$. The upper-bound sieve estimate derived below gives

$$\#\{v:\text{both are prime}\}\ll_\kappa \frac{H}{q\log^2 X}\prod_{p\mid (d-e)/q,\ p>2}\left(1+\frac1{p-2}\right).$$

The product mean proved in `LACUNARY.md` applies to $d/q,e/q$ (divide out the common bit offset and set its $r$ to zero). This gives a second moment $\ll H/q$; its diagonal follows either from the same sieve with one form or by bounding it with the counting Brun–Titchmarsh theorem on $(I-d)\cap(a\bmod q)$ (here $H/q$ grows by a fixed power). Cauchy–Schwarz proves positive proportion. All witness primes lie within the stated bound by the construction of $d$.

**Uniform sieve justification.** Take $z=Y^{1/10}$ and sieve by odd primes $p<z$. Since each prime under test is $\asymp X$, genuine pairs survive. The number of forbidden roots mod $p$ is $\nu(p)=1$ for $p\mid(d-e)/q$ and $2$ otherwise, since $q$ is a unit at odd primes. For odd squarefree $b$, Chinese remaindering gives $Y\nu(b)/b+O(\nu(b))$ solutions divisible in the product, uniformly in the interval placement. The classical Selberg upper-bound formula ([*Lectures on sieves*, §2](https://arxiv.org/pdf/math/0209360)) is $Y/G(z)+O(\sum_{b<z^2}6^{\omega(b)})$, where $G(z)=\sum_{b<z} g(b)$ over odd squarefree $b$ and $g(p)=\nu(p)/(p-\nu(p))$. The error is $O(z^3)$ since $6^{\omega(b)}\ll b^{1/2}$. Compare to $g_0(p)=2/(p-2)$ on odd primes, a baseline with denominator $G_0(z)\gg (\log z)^2$: its weights dominate the multiplicative weights with local factor $2/p$. Expand $\prod_{3\le p\le z^\eta}(1+2/p)\gg (\log z)^2$ for a small fixed $\eta>0$ by Mertens; in the associated normalized product measure, the mean of $\log b$ is $O(\eta\log z)$ by partial summation and Chebyshev, so at least half the weight lies below $z$ for small $\eta$. Now $g_0(p)=g(p)+h(p)$ where $h$ vanishes outside the odd prime divisors of $(d-e)/q$ and there equals $p/((p-2)(p-1))$. Expanding the difference term prime by prime gives $G_0(z)\le G(z)\prod_{p\mid(d-e)/q,p>2}(1+h(p))$, bounded above by a constant times $G(z)$ times the displayed sieve product, since the difference of local factors is $O(p^{-2})$. Finally $\log z\asymp_\kappa\log X$, and $z^3=o(Y/\log^2 X)$. This verifies the necessary short-segment upper bound, without assuming global prime-pair estimates localize to arbitrary short intervals.

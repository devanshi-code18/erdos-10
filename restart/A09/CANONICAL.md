# Exact size of the adaptive dyadic search

Fix $1\le m_0\le m_1$, $j,k\ge0$, and required difference parity $\delta\in\{0,1\}$. Let $S$ be the set of nonnegative differences $d\equiv\delta\pmod2$ for which there is an $m_0\le m\le m_1$ with $d<2^{m+j}$ and $s_2(d\bmod2^m)\le k$. For $d>0$ let $\ell=\lfloor\log_2 d\rfloor$.

**PROVED.** The only modulus exponent that needs testing for a given $d$ is

$$m_*(d)=\max(m_0,\ell-j+1).$$

If $m_*(d)>m_1$ the difference is out of range. Otherwise the absolute range condition holds there, and increasing $m$ only increases the binary weight of the low word. Take $m_*(0)=m_0$. This argument does not assume a modulus can be chosen without examining $p=n-d$.

With $A_m=\sum_{r=0}^{k-\delta}\binom{m-1}{r}$ (zero for $k<\delta$), one therefore has the exact count

$$|S|=\begin{cases} A_{m_1},& j=0,\\ 2^j A_{m_0}+2^{j-1}\sum_{m=m_0+1}^{m_1}A_m,&j\ge1.\end{cases}$$

Indeed for $m=m_0$ every one of the $2^j$ high words is allowed. For each larger $m$ the highest bit of $d$ is exactly $m+j-1$, leaving $2^{j-1}$ high words and $A_m$ low words. For fixed $j\ge1$ and $k\ge\delta$, if $m_0,m_1,m_1-m_0$ are proportional to $L=\log_2 n$, this is $\asymp_{j,k} L^{k-\delta+1}$, one extra factor of $L$ over a fixed modulus. For $j=0$, choosing the largest modulus is always optimal. The formula counts differences only. If $n$ is below the endpoints of some candidate windows, candidates with $n-d<2$ must separately be removed; in the computations all windows lie below $n/2$ in length.

## Actual prime obstruction with smaller moduli (PROVED)

Fix a parity $\delta$ (0 for odd targets, 1 for even) and a low budget $k\ge\delta$. For $j\ge1$ set $r=k-\delta+1$. Let $X$ be arbitrarily large, and choose an integer $j=j(X)\ge1$ with $2^j\le(\log X)^\nu$ for some fixed $\nu<1$. If

$$M=\left\lfloor c_k\left(\frac{\log X}{2^j\log\log X}\right)^{1/r}\right\rfloor$$

for a sufficiently small constant $c_k>0$, there exists $n\in[X,2X]$ of the specified parity such that **every** choice $1\le m\le M$ and $H\le2^{m+j}$ misses the odd-prime low-weight classes at budget $k$. In particular a fixed $j$ cannot work pointwise when restricted to $m\le c_{k,j}(\log n/\log\log n)^{1/(k-\delta+1)}$. For $j=0$ and $k>\delta$, the same proof gives the larger exponent $1/(k-\delta)$ on $\log X/\log\log X$. If $k=\delta$ and $j=0$, the only candidate is $n-\delta$, which can simply be chosen composite.

Proof: by the exact count above, with $m_0=1,m_1=M$, the difference set has at most $B\ll_k2^j M^r$ elements (and $B\ll_k M^{k-\delta}$ when $j=0$). Assign one distinct odd prime $p_d$ to each difference $d$, taking the first $B$ odd primes. The prime number theorem gives $\log(2\prod_d p_d)\ll B\log(2B)$ and $\max p_d\ll B\log(2B)$. By selecting $c_k$ small enough, the combined Chinese remainder modulus is $\le X^{1/2}$. Solve $n\equiv d\pmod{p_d}$ together with $n\equiv1+\delta\pmod2$. Some solution lies in $[X,2X]$. Every difference is at most $2^{M+j}=X^{o(1)}$, and every assigned prime is $O(\log X)$, so $n-d>p_d$ and is composite. This is an obstruction using actual primes, but only in the displayed subpolynomial modulus range. The factor $B\log B$ in the construction explains why it does not extend to the polynomial-size dyadic band even with fixed budgets.

**HEURISTIC, not a primality theorem.** In a naive independent model with odd-prime rate $2/\log n$ at each tested positive odd candidate, the extra factor of $L$ improves the predicted coverage threshold. It cannot be used as a proof: already at $j=1,\ k=1$ for odd inputs, the union still has total budget at most two and Crocker's actual infinite exceptions apply. Arithmetic correlations can overwhelm that independence approximation.

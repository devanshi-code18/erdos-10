# A09: selected residues in mean square and sparse Fourier mass

This note contains two independent transfers. The unconditional arithmetic-progression result is a density-one statement, not uniform in all targets. The improved uniform budget below assumes the Generalized Riemann Hypothesis (GRH).

## 1. The diagonal target survives averaging over residues (PROVED)

For fixed $q=2^m\ge2$, let

$$E_q(y,h,a)=\pi(y;q,a)-\pi(y-h;q,a)-\frac{1}{\varphi(q)}\int_{y-h}^y\frac{dt}{\log t},\quad V=\sum_{a\,\mathrm{odd}\bmod q}\int_{X/2}^{2X}|E_q(y,h,a)|^2dy.$$

Assume $q\le h\le X/4$. For $n\in[X,2X]$ put $\delta_n=0$ for odd $n$ and $1$ for even $n$, and let $a_n=n-\delta_n\bmod q$. Then

$$\#\{n\in[X,2X]\cap\mathbb Z:\pi(n;q,a_n)-\pi(n-2h;q,a_n)<h/(4\varphi(q)\log X)\}\ll \frac{\varphi(q)^2\log^2 X}{q h^2} V. \tag{1}$$

Proof: a bad $n$ gives $|E_q(y,h,a_n)|\gg h/(\varphi(q)\log X)$ throughout $y\in(n-q,n]$, because $(y-h,y]\subseteq(n-2h,n]$ and the logarithmic integral is at least $h/\log(2X)$. For fixed parity and a fixed odd class $a$, those $n$ lie on one lattice of spacing $q$, so these $y$ intervals are disjoint. Sum their contributions; counting both parities costs at most a factor 2. This removes the usual lost factor $q$ in selecting $a=a_n$ from a mean-square statement. There is no implication to every $n$.

**Unconditional consequence.** Fix $\beta>0$ and $\epsilon>0$ with $\beta+1/6+\epsilon<1$. On each dyadic scale $X$, take $q=2^{\lfloor\beta\log_2 X\rfloor}$, $h=q X^{1/6+\epsilon}$. Then all but

$$O_{\beta,\epsilon}\left(X\exp\big[-c_{\beta,\epsilon}(\log X)^{1/4}(\log\log X)^{-3/4}\big]\right)$$

integers $X\le n\le 2X$ have $\gg h/(q\log X)$ odd primes in their *specified* class $a_n$ in $(n-2h,n]$. The dyadic abundance refinement gives

$$F(n)\le \big(1/12+\epsilon/2\big)\log_2 n+O_{\beta,\epsilon}\big(\sqrt{\log n\log\log n}\big)$$

for those inputs, with a genuine polynomial modulus.

To verify the analytic input: use [Harm v2, Theorem 2.11](https://arxiv.org/pdf/2507.15334) with $A=12/5$, $g(q,T)=(\log(qT))^{O(1)}$ from Huxley's classical fixed-modulus zero-density bound (quoted explicitly around (4.11) in [Choi–Liu](https://doi.org/10.4153/CJM-2002-004-4)). The primitive-character version sums over conductors dividing $2^m$ with at most an extra logarithmic factor. Condition 1.1 holds for the powers of two with a zero-free width $\eta(T)=c[\log(Q(T+3))\log\log(Q(T+3)+3)]^{-3/4}$, $Q=O(X^\beta)$: use [Iwaniec's region as quoted in Banks–Shparlinski, (2.5)](https://arxiv.org/html/2610.19597v1), the usual zeta zero-free region for the principal character, and note the only real primitive conductors are 4 and 8. Implicit constants in the zero-free scale can be chosen absolute. Thus $B=0$ in Theorem 2.11, and $\eta(X^{2/A})^{-1}\log(g(q,X)\log^{2+\varepsilon}qX)=o(\log X)$. The theorem applies in the stated range and gives

$$V\ll \frac{h^2 X}{\varphi(q)}\exp\big[-c_1(\log X)^{1/4}(\log\log X)^{-3/4}\big],$$

absorbing the logarithmic factor. Apply the theorem on $[X/2,X]$ and $[X,2X]$ with the same $h,q$; fixed parameter margins absorb rescaling by 2. Insert this in (1). This application uses Huxley's logarithmic loss, not an unsafe substitution of a fixed $(qT)^\eta$ error factor into Harm's near-boundary argument. A secondary source for the Huxley bound suffices here; nothing depends on the 2019 cumulative Banks–Shparlinski theorem.

**Conditional density-one consequence.** Under GRH, [Harm v2, Corollary 2.10](https://arxiv.org/pdf/2507.15334) gives $V\ll Xh$ when $h\ge q\log^{2+\varepsilon}(qX)$. For any fixed $0<\beta<1$ and $B>2$, take $h=q(\log X)^B$ and $q\asymp X^\beta$ dyadic. Equation (1) gives at most $O(X(\log X)^{2-B})$ exceptions. For all other $n$, the single-class hit gives $F(n)\le B\log_2\log n+O(1)$. This does not give an $O(\log\log n)$ bound for every large $n$.

## 2. Conditional all-target bound with polynomial moduli via sparse high shifts (PROVED under GRH)

Fix $\beta,\gamma,\alpha>0$ with $\beta+\gamma<1$, $\alpha<(1-\beta-\gamma)/2$, and

$$ (1-\beta-\gamma)H_2\left(\frac{\alpha}{1-\beta-\gamma}\right) > \max(1-2\gamma,0). \tag{2}$$

Under GRH, for all sufficiently large $n$, one can choose a *translated* window of length $D\asymp n^{\beta+\gamma}$ below $n$, from a family defined by high shifts of weight $\lfloor\alpha\log_2 n\rfloor$, and find a prime in $n-\delta_n\bmod q$ for $q=2^{\lfloor\beta\log_2 n\rfloor}$. The resulting bound is

$$F(n)\le (\alpha+\gamma/2)\log_2 n+O_{\alpha,\beta,\gamma}\big(\sqrt{\log n\log\log n}\big).$$

Proof. Let $D=2^{\lceil(\beta+\gamma)\log_2 n\rceil}$ and $M=\lfloor\log_2(n/(4D))\rfloor$. Choose integers $b<2^M$ of weight $\lfloor\alpha\log_2 n\rfloor$. Their windows $I_b=(n-D(b+1),n-Db]$ are disjoint inside $[3n/4,n]$. Use the common odd class $a=n-\delta_n\bmod q$ and the interval variance at length $h=D/2$. If $I_b$ has less than $D/(8\varphi(q)\log n)$ prime mass in this class (unweighted), then every $y$ in the top half of $I_b$ has $|E_q(y,D/2,a)|\gg D/(q\log n)$, since the inner interval is contained in $I_b$. Under GRH, $V\ll nD$, so there are $O(nq^2 D^{-2}\log^2 n)$ bad windows. Stirling and (2) imply that the sparse high labels furnish more windows than this number. In a good window the differences are $Db+qu+\delta_n$, with $u<D/q$, and one prime has $s_2(u)\le\frac12\log_2(D/q)+O(\sqrt{\log n\log\log n})$ by the dyadic abundance argument. The blocks occupy disjoint bits. This is a bound for all inputs, but neither an unconditional result nor a one-window hit close to $n$. For example, $(\beta,\gamma,\alpha)=(0.01,0.3923,0.041)$ satisfies (2) and gives coefficient $0.23715$. A direct integral-power certificate is in `check_mean.py`.

The same construction for $q=2$ lets $\beta=0$ and minimizes the limiting coefficient at $0.2368377598\ldots$. In detail, write $H_2(t)=(1-2\gamma)/(1-\gamma)$ and minimize $1/2+(t-1/2)/(2-H_2(t))$ over $0<t<1/2$. Its derivative changes sign at $H_2(t)+(1/2-t)H_2'(t)=2$, equivalently $t(1-t)=1/16$. This computation describes the limit of the method and does not assert the exact endpoint bound: the entropy inequality must be strict.

## 3. Sharp scale of additive Fourier mass, and the typical multiplicative scale (PROVED)

Fix integer $k\ge0$ and a parity $\delta\in\{0,1\}$ with $k\ge\delta$. Let $q=2^m$, and $S=\{0\le t<q:s_2(t)\le k,\ t\equiv\delta\bmod2\}$, $s=|S|$. The statements below keep $k$ fixed; constants can grow with $k$.

**Bounded multiplicity of additive pair sums.** Every residue $a\bmod q$ has at most $D_k=2^{2k+1}\sum_{j=0}^{2k}\max(1,2k)^j$ ordered representations as $t_1+t_2\bmod q$ with $t_i\in S$. Each sum comes from the ordinary integer $a$ or $a+q$; its binary expansion can be reversed to a multiset of at most $2k$ powers by at most $2k$ binary splits, at most $2k$ term choices at each split. Then assign each term to an ordered summand, at most $2^{2k}$ choices. This overcounts, which is harmless. Therefore the additive energy is at most $D_k s^2$. Parseval and Hölder, in unnormalized Fourier convention, give

$$D_k^{-1/2}q\sqrt s\ \le \sum_{c\bmod q}|\widehat{1_S}(c)|\ \le q\sqrt s.$$

Indeed $\|\hat f\|_1\ge\|\hat f\|_2^3/\|\hat f\|_4^2$, using $\|\hat f\|_2^2=qs$ and $\|\hat f\|_4^4=qE_+(S)$. Thus even at the best translate $n-S$, a uniform additive exponential-sum bound with no cancellation across the frequencies improves its single-class threshold only by a factor of order $\sqrt s$, not $s$.

**Multiplicative energy after translation.** Average over the $n\bmod q$ with $n-\delta$ odd, and put $C(n)=n-S$ in $G=(\mathbb Z/q\mathbb Z)^\times$. Then

$$\mathbb E_n E_\times(C(n))\ll_k s^2.$$

Proof: for $a=t_1+t_2\bmod q$ and $b=t_3+t_4\bmod q$, the product equality reduces to $(a-b)n\equiv t_1t_2-t_3t_4\pmod q$. If $a=b$, there are at most $D_k s^2$ quadruples by the additive result. If $a\ne b$, write $m-v_2(a-b)=l$ ($1\le l\le m$); the probability in the chosen parity is at most $2^{1-l}$. The canonical representative of each pair sum has weight at most $2k$ (remove the top bit of an ordinary sum if needed). For fixed $a,l$ there are at most $\sum_{j\le2k}\binom l j$ such representatives $b$ with the same low $m-l$ bits, and each contributes at most $D_k$ ordered pairs for $(t_3,t_4)$. Sum the convergent series $\sum_l 2^{1-l}\sum_{j\le2k}\binom l j$ and then sum over the $s^2$ first pairs. The claim follows. Consequently for any fixed $\lambda>0$, outside at most a $\lambda$ fraction of $n$ in the specified parity one has both $E_\times(C(n))\ll_{k,\lambda}s^2$ and

$$\sum_{\chi\bmod q}|\widehat{1_{C(n)}}(\chi)|\asymp_{k,\lambda}\varphi(q)\sqrt s.$$

This follows by Markov and multiplicative Parseval/Hölder. Translation is not being assumed to preserve multiplicative energy. It is averaged by the linear equation displayed above. No bound on the phases of the prime twists follows from this estimate, and the statement does not rule out choosing nonuniform adaptive weights (see `ADAPTIVE.md` for that separate obstruction).

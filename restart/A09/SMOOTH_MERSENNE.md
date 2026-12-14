# A09: smooth Mersenne moduli without assuming Mersenne primes

The construction uses composite exponents, not Mersenne primes. It gives genuinely pointwise short-interval primes at polynomially large Mersenne moduli. It does not give sublogarithmic binary weight for all targets.

## 1. Smooth moduli with small pairwise intersections (PROVED)

Fix $0<\beta<1$ and a large parameter $X$. Write $L=\log X$, $z=\tfrac14\log\log L$, and $s=\prod_{p\le z}p$. Then $s\to\infty$ and $s=(\log L)^{1/4+o(1)}=o(\log L)$ by the prime number theorem (a Chebyshev upper bound also suffices). Set $G=2^s-1=(\log X)^{o(1)}$. Take distinct primes $\ell$ in

$$[Y,Y+Y^{3/4}],\qquad Y=\beta\log_2 X/s.$$

There are $\gg Y^{3/4}/\log Y=(\log X)^{3/4-o(1)}$ such primes by the ordinary short-interval prime number theorem at exponent $3/4$. Each exceeds $s$ eventually. Set $m=s\ell$, $Q_m=2^m-1$. Uniformly on the family, $m=\beta\log_2 X+o(\log X)$ and $Q_m=X^{\beta+o(1)}$. The identities

$$2^m-1=\prod_{d\mid m}\Phi_d(2),\qquad \gcd(Q_{m_1},Q_{m_2})=2^{\gcd(m_1,m_2)}-1=G\quad(m_1\ne m_2)$$

show both smoothness and restricted intersections. Namely, $|\Phi_d(2)|\le3^{\varphi(d)}\le 3^{\varphi(m)}$ for $d\mid m$ (use its roots of unity and monotonicity of $\varphi$ under divisibility). Thus $\log P^+(Q_m)\le (\log3)\varphi(m)\ll m/\log z$ by Mertens applied to the primes of $s$. In particular $2Q_m$ is $X^{o(1)}$-smooth. Their common pairwise intersection is $\gcd(2Q_{m_1},2Q_{m_2})=2G$.

## 2. Discard the moduli divisible by a near-one conductor (PROVED)

For any fixed $C>0$, there is a sufficiently small fixed $b>0$ such that all but $O((\log X)^{1/4})$ of the preceding moduli have no Dirichlet character zero in $\Re u>1-b\log\log X/\log X$, $|\Im u|\le X^C$.

The classical log-free zero-density estimate (e.g. [Tao, *254A Notes 7*, Theorem 7](https://terrytao.wordpress.com/2015/02/22/254a-notes-7-linniks-theorem-on-primes-in-arithmetic-progressions/), or Iwaniec–Kowalski, *Analytic Number Theory*, Ch. 18, over primitive conductors $r\le R$ and heights $T$) is $N(\sigma,R,T)\ll (R^2T)^{A_0(1-\sigma)}$ for an absolute $A_0$. With $R=\max_m(2Q_m)\le X^2$ and $T=X^C$, there are $O((\log X)^{1/4})$ primitive characters with a zero in the displayed box if $b<1/(4A_0(4+C))$. Any such conductor dividing two candidate moduli would divide $2G=(\log X)^{o(1)}$. For these common conductors the usual hybrid Vinogradov–Korobov region (as quoted before [Chen–Gupta–Li, Corollary 1.4](https://arxiv.org/pdf/2507.08296)) is wider, apart from possible real zeros. Siegel's bound $1-\beta_\chi\gg r^{-1}$ puts those real zeros too far from one as well. Imprimitive Euler-factor zeros have real part zero. Thus each offending primitive character excludes at most one candidate modulus, while §1 supplies more than $(\log X)^{1/2}$ candidates. Use of Siegel for the common conductors makes the large-$X$ threshold ineffective. This argument removes *all* zeros in a box of width growing relative to $1/\log X$; a plain Landau–Page one-exception theorem at a fixed multiple of $1/\log X$ would not suffice. It also avoids requiring a powerful-modulus zero-free theorem for the Mersenne factors.

**Prime-exponent alternative.** Take $s=1$, using prime $m$ in the same increment range. The family is now pairwise coprime before multiplying by 2, since $G=1$. The same count supplies the same widened zero-free box, now without invoking Siegel for common conductors (the only primitive conductor dividing 2 is 1). Smoothness is not asserted in this alternative. Use the general clause of Chen–Gupta–Li Corollary 1.4 when $0<\beta<3/7$ and $\theta>\beta+\max(17/30,1/2+\beta/6)$ (with $\theta<1$). For $\beta\le2/5$ this matches the exponent pair below; the advantage is that the prime-exponent sparse lifting from `REPORT.md` has only one extra unit of binary budget, not the $s+1$ overhead of §4.

## 3. Actual joint interval/modulus range (PROVED using cited prime theorem)

For every fixed $0<\beta<13/30$ and $17/30+\beta<\theta<1$, for every sufficiently large $n$ there is an $m\sim\beta\log_2 n$ from §1 such that **every** reduced class modulo $2Q_m$ has

$$\pi(n;2Q_m,a)-\pi(n-n^\theta;2Q_m,a)\sim \frac{n^\theta}{\varphi(2Q_m)\log n},\qquad Q_m=2^m-1,$$

uniformly in the reduced class. Apply [Chen–Gupta–Li v2, Corollary 1.4](https://arxiv.org/pdf/2507.08296) at $x=n-n^\theta$, $h=n^\theta$, and a retained modulus from §§1–2 with $X=n$. The needed zero-free height $x^{\varepsilon/3}(x/h)^{1+o(1)}$ is polynomial, and $\eta\log x\gg B(n)\to\infty$. For sufficiently small fixed $\varepsilon>0$, the modulus is $x^{13/30-\varepsilon/2}/(2Q_m)$-smooth by §1; $(2Q_m)<h/x^{17/30-\varepsilon}$ and $h/\varphi(2Q_m)\ge x^{17/30+\varepsilon}$ by the margins. Their weighted main term dominates the total $O(\sqrt n\log^2 n)$ contribution from higher prime powers. Also $\log p\sim\log n$ throughout the window. This uses the general smooth-modulus corollary, not its prime-power specialization, and needs neither squarefreeness nor primality of $Q_m$.

**Budget.** This proof alone gives $F(n)\le(\theta/2)\log_2 n+O_{\beta,\theta}(\sqrt{\log n\log\log n})$, worse than the benchmark. For any reduced class modulo $2Q_m$, the candidate differences $d=n-p$ form an arithmetic progression of step $2Q_m$. Put $k_0=\lceil\log_2(n^\theta)\rceil$. A fixed high word $\lfloor d/2^m\rfloor$ can occur at most two times, so the binomial tail for the high $k_0-m$ bits excludes $O(n^\theta/(Q_m\log^2 n))$ candidates. The low word $d\bmod 2^m$ moves by $-2$ each step; every low word can occur at most $1+O(n^\theta/Q_m^2)$ times. Since $\theta>2\beta$ in this range, the binomial tail for the low $m$ bits excludes at most the same order. The prime lower bound is $\gg n^\theta/(Q_m\log n)$, so some prime avoids both tails. This is a bound on actual primes, not just a modular lifting statement. Chang's Corollary 11 also separately gives a cumulative least-prime bound $P< Q_m^{12/5+o(1)}$ in every reduced class before any exceptional-conductor discarding; that is not a translated short-interval bound.

## 4. Coprime sparse padding for these composite exponents (PROVED)

Use the same $m=s\ell$, and fix a positive constant $\tau$. Let $j$ be any integer with $0\le j\le (1-\tau)m$. For every integer $n$ there is a reduced residue class modulo $2Q_m$ such that any prime in that class in $(n-H,n]$, $H\le Q_m 2^j$, gives budget at most $j+s+1$. Here the $s$ overhead is $o(\log\log n)$ when $X=n$.

Choose $0\le b<G$ solving

$$n-(2^j-1)-2^j(b+1)\equiv1\pmod G,$$

and let $t=(2^j-1)+2^j(b+2^{as})$ vary over $1\le a\le\lfloor(m-j-2)/s\rfloor$. All $t<Q_m$ and $n-t$ is coprime to $G$. For a prime $p\mid Q_m$ not dividing $G$, the order of $2^s$ modulo $p$ is exactly $\ell$, so at most one admissible $a$ makes $p\mid n-t$. There are at most $m\log 2/\log(2\ell+1)$ such primes, since $p\equiv1\pmod{2\ell}$. As $s=o(\log\ell)$, there are more choices than excluded exponents uniformly for $j\le(1-\tau)m$. This furnishes $\gcd(n-t,Q_m)=1$. Select $e\in\{0,1\}$ so that $n-t-eQ_m$ is odd, and use that reduced class modulo $2Q_m$. For a prime there, $d=n-p=Q_m u+t$ with $0\le u<2^j$. The padded identity in `REPORT.md` gives $s_2(d)=j+s_2(b+2^{as})\le j+s+1$. This uses no external avoidance theorem. Taking $j=0$ also furnishes a reduced class with a low-weight canonical residue for the arithmetic progression in §3, but does *not* bound the (larger) lifts in that proposition. The padded-window requirement $j<m$ and the analytic range in §3 cannot both be met at polynomial sizes because $\theta-\beta>17/30>\beta$. This is the parameter gap that remains.

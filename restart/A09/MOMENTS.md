# A translated one-bit set with uniform multiplicative moment bounds

This result chooses a subset of the admissible low-weight classes. It gives an exact Fourier moment, uniformly for the translated target. It does not claim cancellation against the prime twists.

## Uniform multiplicative Sidon bound for all one-bit shifts (PROVED)

Let $q=2^m$, $m\ge3$, and let $N$ be any odd integer. Put

$$C=\{N\}\cup\{N-2^i:1\le i<m\}\pmod q.$$

Every odd class has at most six ordered representations as a product of two members of $C$. Indeed, for $i<j$ the product $(N-2^i)(N-2^j)$ differs from $N^2$ by a number of valuation exactly $i$ (this includes $j=\infty$ for the member $N$). Thus the product determines the smaller exponent, and after this is determined the larger factor is unique by invertibility. This contributes at most two ordered representations. A unit has at most four square roots modulo $2^m$: if $x^2=y^2$ then for odd $z=x/y$, $2^m\mid(z-1)(z+1)$, so $z\equiv\pm1\pmod{2^{m-1}}$ because one of the two factors has valuation exactly 1. This contributes at most four more. Therefore $E_\times(C)\le6|C|^2$ and $\sum_\chi|\widehat{1_C}(\chi)|\asymp \varphi(q)\sqrt{|C|}$ uniformly in $N$, improving the typical-target conclusion for this special case. For even targets set $N=n-1$ and allow the extra unit bit.

## Uniform high moments for a spaced subset (PROVED)

Fix an integer $r\ge1$ and put $d=1+\lfloor\log_2 r\rfloor$. For any odd $N$, let $J\subseteq[2,m-d]\cap\mathbb Z$ be a set of exponents with successive differences at least $d$, and define

$$C_J=\{N\}\cup\{N-2^i:i\in J\}\pmod{2^m}.$$

If two products of $r$ members of $C_J$ are congruent, their multisets of factors coincide. Thus if $s=|C_J|$, then

$$\frac1{\varphi(q)}\sum_{\chi\bmod q}|\widehat{1_{C_J}}(\chi)|^{2r} =\sum_{a_1+\cdots+a_s=r}\left(\frac{r!}{a_1!\cdots a_s!}\right)^2\le r!\,s^r. \tag{1}$$

**Proof.** Divide out the common factor $N^r$. If the two factor multisets differ, write the quotient as $\prod_{i\in J}(1-2^i/N)^{e_i}$ with signed multiplicity differences $|e_i|\le r$. Some $e_i\ne0$ (if all are zero, the equal lengths force equal counts of $N$ too). For any $i\ge2$ and nonzero integer $e$ the valuation of $(1-2^i/N)^e-1$ is exactly $i+v_2(e)$: odd powers preserve valuation, each doubling adds one since the base and its powers are 1 modulo 4, and inversion preserves it for negative powers. This works for rational numbers with odd denominator. Let $i$ be the least exponent with $e_i\ne0$. The first nontrivial factor minus 1 has valuation $i+v_2(e_i)\le i+d-1<m$; every other nontrivial factor is 1 modulo $2^{i+d}$. The quotient therefore cannot be 1 modulo $2^m$. Identity (1) follows by character orthogonality and sorting the matching factor multisets; each ordered tuple has at most $r!$ matches.

**Consequence for large Fourier coefficients at every target.** For $0<\lambda\le1$ fixed and $m$ large, there is a subset of $\asymp m/\log m$ admissible one-bit classes for which

$$\#\{\chi\bmod q:|\widehat{1_{C_J}}(\chi)|\ge\lambda|C_J|\}\ll \varphi(q)\exp(-c\lambda^2 m/\log m).$$

Take $r=\lfloor c_0\lambda^2 m/\log m\rfloor$ with $c_0>0$ sufficiently small and choose the full lattice of exponent spacing $d$ in the permissible range. Then $r\le\lambda^2s/2$, and (1) plus $r!\le r^r$ yields a fraction at most $2^{-r}$. This bound includes the principal character, is uniform in the target, and does not imply that the remaining characters have any helpful phases. In particular it does not beat the termwise explicit-formula obstruction from `SIGNED.md`.

## Uniform high moments at higher low-weight budget (PROVED)

For $b=\lceil m/2\rceil$, restrict the allowed even shifts to $t=2^b u$ with $u$ having binary weight at most $k$. The multiplicative energy of order $2r$ for $N-t$ agrees **exactly** with the additive energy of order $2r$ for the $(m-b)$-bit Hamming ball at budget $k$. Indeed all products of two shifted terms $2^b u$ vanish modulo $2^m$, so

$$\prod_{i=1}^r(N-2^b u_i)\equiv N^r-N^{r-1}2^b\sum_i u_i\pmod{2^m}.$$

The product congruence is equivalent to equality of sums modulo $2^{m-b}$, since $N$ is odd. Let $s$ be the cardinality of this ball. If $R=rk\ge1$, each possible sum residue has at most $r(4r)^{R}$ ordered representations as a sum of $r$ ball elements. There are at most $r$ ordinary integer lifts of the sum. Fix a lift, and reverse binary carrying from its bits. Each preimage corresponds to a forest of binary splits (full ordered binary trees rooted at its canonical set bits), whose total leaf count is at most $R$. The preorder list of all internal/leaf labels, with fixed root ordering, has length at most $2R-1$; all such lists have cardinality less than $2^{2R}$. Assigning each leaf to one of the $r$ summands then gives at most $r^R$ choices, allowing overcounting. A zero sum with no roots contributes only the tuple of zeros at that lift. This proves the quantity bound, and gives $\sum_\chi |\widehat{1_C}(\chi)|^{2r}\le g r(4r)^{rk}s^r$ uniformly in $N$. In particular the factor beyond the diagonal scale is $q^{o(1)}$ for every fixed $r$ and $k=o(m)$. The restriction still keeps $\asymp_k m^k$ available classes at each fixed $k$. The conductor cost is that many low-conductor characters are constant on the whole set; these formulas do not suppress them.

## Scope

Exact moments identify how rare large coefficients are for a concrete admissible set, but not whether those characters coincide with those whose $L$-functions are problematic or whether the smaller coefficients correlate with the prime twists. A weighted zero-density statement in this direction would be a genuinely additional analytic input, rather than ordinary equidistribution or a modulus average.

# A finite-memory carry construction below 0.23460702

**Theorem.** Suppose the following uniform dyadic character estimate holds: for some constant \(C\), every \(q=2^K\) with \(K\ge1\), every Dirichlet character \(\chi\bmod q\), and every integer \(x\ge q\),
\[
\left|\sum_{m\le x}\Lambda(m)\chi(m)-1_{\chi=1}x\right|\le C\sqrt{x}(\log x)^2.
\tag{A}
\]
Then for every sufficiently large integer \(n\) there is a prime \(p>7n/8\), \(p\le n\), for which \(n-p\) is a sum of at most \(0.23460702\log_2 n\) powers of two. This is the same input as `E5.Cyl.GRHchar2`; its bridge from the pinned Lean Dirichlet GRH theorem is already checked. The new finite-memory proof below is mathematical, not yet formalized in Lean.

**Status.** Refereed by two independent referees (both SOUND; every certificate number reproduced with independent exact-rational code); Lean formalization in progress. This is Corollary 6.15 of the paper (v81). It is a growing-budget result, not an assertion for a fixed number of powers.

## 1. A finite-memory optimization problem

Fix a positive integer \(d\), \(m=2^d\), and probabilities \(\alpha_s\in(0,1)\) for \(0\le s<m\). In state \(s\), output bit \(b=1\) with probability \(\alpha_s\), otherwise \(b=0\), and take the next state to be \(s'=(2s+b)\bmod m\). This convention reads bits from the least significant toward the most significant one and stores the newest bit as the low bit of the state. Write \(P\) for its stochastic matrix and \(\pi\) for its stationary law. Let
\[
u=\sum_{s\text{ odd}}\pi_s,\qquad h=\sum_s\pi_s H_2(\alpha_s).
\]
Here \(H_2(z)=-z\log_2 z-(1-z)\log_2(1-z)\). For two independent copies of the bit source, append the carry state \(c\in\{0,1\}\); if the two emitted bits are \(b,b'\), update \(c'=\lfloor(b+b'+c)/2\rfloor\) and write \(w=b+b'+c-2c'\). The extended chain has a unique stationary law, and its pair-of-source-states marginal is \(\pi\otimes\pi\). If \(\kappa\) is the stationary probability of carry 1, the stationary sum-bit density is exactly
\[
v=2u-\kappa.
\]
The limiting coefficient for this chosen source in the construction is
\[
 c(h,v)=\frac12-\frac{1-v}{2(2-h)}.\tag{1}
\]
This is a pointwise parametric formula, not a claim that a numerical search attains a global optimum among sources.

### The order-one check

If \(b=P(1\mid1)\), \(a=P(1\mid0)\), and \(u=a/(1-b+a)\), the joint mass \(k\) of an outgoing carry and a mixed bit pair (01 or 10) satisfies
\[
k=2b(1-b)u^2+(a+b-2ab)k.
\]
The equal pairs force their own carry, so \(\kappa=u^2+k\). In particular \(a=b=u\) recovers the independent-bit sphere formula \(v=2u-u^2/((1-u)^2+u^2)\). The order-one improvement uses positive adjacent correlation, not a different analytic input.

## 2. Exponent proof

**Finite-state concentration.** Suppose a finite Markov chain \(Z\) has \(P^m(z,\cdot)\ge\varepsilon\nu(\cdot)\) for every state \(z\), where \(m\ge1\), \(0<\varepsilon\le1\), and \(\nu\) is a probability distribution. Then distances in total variation contract by at least the factor \((1-\varepsilon)^{\lfloor j/m\rfloor}\) after \(j\) steps. This follows by taking the common \(\varepsilon\nu\) part at each \(m\)-step block, or by subtracting it from the two transition rows. It gives a unique invariant distribution (existence on a finite state space by averaging iterates). For any transition reward \(g(z,z')\in[0,B]\), the expectation of \(S_r=\sum_{i=1}^r g(Z_{i-1},Z_i)\) differs from \(r\) times the stationary expectation by at most \(B m/\varepsilon\), uniformly in the initial law. Indeed the one-step expected reward at state \(z\) lies in \([0,B]\), so summing the total variation bounds gives this estimate.

For completeness, exponential concentration about the mean follows without a stationary initial state. Define \(F_\ell(z)=\mathbb E_z\sum_{i=1}^\ell g(Z_{i-1},Z_i)\). Its oscillation is at most \(Bm/\varepsilon\), by the same argument applied to two starting states. Reveal \(Z_0,Z_1,\ldots,Z_r\). The Doob martingale then has value \(\sum_{j\le i}g(Z_{j-1},Z_j)+F_{r-i}(Z_i)\) after state \(Z_i\) is revealed. The first increment has absolute value at most \(Bm/\varepsilon\), and every later increment at most \(B(1+m/\varepsilon)\), since this bounds the conditional oscillation of the new reward plus the future reward. Azuma–Hoeffding gives \(\Pr(|S_r-\mathbb ES_r|>\eta r)\le 2e^{-c_\eta r}\) for fixed \(\eta>0\) and some \(c_\eta>0\). For the source chain a positive minorization follows from emitting any designated \(d\)-bit suffix. For the pair-plus-carry chain, emitting 00 at each of \(d\) consecutive steps puts both sources at 0 and kills a carry, with probability at least \((\min_s(1-\alpha_s))^{2d}>0\) from every state. Both assertions therefore apply.

**High-surprisal input measure.** For \(D=2^r\), let \(\lambda_r\) be the law on \(\mathbb Z/D\mathbb Z\) of the first \(r\) bits of the stationary source. The first \(d\)-bit word has law \(\pi\). The negative logarithm in base 2 of a word probability is its nonnegative initial surprisal plus the sum of \(r-d\) transition rewards \(-\log_2\Pr(b\mid s)\). The rewards are bounded and have stationary mean \(h\). For any \(\delta>0\), the set
\[
 G_r=\{s:\lambda_r(s)\le2^{-r(h-\delta)}\}
\]
has \(\lambda_r(G_r)=1-O(e^{-c r})\). To see this, on the complement the transition reward sum is less than \(r(h-\delta)\), which is below its expectation \((r-d)h\) by at least \(\delta r/2\) for all large \(r\). Set \(\mu_r=\lambda_r(\cdot\mid G_r)\). Then, for all sufficiently large \(r\),
\[
 \|\mu_r\|_2^2\le\|\mu_r\|_\infty\le2\cdot 2^{-r(h-\delta)}.\tag{2}
\]
If \(s,t\) are sampled independently from \(\mu_r\), the sum modulo \(D\) is precisely the \(r\) low output bits of the pair chain started with carry zero. Before conditioning, the expected number of ones is \(rv+O(1)\), and by the concentration argument its upper tail above \((v+\eta)r\) is exponentially small. Conditioning both input words on \(G_r\) multiplies this upper bound by at most \(\lambda_r(G_r)^{-2}\le4\). Thus, for each fixed \(\eta>0\),
\[
  (\mu_r*\mu_r)\{t:\operatorname{wt}(t)>(v+\eta)r\}=O(e^{-c' r}).\tag{3}
\]
No distributional independence of the digits under the conditioned law is assumed.

**Uniform character bound.** Take odd \(n\), \(L=\lfloor\log_2 n\rfloor\), \(r=\lfloor\rho L\rfloor\), \(D=2^r\), \(q=D^2\), with \(0<\rho<1/2\). In \(\mathbb Z/q\mathbb Z\) put \(A(t)=n-Dt\) for \(t\bmod D\). This is injective on \(\mathbb Z/D\mathbb Z\), all values are units, and \(A(s)A(t)=n A(s+t)\). Put mass \(W(A(t))=(\mu_r*\mu_r)(t)\), zero on the other units. Its total mass is one. With either conjugate convention for character transforms, \(|\widehat W(\chi)|=|\sum_t\mu_r(t)\chi(A(t))|^2\), giving the **exact** identity
\[
 \sum_{\chi\bmod q}|\widehat W(\chi)|=\varphi(q)\|\mu_r\|_2^2\tag{4}
\]
by finite Parseval. On \(I=(\lfloor15n/16\rfloor,n]\), (A) gives a uniform prime-only estimate at each character: removing nonprime prime powers loses at most \(O(\sqrt n\log^2 n)\), since there are \(O(\sqrt n\log n)\) such powers and \(|\chi|\le1\). The endpoints are \(\ge q\) eventually. Fourier inversion and (4) give
\[
 \sum_{p\in I}\log p\,W(p)=\frac{|I|}{\varphi(q)}+O(\sqrt n\log^2 n\,\|\mu_r\|_2^2).
\]
By (2) the ratio of error to main is \(O(n^{-1/2}\log^2 n\,2^{r(2-h+\delta)})\), tending to zero when \(\rho(2-h+\delta)<1/2\).

**Trim without an equidistribution assumption.** The residue \(p\equiv A(t)\) implies \(n-p=D t+qj\), \(t\in[0,D)\). This makes the low \(r\) bits zero, the next \(r\) bits equal to \(t\), and the remaining bits equal to those of \(j\). For \(p\in I\), \(0\le n-p<n/16<2^L\), so \(0\le j<2^{L-2r}\). For any \(t\), there are at most \(2^{L-2r}\) possible \(p\) (including composites); (3) implies the weighted prime mass on middle-heavy residues is at most \(2^{L-2r} \log n\,O(e^{-c' r})\). At each fixed residue, the number of \(j\) with weight above \((1/2+\eta)(L-2r)\) is at most \(2^{L-2r} e^{-2\eta^2(L-2r)}\) by the uniform binary Hoeffding count. Sum these counts against the probability weights, with \(\log p\le\log n\). Both trimmed masses are \(o(n/q)\). Some prime thus survives with
\[
 \operatorname{wt}(n-p)\le (v+\eta)r+(\tfrac12+\eta)(L-2r)
 \le\left[\frac12-\rho(1-v)+\eta(1-\rho)\right] L+O(1).\tag{5}
\]
For even \(n\), use the odd anchor \(n-1\). Its prime remains \(>7n/8\) eventually, and \(\operatorname{wt}(m+1)\le\operatorname{wt}(m)+1\). A strict slack in (5) absorbs both the floor and this extra unit. Sending \(\rho\uparrow1/[2(2-h)]\) and \(\delta,\eta\downarrow0\) yields (1).

## 3. Exact numerical witness

Use order four, with transition probabilities given by the following numerators over \(10^6\), in ascending state order:

```
90148 110968 92164 134919 90404 113411 93762 161459
90189 111313 92356 137859 90590 115498 95455 195904
```

Take \(\rho=8036835563/25000000000\), \(\delta=\eta=10^{-9}\). The standard-library Python checker (`certify.py`, reproduced in the appendix below) uses only rational arithmetic in its assertions. It solves \(\pi P=\pi\) and checks positivity/normalization; bounds each natural logarithm by the first 148 terms of \(2\operatorname{arctanh}((x-1)/(x+1))\) with absolute geometric remainder; and runs an integer carry-state dynamic program for 56 steps with stationary independent source states and carry zero. Monotone coupling to an initial stationary carry bounds its computed carry mass below the stationary value. The remaining gap is \(\le(7/16)^{56}\), since \(\alpha_s<1/4\) gives chance of a simultaneous zero at least \(9/16\) at every step, and that event makes the two carries agree thereafter.

The enclosures (outward-rounded) are
\[
 h\in[0.444661472391266,0.444661472391267],\quad
 v\in[0.174448124666620,0.174448124666621].
\]
The checker proves \(1/2-\rho(2-h+\delta)>0.000000000030929\) and brackets (5)'s coefficient above by \(0.234607013847301<0.23460702\). The very small fixed slack yields an asymptotic statement, not a practical threshold. Order-one, order-two and order-three witnesses are certified by the same checker; their proven round-up bounds are 0.234616227, 0.234608400 and 0.234607220. The order-four candidate's limiting value at the displayed point is in [0.234607012981723, 0.234607012981724]; no global optimum is asserted.

## 4. Relation to the previous bounds and barrier

The Fourier mechanism is still the exact two-fold Parseval identity. The improvement changes the underlying digit-source entropy versus mean carry trade-off, not the analytic error input. It uses growing-modulus dyadic character information excluded from the untwisted Selberg-moment countermodel. It is not an improved Fourier estimate for the ordinary hard Hamming ball. The stationary order-one subfamily contains the independent digit choice, and its improvement already crosses 0.234674; greater memory modestly improves the certified witness further.

## Appendix A: `certify.py`

```python
#!/usr/bin/env python3
"""Exact certificate for binary Markov sources in the dyadic carry construction.

No floating-point operation enters an assertion. Decimal strings in the output
are rounded outwards from rational interval endpoints. Uses Python stdlib only.
"""
from fractions import Fraction as F
from math import lcm


def solve(A, b):
    n = len(b)
    a = [list(map(F, row)) + [F(y)] for row, y in zip(A, b)]
    for i in range(n):
        k = next(k for k in range(i, n) if a[k][i])
        a[i], a[k] = a[k], a[i]
        diag = a[i][i]
        a[i] = [x / diag for x in a[i]]
        for j in range(n):
            if j != i and a[j][i]:
                fac = a[j][i]
                a[j] = [x - fac * y for x, y in zip(a[j], a[i])]
    return [row[-1] for row in a]


def log_bounds(x, terms=148):
    """Absolute geometric remainder for 2 arctanh((x-1)/(x+1))."""
    assert x > 0
    z = (x - 1) / (x + 1)
    z2 = z * z
    power = z
    total = F(0)
    for n in range(terms):
        total += power / (2*n + 1)
        power *= z2
    radius = 2*abs(power) / ((2*terms + 1)*(1-z2))
    return 2*total-radius, 2*total+radius


def entropy_bounds(p):
    a, b = log_bounds(p)
    c, d = log_bounds(1-p)
    lo, hi = log_bounds(F(2))
    return (-p*b-(1-p)*d)/hi, (-p*a-(1-p)*c)/lo


def bounds(nums, denom, steps=56):
    m = len(nums)
    assert m >= 2 and m & (m-1) == 0 and 0 < min(nums) <= max(nums) < denom
    assert max(nums) * 4 < denom
    edges = [((2*s % m, denom-nums[s]), ((2*s+1) % m, nums[s])) for s in range(m)]
    P = [[F(0) for _ in range(m)] for _ in range(m)]
    for s, ee in enumerate(edges):
        for t, w in ee:
            P[s][t] += F(w, denom)
    pi = solve([[P[j][i]-int(i==j) for j in range(m)] for i in range(m-1)] + [[1]*m], [0]*(m-1)+[1])
    assert sum(pi) == 1 and min(pi) > 0
    assert all(sum(pi[s]*P[s][t] for s in range(m)) == pi[t] for t in range(m))
    pden = lcm(*(p.denominator for p in pi))
    pnum = [int(p*pden) for p in pi]
    # Two independent stationary input states and carry set to zero. After
    # `steps` transitions the exact mass of carry=1 is a stationary lower bound.
    cur = [[[pnum[s]*pnum[t], 0] for t in range(m)] for s in range(m)]
    common = pden*pden
    for _ in range(steps):
        nxt = [[[0,0] for _ in range(m)] for _ in range(m)]
        for s in range(m):
            for t in range(m):
                for i, x in edges[s]:
                    for j, y in edges[t]:
                        add = (i & 1) + (j & 1)
                        for k in (0, 1):
                            nxt[i][j][(add+k)//2] += cur[s][t][k]*x*y
        cur = nxt
        common *= denom**2
    assert sum(z for row in cur for pair in row for z in pair) == common
    carry_lo = F(sum(pair[1] for row in cur for pair in row), common)
    # The two runs agree once both emitted bits are zero on the same step.
    carry_hi = carry_lo + F(7,16)**steps
    u = sum(pi[1::2])
    ent = [entropy_bounds(F(j, denom)) for j in nums]
    hlo = sum(z*a for z,(a,b) in zip(pi,ent))
    hhi = sum(z*b for z,(a,b) in zip(pi,ent))
    return hlo, hhi, 2*u-carry_hi, 2*u-carry_lo


def dec(x, k=15, up=False):
    s = 10**k
    y = -((-x*s)//1) if up else (x*s)//1
    return f'{y//s}.{y%s:0{k}d}'


def check(nums, denom, rho, delta, eta, target):
    hlo, hhi, vlo, vhi = bounds(nums, denom)
    if rho is None:
        limit = F(1,2)/(2-hlo+delta)
        rho = F((limit*10**11)//1 - 1, 10**11)
    slack = F(1,2)-rho*(2-hlo+delta)
    cost = F(1,2)-rho*(1-vhi)+eta*(1-rho)
    limit_lo = F(1,2)-(1-vlo)/(2*(2-hhi))
    limit_hi = F(1,2)-(1-vhi)/(2*(2-hlo))
    assert 0 < delta < hlo < hhi < 1 and 0 < vlo < vhi < F(1,2)
    assert 0 < rho < F(1,2) and slack > 0 and cost < target
    print(f'order {len(nums).bit_length()-1}, transitions {[str(F(k,denom)) for k in nums]}')
    for name,l,h in [('h',hlo,hhi),('v',vlo,vhi),('asymptotic family value at this point',limit_lo,limit_hi)]:
        print(f'  {name} in [{dec(l)}, {dec(h,up=True)}]')
    print(f'  rho={rho}, delta={delta}, eta={eta}')
    print(f'  analytic exponent slack > {dec(slack)}; budget coefficient < {dec(cost,up=True)}; target={dec(target)}')


def main():
    check([4_091_659, 5_146_659],45_385_000,F(3212815053,10**10),F(1,10**11),F(1,10**11),F(234616227,10**9))
    check([90137,111151,92347,138432],10**6,None,F(1,10**9),F(1,10**9),F(23460840,10**8))
    check([90145,110986,92176,135112,90420,113627,93982,166002],10**6,
          None,F(1,10**9),F(1,10**9),F(23460722,10**8))
    check([90148,110968,92164,134919,90404,113411,93762,161459,
           90189,111313,92356,137859,90590,115498,95455,195904],10**6,
          None,F(1,10**9),F(1,10**9),F(23460702,10**8))

if __name__ == '__main__':
    main()
```

## Appendix B: output of `python3 certify.py`

```text
order 1, transitions ['4091659/45385000', '567/5000']
  h in [0.443732391816981, 0.443732391816982]
  v in [0.173983657892799, 0.173983657892800]
  asymptotic family value at this point in [0.234616226102786, 0.234616226102787]
  rho=3212815053/10000000000, delta=1/100000000000, eta=1/100000000000
  analytic exponent slack > 0.000000000190116; budget coefficient < 0.234616226212187; target=0.234616227000000
order 2, transitions ['90137/1000000', '111151/1000000', '92347/1000000', '2163/15625']
  h in [0.444489442131754, 0.444489442131755]
  v in [0.174361121216761, 0.174361121216762]
  asymptotic family value at this point in [0.234608397671457, 0.234608397671458]
  rho=32143786947/100000000000, delta=1/1000000000, eta=1/1000000000
  analytic exponent slack > 0.000000000019302; budget coefficient < 0.234608398530879; target=0.234608400000000
order 3, transitions ['18029/200000', '55493/500000', '5761/62500', '16889/125000', '4521/50000', '113627/1000000', '46991/500000', '83001/500000']
  h in [0.444632268029264, 0.444632268029265]
  v in [0.174433261454468, 0.174433261454469]
  asymptotic family value at this point in [0.234607218095140, 0.234607218095141]
  rho=16073369319/50000000000, delta=1/1000000000, eta=1/1000000000
  analytic exponent slack > 0.000000000022111; budget coefficient < 0.234607218956040; target=0.234607220000000
order 4, transitions ['22537/250000', '13871/125000', '23041/250000', '134919/1000000', '22601/250000', '113411/1000000', '46881/500000', '161459/1000000', '90189/1000000', '111313/1000000', '23089/250000', '137859/1000000', '9059/100000', '57749/500000', '19091/200000', '3061/15625']
  h in [0.444661472391266, 0.444661472391267]
  v in [0.174448124666620, 0.174448124666621]
  asymptotic family value at this point in [0.234607012981723, 0.234607012981724]
  rho=8036835563/25000000000, delta=1/1000000000, eta=1/1000000000
  analytic exponent slack > 0.000000000030929; budget coefficient < 0.234607013847301; target=0.234607020000000
```

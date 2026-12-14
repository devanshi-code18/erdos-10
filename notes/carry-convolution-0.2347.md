# A 0.2347 binary budget from dyadic carry convolution

**Status:** refereed by two independent referees (both SOUND, no gap); Lean formalization in progress. This is Theorem 6.14 of the paper (v76). The dyadic coset self-convolution was found in the independent spectral shard. The proof below uses only the separate-character prime estimate implied by GRH, and no conjecture about cross-character cancellation.

## Theorem and exact analytic input

Assume the following dyadic character prime number estimate. There are absolute constants \(C,A>0\) such that for every real \(x\ge2\), every \(Q=2^j\le x\), and every Dirichlet character \(\chi\bmod Q\),
\[
 \left|\sum_{p\le x}\chi(p)\log p-\mathbf 1_{\chi=\chi_0}x\right|
 \le C\sqrt x\,\bigl(\log(2x)\bigr)^A .\tag{DCPNT}
\]
GRH for the primitive Dirichlet \(L\)-functions of conductor a power of two (including \(\zeta\)) gives this through the uniform explicit formula for \(\sum_{m\le x}\Lambda(m)\chi(m)\). Inducing a character to modulus \(Q\) introduces only prime factors of \(Q\), and deleting prime powers costs \(O(\sqrt{x}\log^2(2x))\), even without cancellation. In particular it is the *separate character* estimate, not a uniform progression bound summed over all residues, that is used below. It also suffices to assume (DCPNT) at moduli that are squares of powers of two.

Then for every sufficiently large integer \(n\) there is a prime \(p\in(7n/8,n]\) with
\[
 \mathrm{wt}(n-p) \le 0.2347\log_2 n.
\]
More generally, for fixed \(u\in(0,1/2)\) define
\[
 H_2(u)=-u\log_2u-(1-u)\log_2(1-u),\qquad
 v(u)=2u-\frac{u^2}{(1-u)^2+u^2}.
\]
For any fixed \(0<\rho<\frac{1}{2(2-H_2(u))}\) and \(\eta>0\), the same construction gives the coefficient
\[
 c(u,\rho,\eta)=\rho\bigl(v(u)+\eta\bigr)+(1-2\rho)(1/2+\eta)
\]
up to \(O(1/\log n)\). The infimum of the resulting limiting coefficients is
\[
 c_{\rm carry}=\inf_{0<u<1/2}\left[\frac12-\frac{1-v(u)}{2(2-H_2(u))}\right]
 \in[0.2346743957157,\ 0.2346743962158].\tag{1}
\]
Thus for every \(\epsilon>0\) the same proof gives \((c_{\rm carry}+\epsilon)\log_2n\), and 0.234674397 is an upper bound on the limiting coefficient (not a rounded-down advertised bound).

## 1. Exact Fourier norm on a dyadic unit coset

Assume first that \(n\) is odd. Put \(L=\lfloor\log_2 n\rfloor\), \(r=\lfloor\rho L\rfloor\), \(D=2^r\), and \(Q=D^2\). Let \(\nu\) be the uniform probability measure on the exact sphere
\[
 S=\{t\in[0,D): \mathrm{wt}(t)=\lfloor ur\rfloor\},\qquad M=|S|=2^{rH_2(u)+O(\log r)}.
\]
Take \(T=t_1+t_2\pmod D\), with \(t_1,t_2\) independent samples of \(\nu\), and give an odd residue \(a\bmod Q\) a probability weight \(w(a)=\Pr(n-DT\equiv a\pmod Q)\).

Let \(G=(\mathbb Z/Q\mathbb Z)^\times\). The map
\[
 t\longmapsto 1-D n^{-1}t\pmod Q
\]
embeds the additive group \(\mathbb Z/D\mathbb Z\) as a subgroup of \(G\), since \(D^2=0\pmod Q\), and is injective because \(n\) is a unit. If \(\nu'\) is the image of \(\nu\), then \(w\) is the multiplicative translate by \(n\) of \(\nu'*\nu'\) on \(G\). For the unnormalized-by-group-size transform \(\widehat w(\chi)=\sum_{a\in G}w(a)\overline{\chi(a)}\), multiplication by a unit contributes only a phase, and convolution squares the transform. Consequently Parseval gives the exact identity
\[
 \sum_{\chi\bmod Q}|\widehat w(\chi)|
 =\sum_\chi |\widehat {\nu'}(\chi)|^2
 = |G|\sum_{a\in G}|\nu'(a)|^2
 =\frac{\varphi(Q)}{M}.\tag{2}
\]
No structural Fourier estimate or average cancellation over characters is assumed.

Take the interval \(I=(15n/16,n]\). By (DCPNT) at both endpoints and character orthogonality, (2) gives
\[
 \sum_{p\in I}w(p\bmod Q)\log p
 = \frac{|I|}{\varphi(Q)}+O\left(\frac{\sqrt n(\log n)^A}{M}\right)
 = (1+o(1))\frac{|I|}{\varphi(Q)}.\tag{3}
\]
The last step holds because \(\varphi(Q)/M=2^{(2-H_2(u))r+O(\log r)}\) and \((2-H_2(u))\rho<1/2\). The estimates are uniform in the odd residue of \(n\). If using the \(\Lambda\) version directly, the same prime-power bound follows from \(\max w\le1/M\), since the convolution of two uniform sphere laws has maximum probability at most \(1/M\).

## 2. Binary carries and an exact concentration proof

Start with independent Bernoulli-\(u\) digits in two \(r\)-bit words, and initially do not condition on their weights. The bit-sum before carry is 0, 1, 2 with probabilities \(a=(1-u)^2\), \(b=2u(1-u)\), and \(d=u^2\). With an incoming carry of 0 or 1, the matrix whose entries are transition probabilities multiplied by \(t^{\mathrm{output\ bit}}\), for \(t\ge1\), is
\[
 P(t)=\begin{pmatrix}a+bt&d\\ at&b+dt\end{pmatrix}.
\]
The final carry out is discarded (addition mod \(2^r\)). Define \(D_0=a+d\), \(\gamma=(D_0-b)/D_0\ge0\), and note that \(v=d+ab/D_0=b+d\gamma=2u-d/D_0\). For \(\delta=t-1\ge0\) take \(w_0=1\), \(w_1=1+\gamma\delta\). The two rows give the elementary inequality
\[
 P(t)\binom{w_0}{w_1}\ \le\ (1+v\delta)\binom{w_0}{w_1}.\tag{4}
\]
In row 0 there is equality because \(b+d\gamma=v\). In row 1 the linear coefficient agrees because \(a+d-a\gamma=v\); the quadratic term on the left is \(d\gamma\delta^2\le v\gamma\delta^2\). There is no asymptotic spectral claim in (4). Iterating (4), using \(P(t)\ge0\), \(w_i\ge1\), and the initial carry 0, proves
\[
 \mathbb E\,t^{\mathrm{wt}(T)}\le (1-v+vt)^r.
\]
The usual Bernoulli exponential-moment inequality gives \(\Pr(\mathrm{wt}(T)>(v+\eta)r)\le e^{-2\eta^2r}\): use \(t=e^{4\eta}\) and \(\log(1-v+ve^\lambda)\le v\lambda+\lambda^2/8\). Conditioning each input word to have exactly \(\lfloor ur\rfloor\) ones gives the independent uniform sphere laws from §1. The conditioning event has probability \(\gg_u r^{-1}\) by Stirling, so
\[
 \Pr_{\nu*\nu}(\mathrm{wt}(T)>(v+\eta)r)\ll_u r e^{-2\eta^2r}.\tag{5}
\]
This exponentially small bound is stronger than needed. The mean shift comes from carry: replacing \(v\) by the trivial \(2u\) produces exactly the old limiting coefficient after optimization.

## 3. Remove the two rare tails from actual prime mass

Every \(p\in I\) with \(w(p\bmod Q)>0\) has a unique decomposition \(n-p=Dt+Qh\) with \(0\le t<D\), \(0\le h<2^{L-2r}\). The low \(r\) bits are zero, the next \(r\) are \(t\), and the high \(L-2r\) positions are \(h\). The upper bound on \(h\) follows from \(n-p<n/16<2^L\). The weight of its residue is exactly the probability of \(T=t\).

For the bad middle event in (5), each residue class contributes at most \((n/Q+1)\log n\) before the probability weight. Thus the discarded weighted prime mass is \(o(n/Q)\). For the bad high event \(\mathrm{wt}(h)>(1/2+\eta)(L-2r)\), Hoeffding on the integer choices of \(h\) bounds their number for *each* fixed \(t\) by \(2^{L-2r}e^{-2\eta^2(L-2r)}\). Multiply by \(\log n\), then sum the \(t\)-probabilities (total 1), again giving \(o(n/Q)\). The positive main term in (3) is \(\asymp n/Q\). Therefore some actual prime survives both exclusions, with
\[
 \mathrm{wt}(n-p)\le(v+\eta)r+(1/2+\eta)(L-2r)
 =c(u,\rho,\eta)L+O(1).
\]
For even \(n\) apply the odd case to \(n-1\), and use \(\mathrm{wt}(s+1)\le\mathrm{wt}(s)+1\); the fixed slack in the advertised coefficient absorbs this, and \(15(n-1)/16>7n/8\) for large \(n\). This completes the deduction from (DCPNT).

## 4. Exact witness and optimization certificate

Use rational \(u=91/1000\), \(\rho=16023/50000\), and \(\eta=1/100000\). Then \(v=35902321/208640500\). The complete standard-library exact optimization code (`carry_certificate.py`, reproduced in the appendix below) checks the witness and bounds the infimum in (1). It uses `Fraction` throughout both inequality checks and branch decisions; decimal output is rounded outward. On \(x\in[1,2]\) it encloses \(\ln x\) by truncating \(2\sum_{i\ge0}z^{2i+1}/(2i+1)\), \(z=(x-1)/(x+1)\), with upper tail \(2z^{2m+1}/((2m+1)(1-z^2))\). Powers of two range-reduce other positive rational arguments. To enclose the global maximum of \(F(u)=(1-v(u))/(2-H_2(u))\), an interval \([a,b]\) uses upper bound \((1-v(a))/(2-H_{2,\rm upper}(b))\), since \(v,H_2\) increase. For faster pruning the sign of \((1-v)H'_2-v'(2-H_2)\) is certified on intervals using the endpoint extrema of each term; both derivatives decrease. Indeed with \(z=u(1-u)\), \(v'=2(1-z)(1-4z)/(1-2z)^2\ge0\), and \(v''=-2(1-2u)(1+2u-2u^2)/(1-2u+2u^2)^3\le0\). Intervals with unknown sign are bisected until the global gap is at most \(10^{-9}\) in \(F\); that gives half the gap in the limiting coefficient.

Output of `python3 carry_certificate.py`:

```text
PARAMETERS u= 91/1000 rho= 16023/50000 eta= 1/100000
CARRY RATE 35902321/208640500
H2(u) [0.4397989082715, 0.4397989082716]
GRH exponent slack [0.0000179581447, 0.0000179581448]
budget before slack [0.2346839331657, 0.2346839331658]
budget with both tails [0.2346907285657, 0.2346907285658]
equivalent spectral gain [0.0083457106087, 0.0083457106088]
SMALL EXACT CHECK: r=3, S= [1, 2, 4] sum-residue multiplicities= {0: 1, 2: 1, 3: 2, 4: 1, 5: 2, 6: 2} mean weight=14/9, unnormalized Fourier l1= 32/3
PARAMETER OF BEST CERTIFIED LOWER BOUND ON OBJECTIVE: 97615907/1073741824
OPTIMIZER RECTANGLES EXAMINED: 195
certified infimum of limiting coefficient [0.2346743957157, 0.2346743962158]
```

The small witness checks the group product identity for all nine ordered sphere pairs mod 64, and shows carry-reduced mean \(14/9\) instead of 2. It is a finite structural check, not a verification of asymptotic prime existence. At the rational witness the rigorous upper budget including both tails is below 0.2346907285658; using the advertised 0.2347 leaves room for floors and parity. In the signed-union comparison, typical low weight is \(v/2\) on \(2r\) bits, while our Fourier \(\ell^1\) exponent is \(1-H_2(u)/2\), rather than the comparison Cauchy exponent \(1-H_2(v/2)/2\). The difference is the certified effective spectral gain above. We have not proved a gain for the original *uniform* hard Hamming ball.

## 5. Why this escapes the barriers

The short-interval countermodel preserves untwisted pointwise estimates, ordinary Selberg moments, and global tilted counts. It does not preserve separate-character prime estimates at growing dyadic moduli. Equation (3) uses exactly those estimates at \(Q\asymp n^{0.64092}\), uniformly in the odd target. Proposition 6.12 treats unweighted pairs of windows and low residue classes with Cauchy–Schwarz. The present test is instead a nonproduct *probability law*: self-convolution makes the character \(\ell^1\) norm an exact Parseval quantity for the **input** sphere. Binary carries lower the typical output weight below twice its input cost without increasing that spectral norm. This is also why the Bernoulli-product triangle obstruction (coefficient at least 1/4) does not apply. No claim about a fixed budget or a solution of Erdős #10 follows.

## Appendix: `carry_certificate.py`

```python
#!/usr/bin/env python3
"""Exact arithmetic certificate for the two-fold dyadic carry construction."""
from collections import Counter
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as F
from functools import lru_cache
from heapq import heappush, heappop


def log_interval(x, terms=18):
    assert 1 <= x <= 2
    z=(x-1)/(x+1)
    s=2*sum((z**(2*i+1)/F(2*i+1) for i in range(terms)),F(0))
    return s,s+2*z**(2*terms+1)/((2*terms+1)*(1-z*z))


LN2=log_interval(F(2))
@lru_cache(maxsize=None)
def log2_interval(x):
    assert x>0
    a=0
    while x<1:x*=2;a-=1
    while x>2:x/=2;a+=1
    l,r=log_interval(x)
    return a+l/LN2[1],a+r/LN2[0]


@lru_cache(maxsize=None)
def entropy(u):
    if u in (0,1): return F(0),F(0)
    lo,hi=log2_interval(u);lo1,hi1=log2_interval(1-u)
    return -u*hi-(1-u)*hi1,-u*lo-(1-u)*lo1


def carry_rate(u):
    return 2*u-u*u/(u*u+(1-u)**2)


def carry_derivative(u):
    z=u*(1-u)
    return 2*(1-z)*(1-4*z)/(1-2*z)**2


def quant(x, digits, rounding):
    with localcontext() as ctx:
        ctx.prec = digits+30
        z=Decimal(x.numerator)/Decimal(x.denominator)
        return z.quantize(Decimal(1).scaleb(-digits),rounding=rounding)


def pr(label, lo, hi, digits=13):
    print(label, '['+str(quant(lo,digits,ROUND_FLOOR))+', '+str(quant(hi,digits,ROUND_CEILING))+']')


def witness():
    u=F(91,1000);rho=F(16023,50000);eta=F(1,100000)
    h_lo,h_hi=entropy(u)
    v=carry_rate(u)
    c0=F(1,2)-rho*(1-v)
    # Low r-bit sum concentration at v+eta, high (L-2r) digits at 1/2+eta.
    c=c0+(1-rho)*eta
    # Exact rational signs, with rigorous logarithm intervals.
    grh_slack_lo=F(1,2)-rho*(2-h_lo)
    grh_slack_hi=F(1,2)-rho*(2-h_hi)
    assert grh_slack_lo>F(17,10**6)
    assert c<F(2347,10000)
    h_eff_lo,h_eff_hi=entropy(v/2)
    print('PARAMETERS', 'u=',u,'rho=',rho,'eta=',eta)
    print('CARRY RATE',v)
    pr('H2(u)',h_lo,h_hi)
    pr('GRH exponent slack',grh_slack_lo,grh_slack_hi)
    pr('budget before slack',c0,c0)
    pr('budget with both tails',c,c)
    pr('equivalent spectral gain', (h_lo-h_eff_hi)/2,(h_hi-h_eff_lo)/2)
    S=[1,2,4];D=8;Q=D*D;N=63
    counts=Counter((s+t)%D for s in S for t in S)
    assert F(sum(t.bit_count()*cnt for t,cnt in counts.items()),len(S)**2)==F(14,9)
    assert all((N*(1-D*pow(N,-1,Q)*s)*(1-D*pow(N,-1,Q)*t))%Q==(N-D*(s+t))%Q for s in S for t in S)
    print('SMALL EXACT CHECK:', 'r=3, S=', S, 'sum-residue multiplicities=',dict(sorted(counts.items())), 'mean weight=14/9, unnormalized Fourier l1=',F(Q//2,len(S)))


def optimize(tol=F(1,10**9)):
    """Bound max of (1-v)/(2-H2) on [0,1/2], no float comparisons.

    v and H2 increase. v' and H2' decrease. These monotonicities prove
    the interval upper bounds and the derivative-sign exit.
    """
    best=F(1,2); where=F(0); high_seen=F(1,2)
    examined=0; serial=0; pq=[]
    def evaluate(u):
        nonlocal best,where,high_seen
        lo,hi=entropy(u); g=1-carry_rate(u)
        vlow,vhigh=g/(2-lo),g/(2-hi)
        if vlow>best:best=vlow;where=u
        high_seen=max(high_seen,vhigh)
    def push(a,b):
        nonlocal serial
        _,Hb=entropy(b)
        ub=(1-carry_rate(a))/(2-Hb)
        if ub>best+tol:
            serial+=1;heappush(pq,(-ub,serial,a,b))
    evaluate(F(91,1000));push(F(0),F(1,2))
    while pq:
        uneg,_,a,b=heappop(pq)
        if -uneg<=best+tol:break
        examined+=1
        if a>0:
            Ha,_=entropy(a); _,Hb=entropy(b)
            _,pa=log2_interval((1-a)/a);pb,_=log2_interval((1-b)/b)
            lower=(1-carry_rate(b))*pb-carry_derivative(a)*(2-Ha)
            upper=(1-carry_rate(a))*pa-carry_derivative(b)*(2-Hb)
            if lower>=0: evaluate(b);continue
            if upper<=0: evaluate(a);continue
        mid=(a+b)/2;evaluate(mid);push(a,mid);push(mid,b)
    final_hi=max(best+tol,high_seen)
    cil,cih=(1-final_hi)/2,(1-best)/2
    assert F(234674395,10**9) < cil <= cih < F(234674397,10**9)
    print('PARAMETER OF BEST CERTIFIED LOWER BOUND ON OBJECTIVE:',where)
    print('OPTIMIZER RECTANGLES EXAMINED:',examined)
    pr('certified infimum of limiting coefficient',cil,cih)


if __name__=='__main__':
    witness();optimize()
```

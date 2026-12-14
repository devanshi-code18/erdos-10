# Signed nine/ten-power counts: a 0.2800% fixed-budget target

**Proposed theorem for independent review.** Under Dirichlet GRH, at most **0.2800%** in the limsup of odd integers in \((X,2X]\) fail to be a prime plus at most ten powers of two. This uses the one-power prime-pair seed and local-variance caps already used in §8 (the sharper old bound is 0.99485%, not 1.1017%). The new ingredient is an application of [Li–Liu's complex large-deviation region](https://arxiv.org/html/2610.15784v1), Proposition 5.2, to a signed one-prime count. **Status:** refereed by two independent referees (both SOUND, both reran the certificate); not in Lean. This is Theorem 8.12 of the paper (v84). Nothing is claimed for even targets at the same percentage.

## Count and norm

Take \(L=\lfloor\log_2 X-\sqrt{\log_2 X}\rfloor\), \(I'=(X-10\cdot 2^L,2X]\), \(S(\alpha)=\sum_{p\in I'} (\log p)e(p\alpha)\), \(z=U/L=L^{-1}\sum_{a=1}^L e(2^a\alpha)\). Let \(R_j(n)\) be \(L^{-j}\) times the weighted ordered count of \(n=p+\sum_{i=1}^j2^{a_i}\) with \(p\in I'\), \(a_i\in[1,L]\). Repeated powers are allowed (budget at most ten). For \(a=0.595\) set
\[
 F(n)=\frac{R_{10}(n)-aR_9(n)}{1-a},\qquad P(z)=\frac{z^9(z-a)}{1-a}.
\]
Both counts vanish on failures; no false positives or positivity of \(F\) are needed. For each tuple the corresponding prime interval is \((X-s,2X-s]\subset I'\), with \(s=o(X)\) uniformly. The prime number theorem gives \(\sum_{X<n\le2X}F(n)=(1+o(1))X\). The support is odd, and Parseval gives \(\sum_n|F(n)|^2=\int |S|^2|P(z)|^2\). Thus if the latter is \(\le2X(1+D+o(1))\), Cauchy–Schwarz on represented targets gives odd failure proportion \(\le D/(1+D)+o(1)\).

## Major arcs, with the interval transfer explicit

Use \(P_0=X^{1/3}/\log^4X\), disjoint arcs \(|\alpha-b/q|\le P_0/(qX),q\le P_0,(b,q)=1\), and \(V(\beta)=\sum_{m\in I'\cap\mathbb Z}e(m\beta)\). On one arc the GRH major-arc bound used in §8 is
\[
 S(b/q+\beta)=\mu(q)V(\beta)/\varphi(q)+O(\sqrt{qX(1+X|\beta|)}\log^2X).
\]
For the two endpoints of \(I'\) this follows by subtraction, and removing prime powers fits the error. Call the main term \(W\). Squaring and integrating the error over all disjoint arcs gives \(O(P_0^3\log^4X)=o(X)\). For fixed bounded polynomial weights the error stays \(o(X)\) in squared norm; the cross term is \(o(X)\) when the main integral is \(O(X)\), as proved next.

**An exact way to extend the beta integral.** Let \(G\) be any fixed polynomial with \(G(0)=0\), so \(|G(z)|^2\le C_G |z|^2\) for \(|z|\le1\). For any real \(\beta\) and any \(q\), additive orthogonality gives
\[
 \sum_{b\bmod q} |z(b/q+\beta)|^2
 \le qL^{-2}\#\{i,j\le L:2^i\equiv2^j\pmod q\}.
\]
For odd \(q\) this is \(\ll q(1/\log(2q)+1/L)\). For squarefree even \(q\), the same follows by reducing the congruence to the odd part (with \(q=2\) harmless). Indeed the exponent congruence has period \(\mathrm{ord}_{q_{\rm odd}}(2)\ge\log_2(q_{\rm odd}+1)\) for odd part \(>1\). Using \(|V(\beta)|\ll\min(X,1/\|\beta\|)\), extending each main-term integral to a full period costs at most
\[
 O_G\left(\frac{X}{P_0}\sum_{q\le P_0}\mu(q)^2(q/\varphi(q))^2(1/\log(2q)+1/L)\right)=o(X).
\]
For the last estimate split at \(\sqrt{P_0}\) and use \(q/\varphi(q)\ll\log\log(3q)\). Unlike bounding \(|z|\le1\) on the discarded intervals, this proves the needed \(o(X)\) even for the one-power seed. The extended integrals form a positive measure on \((q,b,\beta)\).

**Diagonal monomials and mixed term.** For weight \(|z|^{2j}\), expand in shifts and integrate over the full period. Write \(r_{j,j}(h)\) for the ordered difference counts. The diagonal \(h=0\) contributes \(|I'|\,(r_{j,j}(0)/L^{2j})\sum_{q\le P_0}\mu(q)^2/\varphi(q)\). This is \((1/3+o(1))X\log2\) for \(j=1\) using \(r_{1,1}(0)=L\) and \(\sum\mu^2/\varphi=\log P_0+O(1)\); it is \(o(X)\) for \(j\ge2\), since holding all but two exponents on one side fixed leaves at most two ordered pairs. Off-diagonal terms are \((|I'|-|h|)_+\sum_{q\le P_0}\mu(q)^2c_q(h)/\varphi(q)^2\); here \(|h|=o(X)\), and the full singular series is approached uniformly for \(0<|h|\ll X\). Indeed \(|c_q(h)|\le(q,h)\), and using \(\varphi(q)^{-2}\ll_\epsilon q^{-2+\epsilon}\) and summing by divisors \(d\mid h\) bounds the absolute tail by \(O_\epsilon(P_0^{-1+\epsilon}\tau(|h|))=o(1)\). The normalized average over differences tends to \(A_j=2(1+\Delta_j)\) by the diagonal singular-series averages of §8 (ordered or distinct give the same nonzero main limit). Thus the monomial integrals divided by \(X\) tend to \(A_j\) for \(j=9,10\), and to \(A_1+\log2/3\) for \(j=1\). The cross term between \(S-W\) and \(W\) is now \(o(X)\) by Cauchy–Schwarz for each bounded weighted monomial or polynomial considered.

The mixed \(9,10\) major-arc limit does not require a new uniform prime-pair asymptotic. On every fixed \(q,b\), the beta integrals localize at \(|\beta|=O(1/X)\) and \(z(b/q+\beta)\to z_q(b)\), the finite-period doubling average; uniformity on \(|\beta|\le T/X\) follows from \(2^L/X=o(1)\), and the tail is \(O(X/T)\). Group the squarefree even \(q=2d\) and odd \(q=d\) terms, which have identical averages since shifts are even. The contribution for \(q=1,2\) is \(2X|P(1)|^2+o(X)=2X+o(X)\). For other fixed moduli the mixed variance is the same Gram form with \(P(z_q)\). The high-\(q\) remainder vanishes after dividing by \(X\) and sending the fixed cutoff to infinity: by the two diagonal limits just proved the nonnegative tails for \(|z|^{18}\) and \(|z|^{20}\) tend to their singular series tails, and \(|P(z)|^2\le C(|z|^{18}+|z|^{20})\). In particular
\[
 \int_{\rm major}|S|^2|P(z)|^2=2X(1+\Delta(P)+o(1)),\quad
 \sqrt{\Delta(P)}\le \frac{\sqrt{\Delta_{10}}+a\sqrt{\Delta_9}}{1-a}.
\]
The last inequality is the triangle inequality in the singular-series \(\ell^2\) space over odd squarefree moduli \(>1\). This derivation shows explicitly why subtracting a signed lower-budget count does not cost a factor on the principal major term.

## Minor arcs and exact constants

The §8 one-power seed remains \(\int_{\rm minor}|S|^2|z|^2\le(8.14+o(1))X\): the full one-power norm is bounded by \((4A_1+\log2+o(1))X\) by the uniform Selberg prime-pair upper bound of §8, and the major calculation above gives \((A_1+\log2/3+o(1))X\). Here \(A_1\le2.5568842\). Also \(\sup_{\rm minor}|S|\ll X^{3/4}\log^{O(1)}X\), using a Dirichlet approximant at scale \(\sqrt X\): if its denominator is \(>P_0\) its GRH principal term is \(O(X/\varphi(q))\); if \(q\le P_0\) on the minor arcs its main term is at most \(O(qX/(P_0\varphi(q)))\). Both are \(X^{2/3+o(1)}\) or smaller. The GRH error is \(O(X^{3/4}\log^2X)\) in either case.

Li–Liu Proposition 5.2 at \(\lambda=25/32\) makes the exceptional set of \(z\) outside
\[
 \mathcal D=\{x+iy:x\le (d+\sqrt{d^2+4d})/2,\quad x^2+y^2\le d/(1+d-x)\},\qquad d=\lambda^2/2,
\]
of measure \(O(2^{-0.501 L})\), because \(I(25/32)>0.501\ln2\). Consequently its minor contribution to the bounded polynomial norm is \(o(X)\). On the remaining minor arcs
\[
 |P(z)|^2\le M|z|^2,\qquad M=\sup_{\mathcal D}|z|^{16}|z-a|^2/(1-a)^2<0.000648820.
\]
At fixed real part \(x\) this expression increases in \(|z|^2\), since both nonnegative factors do. Set \(w=d/(1+d-x)\) on the upper boundary. Then the expression is \(w^7(w^2+Cw+E)/(1-a)^2\) with \(C=a^2-2a(1+d), E=2ad\). Endpoints use the two real quadratic roots, and the nonzero critical points solve \(9w^2+8Cw+7E=0\). The exact rational certificate uses directed square-root intervals, and verifies \(M<0.000648820\). With \(\Delta_9\le0.0000181427049\), \(\Delta_{10}\le0.0000072522426\), it also checks \(\Delta(P)<0.000166593\). Thus \(D=\Delta(P)+4.07M\) yields \(D/(1+D)<0.002800\). Both numerical inequalities are strict and round safely.

Run `python3 signed_certificate.py` (stdlib, no floating assumptions; reproduced in the appendix below). The 0.2295% line in the checker is the prefix-density bound of the addendum below (it uses the sharper 3.3907 constant, valid for prefixes; its transfer to dyadic windows is not claimed). No new constraint on the uniform dyadic character theorem is claimed, and this does not approach the fixed-budget covering lower bound.

## Addendum: Signed k=10 addendum: 0.2295% upper density over odd prefixes

**Addendum (refereed SOUND by the same two referees).** Under Dirichlet GRH,
\[
 \limsup_{X\to\infty}\frac{\#\{1\le n\le X:\ n\text{ odd and not a prime plus at most ten powers of }2\}}{X/2}
 \le 0.002295.
\]
This is the **prefix** density. The previously submitted 0.2800% theorem gives a bound in each dyadic interval \((X,2X]\). I did not establish 0.2295% for those intervals. The distinction does not affect the conventional upper density over prefixes; it does affect a stronger local window statement.

## Published prime-pair input and the precise transfer

Use [Johnston–Trudgian, Proposition 2, arXiv:2605.17825v2](https://arxiv.org/pdf/2605.17825v2), which gives the shifted-prime version of Lichtman's coefficient, uniformly for \(0<|h|<X\). In their convention \(R(X,h)\) counts \(p_1,p_2\le X\) with \(p_1-p_2=h\). For nonzero even \(h\), their right side is \((6.7814+o(1))C_0 X\prod_{p\mid h,p>2}(p-1)/(p-2)/\log^2 X\). The singular series in our convention is \(\mathfrak S(h)=2C_0\prod_{p\mid h,p>2}(p-1)/(p-2)\); therefore the multiplier of \(X\mathfrak S(h)/\log^2 X\) is **3.3907**, not 6.7814. Since \(\log p_i\le\log X\), the same bound for the weighted pair sum has right side \((3.3907+o(1))X\mathfrak S(h)\). There is no endpoint subtraction in this application.

In the signed-count proof replace \(I'\) by \((0,X]\) and sum \(F(n)\) over odd \(1\le n\le X\). For each input tuple the primes range over odd \(p\le X-s\), and \(s\le10\cdot2^L=o(X)\). The prime number theorem gives both normalized first moments \(X(1+o(1))\), uniformly in the tuple, so the signed first moment is still \(X(1+o(1))\). Deleting the prime 2 is harmless. Parseval may still count all integer outputs in the second moment.

The major-arc derivation in the first memo depends only on the consecutive interval length being \(X(1+o(1))\) and on the endpoint additive-twisted estimate. It applies unchanged to \((0,X]\) with the usual prefix GRH estimate directly: the complete-period beta integral of \(|V|^2e(h\beta)\) is \((|I'|-|h|)_+\) for any consecutive interval, and fixed-denominator localization again uses \(2^L/X=o(1)\). So the same major moments and \(\Delta(P)\) bound apply. The complex exceptional set and the minor-arc supremum bound also apply unchanged.

In the full one-power squared norm use Johnston–Trudgian's above bound for every \(h=2^i-2^j\ne0\); all such \(h\) are even and \(|h|<X\). The diagonal is bounded by \(X\log2+o(X)\) in the normalized one-power moment (use \(\sum_{p\le X}(\log p)^2\le\log X\sum_{p\le X}\log p\), then divide by \(L\)). The resulting minor seed, in units of \(2X\), is at most
\[
 C_{\rm prefix}=\frac{(3.3907-1)A_1+(2/3)\log2}{2}.
\]
With \(A_1\le2.5568842\), the existing rational certificate checks \(D=\Delta(P)+C_{\rm prefix}M\) has \(D/(1+D)<0.002295\). This completes the prefix argument with no new sieve theorem.

## Why not state the sharper dyadic-window result yet?

Johnston–Trudgian Proposition 2 is a **prefix upper bound**, not an asymptotic with an error that can be subtracted between two endpoints. Bounding the pair count in \((X-o(X),2X]\) by the published bound at \(2X\) doubles the leading sieve factor, losing the improvement. The underlying Lichtman argument (arXiv:2309.08522, Proposition 6.6 and §7) uses both ordinary linear-sieve terms and Buchstab/Wu switching. Localizing the first class at the **remainder-estimate** rather than final upper-bound level looks feasible using the two endpoints with common weights and fixed exponent slack. The switched terms also require the product-of-primes residue estimates on product windows with the same parameters; the older product statement used in the proof (arXiv:2109.02851, Proposition 5.5 / Corollary 5.6) is stated for fixed residue and short rectangular product blocks. One must explicitly check the required uniformity in \(h\) and all signed lower-bound terms, not just the positive upper estimate. That localization has not been used here. Keep 0.2800% as the dyadic-window claim and 0.2295% as the prefix addendum.

## Appendix A: `signed_certificate.py`

```python
#!/usr/bin/env python3
"""Rational certificate for the signed nine/ten-power window bound."""
from fractions import Fraction as F
from math import isqrt
from certificate import log_interval


def sqrt_upper(x,n=10**12):
    z=isqrt(x.numerator*n*n//x.denominator)
    return F(z+1,n)


def sqrt_lower(x,n=10**12):
    z=isqrt(x.numerator*n*n//x.denominator)
    return F(z,n)


def main():
    lam=F(25,32); d=lam**2/2; a=F('0.595')
    lo2,hi2=log_interval(F(2))
    I=(1+lam)/2*log_interval(1+lam)[0]+(1-lam)/2*log_interval(1-lam)[0]
    assert I>F('0.501')*hi2
    # Li–Liu region: x²+y²<=d/(1+d-x), x<=beta. Use rational
    # outer x bounds for both real endpoints (the two quadratic roots).
    discr=sqrt_upper(d*d+4*d)
    xlo=(d-discr)/2; xhi=(d+discr)/2
    wlo=d/(1+d-xlo); whi=d/(1+d-xhi)
    assert wlo>0 and whi<1
    C=a*a-2*a*(1+d); E=2*a*d
    # On the maximal-radius boundary (increase in |z|² at fixed x),
    # P(z)/z squared = w^7*(w²+Cw+E)/(1-a)².
    def B(w): return w**7*(w*w+C*w+E)/(1-a)**2
    D=(8*C)**2-4*9*7*E
    boxes=[(wlo,wlo),(whi,whi)]
    if D>=0:
        e0,e1=sqrt_lower(D),sqrt_upper(D)
        roots=[((-8*C-e1)/18,(-8*C-e0)/18),((-8*C+e0)/18,(-8*C+e1)/18)]
        boxes += [(max(wlo,l),min(whi,h)) for l,h in roots if max(wlo,l)<=min(whi,h)]
    def up(l,h):
        if l==h: return B(l)
        assert 0<=l<=h and C<0
        outer=h*h+C*l+E
        return max(F(0),h**7*outer)/(1-a)**2
    M=max(up(l,h) for l,h in boxes)
    # Rounded caps supplied by the existing X3 table.
    D9=F('0.0000181427049'); D10=F('0.0000072522426')
    local=((sqrt_upper(D10)+a*sqrt_upper(D9))/(1-a))**2
    c=F('4.07')
    assert M<F('0.000648820') and local<F('0.000166593')
    Dtot=local+c*M
    assert Dtot/(1+Dtot)<F('0.002800')
    A1=F('2.5568842')
    k3=((F('3.3907')-1)*A1+(F(2,3))*hi2)/2
    Dtot_alt=local+k3*M
    assert Dtot_alt/(1+Dtot_alt)<F('0.002295')
    print('Exceptional exponent > 0.501 bits per digit')
    print('Candidate extremes:',len(boxes))
    print('M < 0.000648820, local variance < 0.000166593')
    print('Verified final bound < 0.2800% with unchanged X3 seed')
    print('If the sharper 3.3907 sieve transfers: < 0.2295% (comparison only)')

if __name__=='__main__':main()
```

## Appendix B: output

```text
Exceptional exponent > 0.501 bits per digit
Candidate extremes: 3
M < 0.000648820, local variance < 0.000166593
Verified final bound < 0.2800% with unchanged X3 seed
If the sharper 3.3907 sieve transfers: < 0.2295% (comparison only)
```

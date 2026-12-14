# A strict character Wiener-norm gap for dyadic Hamming balls

**Status.** Refereed SOUND with no gaps by an independent referee (R3 in the paper), including the certificate. This is part (ii) of Proposition 6.16 of the paper (v83).

**Result.** The minimum Wiener exponent is strictly above the Parseval floor for every fixed \(0<\beta<1/2\), uniformly in the target \(n\). In the separate-character absolute-error/trim framework, this raises the certified method floor from \(0.110027864\ldots\) to **0.111295**. This is not a lower bound on actual prime representations.

## Statement

Let \(G=(\mathbb Z/2^K)^\times\) and \(B=B_{\beta,n}=\{a\in G:\operatorname{wt}((n-a)\bmod 2^K)\le\beta K\}\), with the standard nonnegative representative. For a probability \(\mu\), use \(\widehat\mu(\chi)=\sum_a\mu(a)\overline{\chi(a)}\) and \(A_K(\mu)=\sum_\chi|\widehat\mu(\chi)|\). Entropy \(H_2\) and relative entropy \(D_2\) are in bits. For \(0<\delta<\beta<1/2\), put
\[
 b=\min\!\left(D_2(\delta\|\beta),\ \frac{\beta(1-\beta)}{\ln2}[1-(1+2\delta)^{-1/2}]\right),
 \qquad \varepsilon_\delta(\beta)=\frac{1-2\beta}{2}b>0.
\]
If \(\mu(B)\) is bounded below by a positive constant, then
\[
 A_K(\mu)\ge 2^{K(1-H_2(\beta)+\varepsilon_\delta(\beta))-O_{\beta,\delta}(K^{2/3})}.
\tag{1}
\]
The implicit constant may depend on the given mass lower bound. This includes hard and soft support. Even under only \(\mathbb E_\mu\operatorname{wt}\le\beta K\), the same **liminf exponent** holds: test the ball at \(\beta+\xi\), which has mass at least \(\xi/(\beta+\xi)\), then let \(\xi\downarrow0\) with \(\delta\) fixed. For a closed-form gap choose \(\delta=\beta/2\). Natural-log relative entropy is at least \(2(\delta-\beta)^2\) by its second derivative \(1/[\delta(1-\delta)]\ge4\); also \(1-(1+\beta)^{-1/2}\le\beta/2\) by convexity. Thus the second term is smaller, giving the explicit positive gap \((1-2\beta)\beta(1-\beta)[1-(1+\beta)^{-1/2}]/(2\ln 2)\).

## Proof: high conductor saving, then duality

**1. Linearize.** For a character of conductor \(2^J\) with \(J\ge3\), write \(r=\lceil J/2\rceil\), \(s=\lfloor J/2\rfloor\), \(D=2^s\). Consider
\[
 P_\chi(z)=\sum_{t<2^K:\,n-t\text{ odd}}z^{\operatorname{wt}(t)}\chi(n-t).
\]
Write \(t=u+2^r v+2^J w\), \(u<2^r,v<D,w<2^{K-J}\). The subgroup \(1+2^r h\) mod \(2^J\) is additive in \(h\) mod \(D\); the character restricts to \(e(kh/D)\), \(k\) odd, since it is nontrivial on \(1+2^{J-1}\). Here \(e(x)=e^{2\pi i x}\). For each admissible \(u\) the frequency in \(v\) is \(\ell=-k(n-u)^{-1}\bmod D\), with at most two prefix preimages per frequency. The sum over \(v\) is \(\prod_{i<s}(1+z e(2^i\ell/D))\), times prefix weight and phase; the sum over \(w\) contributes \((1+z)^{K-J}\).

**2. Control the exceptional prefix mass.** On \(|z|=y=\beta/(1-\beta)\), normalize prefix weights \(y^{\operatorname{wt}(u)}\) on the required parity. The \(m=r-1\in\{s-1,s\}\) unfixed bits are independent Bernoulli\((\beta)\), and the normalizer is at most \((1+y)^r\). Let \(T(\ell)\) count adjacent bit changes in the \(s\)-bit frequency string. There are at most \(2^{1+sH_2(\delta)}\) strings with \(T<\delta s\) (choose initial bit and change positions). Their preimages have at most twice that count. Prefixes with fewer than \(\delta m\) ones among unfixed bits have total mass at most \(2^{-mD_2(\delta\|\beta)}\) by Chernoff. The other prefix atoms are each at most \(2^{-m(H_2(\delta)+D_2(\delta\|\beta))}\); hence total exceptional mass is \(O_{\beta,\delta}(2^{-sD_2(\delta\|\beta)})\).

**3. Bound the doubling orbit uniformly in phase.** Let \(Z_i=e(2^i\ell/D)\), \(M=s^{-1}\sum_{i<s}Z_i\), \(R=|M|\). At each transition position, the initial two digits are 01 or 10, so \(\Re Z_i\le0\) and \(1-\Re M\ge T/s\). Because \(Z_i^2=Z_{i+1}\), the mean of the squares differs from \(M\) by at most \(2/s\). Its distance to \(M^2\) is at most the mean of \(|Z_i-M|^2\), equal to \(1-R^2\). Therefore \(R|1-M|\le1-R^2+2/s\). Multiplying \(2(1-\Re M)=1-R^2+|1-M|^2\) by \(R^2\) gives
\[
 2R^2 T/s\le R^2(1-R^2)+(1-R^2+2/s)^2\le1-R^2+4/s+4/s^2.
\]
For \(T\ge\delta s\) this gives \(R\le(1+2/s)/\sqrt{1+2\delta}\). So for every common phase \(\theta\),
\[
 \sum_{i<s}\sin^2(\pi(\theta+2^i\ell/D))\ge(s/2)(1-R)\ge(s/2)[1-(1+2\delta)^{-1/2}]-1.
\]
Use \(|1+y e(x)|/(1+y)\le\exp[-2\beta(1-\beta)\sin^2(\pi x)]\). The good product and the exceptional mass give \(\sup_{|z|=y}|P_\chi(z)|\ll(1+y)^K 2^{-sb}\). Cauchy's coefficient formula summed to \(\lfloor\beta K\rfloor\) costs at most \(y^{-\beta K}/(1-y)\), proving
\[
 |\widehat{1_B}(\chi)|\ll_{\beta,\delta}2^{K H_2(\beta)-sb}.
\tag{3}
\]

**4. Remove low conductors in the dual.** Take \(j=\lfloor(1-2\beta)K-K^{2/3}\rfloor\) and let \(P_j\) average on cosets of the reduction kernel to \(2^j\). In each coset the top \(K-j\) bits of \((n-a)\bmod 2^K\) run uniformly; their mean weight alone exceeds \(\beta K\) by \(K^{2/3}/2\). Thus \(\|P_j1_B\|_\infty\le e^{-K^{1/3}/2}\) by Hoeffding. For \(f=1_B-P_j1_B\), the Fourier transform is zero for conductor \(\le2^j\) and unchanged otherwise. Equation (3) applies with \(s\ge j/2-O(1)\). Fourier inversion gives
\[
 \mu(B)-\|P_j1_B\|_\infty\le \mathbb E_\mu f\le A_K(\mu)\max_\chi|\widehat f(\chi)|/|G|,
\]
which is (1). No inference from exact Parseval equality to near equality is used. Taking instead \(j=aK+O(1)\) for fixed \(0<a<1-2\beta\) makes the projection density exponentially small. In particular an interval in the discrete-log coordinate of size \(2^{K H_2(\beta)+o(K)}\) (with a fixed sign) has exponentially small fraction in \(B\): its uniform law has \(A_K\ll (|G|/\mathrm{length})\log q\) by the geometric-sum bound. This is a consequence, not a hypothesis of the proof.

## Numerical class floor

Put \(c_0=0.111295\). With \(c=1/2-(1/2-\beta)/(2\max(\gamma,1/2))\), \(\beta\ge c_0\) already gives \(c\ge c_0\). For \(\beta<c_0\), let \(F(\beta)=1-H_2(\beta)-(1/2-\beta)/(1-2c_0)\), decreasing since \(H_2'(\beta)>2\). On each box \([a,b]\) below, both \(D_2(\delta\|\beta)\) and \(\beta(1-\beta)\) increase. Lower-bound \(F\) at \(b\) and the two terms in the spectral margin at \(a\), with prefactor \((1-2b)/2\). The rational checker yields:

| Box | \(\delta\) | Margin (rounded down) |
|---|---:|---:|
| [0, .109] | Parseval only | .000155621302 |
| [.109, .1108] | .07509 | .000723604646 |
| [.1108, .11125] | .07618 | .000049599656 |
| [.11125, .111286] | .07645 | .000013175795 |
| [.111286, .111294] | .076478 | .000001741151 |
| [.111294, .111295] | .0764834 | .000000501858 |

Run `python3 certificate.py` (rational log/atanh intervals and root bounds by squaring) and `python3 finite_checks.py` (exact indexing checks). The crossing \(0.111295191\ldots\) is numerical only. The class floor does not prove sharpness or obstruct cancellation across characters. The mean-only guarantee is for the spectrum, not an achievability argument: a mean bound alone does not supply sufficient off-ball trimming near \(\beta K\).

## Appendix A: `certificate.py`

```python
#!/usr/bin/env python3
"""Exact rational proof of the numerical lower floor 0.111295.

The analytic theorem is stated in memo.md. No assertion uses floating point.
"""
from fractions import Fraction as F


def log_interval(x, terms=110):
    assert x > 0
    z=(x-1)/(x+1)
    a=z
    s=F(0)
    for j in range(terms):
        s+=a/(2*j+1)
        a*=z*z
    err=2*abs(a)/((2*terms+1)*(1-z*z))
    return 2*s-err,2*s+err


LOG2_LO, LOG2_HI=log_interval(F(2))
def orbit_loss_lower(d):
    """Lower bound for 1 - (1+2d)^(-1/2), by exact squaring."""
    n=10**14
    lo,hi=0,n
    while hi-lo>1:
        mid=(hi+lo)//2
        if F(n-mid,n)**2*(1+2*d)>=1:
            lo=mid
        else:
            hi=mid
    z=F(lo,n)
    assert 0<=z<1 and (1-z)**2*(1+2*d)>=1
    return z


def entropy_upper(x):
    return (-x*log_interval(x)[0]-(1-x)*log_interval(1-x)[0])/LOG2_LO


def divergence_lower(d,b):
    natural=d*log_interval(d/b)[0]+(1-d)*log_interval((1-d)/(1-b))[0]
    assert natural>0
    return natural/LOG2_HI


def round_down(x,k=12):
    n=10**k
    y=x*n//1
    return f'{y//n}.{y%n:0{k}d}'


def main():
    c=F('0.111295')
    # For beta <= c < 1/5, H_2'(beta) > 2 and 1/(1-2c)<2.
    assert 0<c<F(1,5) and 1/(1-2*c)<2
    boxes=list(map(lambda w: tuple(map(F,w)),[
         ('0','.109','0'),
         ('.109','.1108','.07509'),
         ('.1108','.11125','.07618'),
         ('.11125','.111286','.07645'),
         ('.111286','.111294','.076478'),
         ('.111294','.111295','.0764834'),
    ]))
    assert boxes[0][0]==0 and boxes[-1][1]==c
    for left,right in zip(boxes,boxes[1:]): assert left[1]==right[0]
    for a,b,d in boxes:
        assert 0<=a<b<=c
        # F(beta)=1-H_2(beta)-(1/2-beta)/(1-2c), decreasing here.
        base=1-entropy_upper(b)-(F(1,2)-b)/(1-2*c)
        eps=F(0)
        if d:
            assert 0<d<a
            # D(d||beta) and beta(1-beta) both increase on this box.
            eps=(1-2*b)/2*min(divergence_lower(d,a),orbit_loss_lower(d)*a*(1-a)/LOG2_HI)
        assert base+eps>0
        print(f'[{a}, {b}]: δ={d}, min gamma margin > {round_down(base+eps)}')
    # beta>=c uses cost>=beta, or cost>=1/2 if beta>1/2. At beta=0
    # use the limiting Parseval inequality (or the point-mass case).
    print('Certified class floor:',round_down(c,7))

if __name__=='__main__': main()
```

## Appendix B: `finite_checks.py`

```python
#!/usr/bin/env python3
"""Exact finite checks of the character linearization and projection indexing."""
from collections import Counter
from math import comb


def check_linearization():
    count=0
    for J in range(3,13):
        Q=2**J
        r=(J+1)//2
        s=J//2
        D=2**s
        N=2**(J-2)
        coord={}
        a=1
        for t in range(N):
            coord[a]=(0,t)
            coord[-a%Q]=(1,t)
            a=a*5%Q
        assert a==1 and len(coord)==Q//2
        sign,k=coord[1+2**r]
        assert sign==0 and k%(2**(r-2))==0 and (k//(2**(r-2)))%2==1
        for a in range(1,Q,2):
            sign,t=coord[a]
            inv=pow(a,-1,D)
            for v in range(D):
                assert coord[(a-2**r*v)%Q]==(sign,(t-k*inv*v)%N)
                count+=1
        for n in (0,1,5,Q-1,Q+17):
            for odd_k in (1,3,D-1):
                cc=Counter((-odd_k*pow((n-u)%D,-1,D))%D for u in range(2**r) if (n-u)%2)
                assert max(cc.values())<=2**(r-s)
    print('Exact linearized character-coordinate checks:',count)


def check_projection():
    count=0
    for K in range(3,9):
        Q=2**K
        for j in range(1,K):
            m=K-j
            hcap=K//3
            bound=sum(comb(m,h) for h in range(min(m,hcap)+1))
            for n in (0,1,2,5,Q-1,Q+3):
                for low in range(1,2**j,2):
                    T=[(n-(low+2**j*b))%Q for b in range(2**m)]
                    assert len({t%2**j for t in T})==1
                    assert sorted(t//2**j for t in T)==list(range(2**m))
                    assert sum(t.bit_count()<=hcap for t in T)<=bound
                    count+=1
    print('Exact coset density checks:',count)


def check_changes():
    count=0
    for s in range(1,15):
        D=2**s
        freq=Counter()
        for ell in range(D):
            bit_changes=((ell^(ell>>1))&(2**(s-1)-1)).bit_count()
            shift_changes=sum(D//4 <= (ell<<i)%D < 3*D//4 for i in range(s-1))
            assert bit_changes==shift_changes
            freq[bit_changes]+=1
            count+=1
        assert all(freq[j]==2*comb(s-1,j) for j in range(s))
    print('Exact orbit-transition checks:',count)

if __name__=='__main__':
    check_linearization()
    check_projection()
    check_changes()
```

## Appendix C: output

```text
[0, 109/1000]: δ=0, min gamma margin > 0.000155621302
[109/1000, 277/2500]: δ=7509/100000, min gamma margin > 0.000723604646
[277/2500, 89/800]: δ=3809/50000, min gamma margin > 0.000049599656
[89/800, 55643/500000]: δ=1529/20000, min gamma margin > 0.000013175795
[55643/500000, 55647/500000]: δ=38239/500000, min gamma margin > 0.000001741151
[55647/500000, 22259/200000]: δ=382417/5000000, min gamma margin > 0.000000501858
Certified class floor: 0.1112950
Exact linearized character-coordinate checks: 187240
Exact coset density checks: 1476
Exact orbit-transition checks: 32766
```

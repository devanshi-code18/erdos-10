# Signed fixed-budget densities without GRH

**Status.** Refereed by two independent referees (both SOUND; both reran the certificate); Lean formalization in progress. This is Theorem 8.14 of the paper (v86).

**Claims.** At budget ten the odd failure upper density is at most **0.9032% unconditionally on prefixes** (previously 4.4029%), **0.1656% under Dirichlet GRH on prefixes** (previously 0.2295%), and **0.1954% under Dirichlet GRH in dyadic windows** (previously 0.2800%). A simpler three-term unconditional witness already gives **0.9916%**. All figures are rounded up; the unconditional result uses the two cited preprints as literature inputs, not the published-only Pintz–Ruzsa-II column. The 0.9032% is **not** a per-window unconditional result. The certificate verifies witnesses, not global optima.

## 1. Precise inputs and the signed support argument

Use the prime-only logarithmic sum S over the spectrum interval I, z = L⁻¹∑_{a=1}^L e(2^aα), and real P(z) = ∑_{j=2}^k a_j z^j with P(1)=1. Define R_j(n) using ordered tuples of j exponents with repeats and normalization L⁻ʲ, with the prime in I. Then F(n)=∑a_j R_j(n) vanishes on every failure (even if F itself takes negative values). Its full squared ℓ² norm is ∫₀¹|S|²|P(z)|² by finite Parseval. If the target interval contains X/2+O(1) odd n, its first moment of each R_j is X(1+o(1)); thus on the represented odd targets signed Cauchy–Schwarz gives failure limsup ≤ D/(1+D) when the integral is ≤ 2X(1+D+o(1)). No Hardy–Littlewood pair asymptotic is used.

**Unconditional prefix setting.** Keep exactly the objects of the circle-method column c=3.25 of the paper's unconditional fixed-budget theorem: I=(X^{1−ε₀},X], fixed small ε₀>0, L=⌊log₂X⌋, major arcs q≤P₀, |β|≤P₀/(qX), with level X^θ, θ=4/9−1/1000, or the admissible level in the paper with the same seed cap and θ>2/5. For the first moment on 1≤n≤X, restrict the tuples in a lower bound to a_i≤L−⌈√L⌉, an asymptotic fraction 1 of all tuples. Their shifts s=o(X) uniformly, and the available prime interval (X^{1−ε₀},X−s] has prime log mass X(1+o(1)). The upper bound uses all primes ≤X. Apply these statements separately to each R_j before taking the signed combination. The precise existing major/minor inputs used are:

1. For every fixed j≥2 in support(P), limsup X⁻¹∫_major |S|²|z|^{2j} ≤ A_j = 2(1+Δ_j), the pure moment of the unconditional circle-method column. This is the input called `MajorArcInput j ε₀` in E6/Uncond325.lean after dividing by L^{2j}. It uses Pintz's explicit formula (Acta Arith. 210 (2023), 53–94, arXiv:1804.05561) and the exceptional-zero estimates of Pintz–Ruzsa II (Acta Math. Hungar. 161 (2020), 569–582, Cor. 1 and Lemma 1). We do not infer it from the final unpartitioned Lemma 9 bound.
2. The one-power seed is limsup (2X)⁻¹∫_minor |S|²|z|² ≤3.25, using the same major arcs. Equivalently subtract the one-power major lower bound X(A₁+θ log 2−o(1)) from the full bound X(3.3907 A₁+log 2+o(1)), where A₁≤2.5568842. The factor 3.3907 comes from Johnston–Trudgian Prop. 2 (arXiv:2605.17825v2, based on Lichtman), counting p,p′≤X and hence still upper bounding the two cutoff primes. All nonzero shifts 2^a−2^b satisfy 0<|h|<X. The cap holds for θ above, checked by exact logarithm intervals. This is a seed bound on the minor arcs themselves; the c=4.0826 final theorem is not being used as a seed.
3. Vaughan's bound gives sup_minor |S| ≪ X^{4/5}log⁴X via Dirichlet approximation at ⌈X/P₀⌉. Outside the major arcs the reducing denominator q is >P₀; the first and third Vaughan terms have exponents at most 1−θ/2<4/5 (up to the harmless ceiling or an admissible level exponent in the same short interval). Apply at each endpoint and remove prime powers with O(√X log²X). No zero-location hypothesis here.

**GRH settings.** Keep the previously refereed inputs, shortened L=⌊log₂X−√log₂X⌋, and major level X^{1/3}/log⁴X. For odd (X,2X] use I=(X−k2^L,2X] and seed 4.07; for odd n≤X use I=(0,X] and seed 3.287421, both in units 2X. These are respectively the uniform Selberg and Johnston–Trudgian seeds from the earlier signed proof. Under Dirichlet GRH, sup_minor |S|≪X^{3/4}log²X, and the pure major-arc moment ≤(A_j+o(1))X for every fixed j≥2, by the same positive diagonal/Ramanujan proof. The moment proof rather than just the final bound at j=9,10 is reused. Prime 2 is omitted in every spectrum interval. The first moment in the GRH window or prefix follows directly from s≤k2^L=o(X) and the ordinary prime number theorem.

## 2. Why the unconditional signed major moment needs no new zero estimates

The following argument uses just the **pure major upper bounds** and the ordinary fixed-denominator prime number theorem in arithmetic progressions. For fixed Q,T, take the cores |β|≤T/X around each reduced a/q with q≤Q (circle convention). They are eventually disjoint and contained in the major arcs. Uniformly for bounded t=Xβ,

S(a/q+t/X)/X → (μ(q)/φ(q)) ∫_J e(tu)du,    z(a/q+t/X) → φ_q(a),

where J=(0,1] in either prefix case, J=(1,2] in the GRH window, both length 1, and φ_q(a) is the periodic doubling average (starting at exponent 1). The first limit is fixed-q PNT in progressions and partial summation; a shrinking lower endpoint cut of scaled length o(1) makes no difference, by PNT and positivity. The second follows by period averaging plus |z(a/q+t/X)−z(a/q)| ≤ 2π|t|(2^{L+1}−2)/(XL)=O(T/L), even with the **full** length L.

Let b_T=∫_{−T}^T|∫_J e(tu)du|²dt; b_T↑1 by Plancherel. Each normalized pure or signed core integral therefore converges exactly to b_T times its finite squarefree q-series with weight μ(q)²/φ(q)². For q even squarefree, matching a/(2d) to a mod d after evaluating 2^j makes the doubling average agree with an odd-modulus average after a unit relabeling; φ(2d)=φ(d). The q=1,2 terms both have φ_q=1. Hence as T,Q→∞ the pure cores exhaust A_j. In detail the limsup normalized mass of each pure monomial on the remaining major arcs is at most A_j minus that pure-core limit, since the full major limsup is ≤A_j and the complementary integrand is nonnegative. It tends to 0 for each fixed j. The signed tail is at most C_P times the sum of these pure tails by finite Cauchy–Schwarz. Thus the full normalized signed major integral converges to 2(1+Δ(P)), with

Δ(P)=∑_{q>1 odd squarefree}φ(q)⁻²∑_{(a,q)=1}|P(φ_q(a))|².

This step neither derives a new unconditional additive-twist estimate for general q nor asserts uniformity in k. It transfers the known pure moment cap using positivity and a **fixed** Q,T limit first. The published exceptional-zero treatment is used only where it was already needed for that pure cap and the seed.

## 3. Minor region, exact optimizable bound, and certificates

Take the intersection Ω = D_λ ∩ {|z|≤R}, where D_λ is Li–Liu arXiv:2610.15784v1 Prop. 5.2's region: with d=λ²/2 and β=(d+√(d²+4d))/2, x≤β and |z|²≤d/(1+d−x). Use λ=0.8413 and R=0.789401 unconditionally, λ=0.7800 and R=0.716345 under GRH. Exact rational logs give Li–Liu exponents strictly above 0.60010 and 0.50005 bits/digit, respectively. With the stated sup estimates their exceptional contributions are o(X), even for shortened L in the GRH case. The independent radial truncation is Pintz–Ruzsa I (Acta Arith. 109 (2003), 169–194), §7 Cor. 2 and Cor. 1 for N=X and full L=⌊log₂X⌋: exceptions O(X⁻³ᐟ⁵L⁻¹⁰⁰) or O(X⁻¹ᐟ²L⁻¹⁰⁰), with radii printed 0.7894008449792309 or 0.7163435444776661. They start at exponent 0 instead of 1, which is a doubling map of the circle and preserves measure. In the GRH case, apply Cor. 1 to the full length and use sup|z_full−z_short|≤2(L_full−L_short)/L_full=o(1); the larger radius R absorbs this loss. This avoids the erroneous substitution of 2^L for X in the radial exceptional bound at shortened L. Both exceptional sets can be discarded separately since P is bounded on the unit disk. The minor contribution is at most 2X(cM+o(1)), where c is the seed above and M=sup_{z∈Ω}|P(z)/z|². A disk-only estimate would give no signed improvement: if f=P/z has degree at most k−1 and f(1)=1, maximum modulus for w^{k−1}f(1/w) on |w|≤1/R gives sup_{|z|≤R}|f(z)|≥R^{k−1}. We use the complex restriction in addition to the radius.

**Exact local Gram.** Let G be the finite real Gram matrix for 1<q≤129 odd squarefree, with q-weight φ(q)⁻² and all primitive numerators. Write H_r=G_rr and B_r for the supplied upper cap of Δ_r. Then a valid cap for the local term is

T(P)=aᵗGa+(∑_j |a_j|√(B_j−H_j))².

This is the exact signed energy on the head and triangle inequality in weighted ℓ² on the complement, not subtraction of two upper bounds. For the exact G computation, the integer vector C_j modulo q counts j-fold ordered sums of the period orbit (convolution, total T_q^j). The (j,l)-entry is

φ(q)⁻² T_q^{−j−l} ∑_{d|q} d μ(q/d) ∑_{r mod d} C_j^{(d)}(r) C_l^{(d)}(r),

where superscript (d) sums over residues with that image. This is the Ramanujan-sum identity expanded on the head. `local_gram.py` uses no floating point and tests the q=3 head identity independently. Local caps `moment-caps.json` are the paper's stated upward caps, replacing Δ₉ and Δ₁₀ by their explicitly checked sharp caps 0.0000133520588 and 0.0000054676982. The certificate does not reprove the full large-modulus estimates in those supplied caps.

**Exact complex maximum.** The quotient P/z is a polynomial. As R<β the boundary of Ω lies on either |z|=R, x∈[1+d−d/R²,R], or the curve x=1+d−d/w, w=|z|²∈[w₀,R²], where w₀=((√(d²+4d)−d)/2)². In fact x+√w on the curve is strictly increasing in w and vanishes at w₀, so no smaller w can occur on it. A rational enclosure extends w₀ downwards. The identity u_m=z^m+conj(z)^m with u₀=2,u₁=2x,u_m=2xu_{m−1}−wu_{m−2} expresses |P/z|² as a bivariate polynomial in x,w. Substituting the two boundary formulas and clearing a positive power of w gives two univariate rational inequalities for any proposed cap. The checker verifies these with exact Bernstein coefficient bounds and bisections; maximum modulus transfers to all of Ω. The optimizer's grid is advisory only. It never proves a maximum or an extremality claim. The final failure cap is (T(P)+cM)/(1+T(P)+cM), evaluated exactly after upward square-root enclosures.

**Budget-ten witnesses (exact first coefficients; a₁₀ set to 1 minus their sum).** Omitted coefficients are zero.

| Setting | Nonzero coefficients below degree ten | Odd failure upper cap |
|---|---|---:|
| Unconditional prefix | a₂=.00000237, a₃=.00581430, a₄=−.02488908, a₇=.59351297, a₉=−4.49783937 | 0.9032% |
| Unconditional prefix, three terms | a₈=1.76328222, a₉=−6.41849401 | 0.9916% |
| GRH prefix | a₂=−.00031080, a₄=−.00128299, a₇=.24293403, a₉=−2.68916879 | 0.1656% |
| GRH dyadic window | a₂=.00024248, a₄=−.00529931, a₇=.28314981, a₉=−2.83130903 | 0.1954% |

For example, the unconditional full witness has M≤0.0024758401270, T≤0.0010672513246 and failure ≤0.9031422% by outward rounding. The six-term coefficient vector includes degree ten; the three-term fallback is a more compact formalization target if needed. Run `python3 certify_signed.py` with `local_gram.py`, `witnesses.json` and `moment-caps.json` beside it (all reproduced in the appendices below); no third-party package is needed. The output (Appendix E) gives every k=6…21 and all hypothesis variants.

## 4. Certified crossings and decay in k

The first certified budgets among the listed witnesses (not lower bounds on the true required budget) are as follows. Each row lists budgets for *strictly below* 1%, 0.1%, 0.01%, in order. All-integer bounds average the adjacent odd bounds: for even n, represent n−1 at budget k−1 and add 1. Prefix endpoints change by at most one, dyadic endpoints by O(1).

| Setting | Odd budgets | All-integer budgets |
|---|---|---|
| Unconditional prefix | 10, 14, 19 | 11, 15, 19 |
| GRH prefix | 8, 11, 14 | 9, 12, 15 |
| GRH dyadic window | 9, 11, 15 | 9, 12, 15 |

At the unconditional odd crossings the exact upper percentages rounded up to seven decimal places are 0.9031422, 0.0913764, 0.0071075; at GRH prefix 0.8592950, 0.0786305, 0.0096256; at GRH window 0.4445095, 0.0928957, 0.0056633. The exact checker also verifies the three all-integer crossing triples and their values.

**A repeatable exponential minor term.** Let Q(z)=z⁸(2z−1); for k=1+9m+r with 0≤r≤8 use P_k(z)=z^{1+r}Q(z)^m. Exact certificates prove sup_Ω|Q|² ≤0.007930 < 0.585⁹ unconditionally and ≤0.000996 <0.465⁹ under GRH. Thus M_k≤R^{2r} sup|Q|^{2m}=O(b^k) with b=.585/.465, versus the old monomial squared bases R²≈.623154/.51315. To control the local contribution do **not** pay the ℓ¹ sum of the repeated polynomial's coefficients. On every periodic doubling orbit let u_a=e(2^aξ/q), z=E u_a, w=|z|². The identity E|u_{a+1}−u_a|²=2(1−Re z) and the bound E|u_{a+1}−u_a|²≤4(1−w) imply Re z≥2w−1. Hence |2z−1|²≤1+4(1−w) and |Q(z)|²≤w⁸(1+4(1−w))≤w⁴ by convexity of w↦w⁻⁴ (with w=0 by continuity). Consequently Δ(P_k)≤Δ_{1+r+4m}. One may take the minimum with the simple monomial bound for every k.

**Explicit envelope for the local term.** For primitive ξ at odd q≤2^s and a window of B=s+1 consecutive doubling iterates, at least one circular distance ||2^aξ/q|| is ≥1/4: if all are <1/4, distances double at every step starting from ≥1/q, a contradiction. Double-count circular windows of length B in the period. This gives E|u_{a+1}−u_a|²≥2/B and hence w≤1−1/(2B). The q≤2^s contribution to Δ_K is at most Δ₁ exp(−(K−1)/(2(s+1))).

For q>2^s, fix 3≤h≤K and use monotonicity in the exponent. The exact dyadic large-sieve block estimate underlying E6's `TailBins.lean` is (4u²+πh2^{b−1}) R_s/u² · D_h(b)/b^{2h} for u=2^i, R_s≤2i+3 and b=2i−4 for i≥37. Here D_h(b) counts equal sums of two ordered h-tuples of powers from a box of b exponents. For a fixed positive sum its binary digits are the roots of a full binary forest: reversing carries splits a power into two equal halves. Order roots by their binary positions and allow plane trees. A forest with h leaves and t roots has 2h−t nodes; the preorder leaf/internal bit string, with the ordered roots fixed, uniquely specifies the shape. There are at most 4^h shapes, and each leaf multiset has at most h! orders, so D_h(b)≤(4h)^h b^h. Thus the same telescoping that proves the E6 general tail bound, with this carry constant substituted, gives

Δ_K ≤ Δ₁ exp(−(K−1)/(2(s+1))) + [1.1(4+3.1416h/32)(4h)^h] / [2(h−2)(2s−6)^{h−2}]   (s≥37).

For clarity, the block is bounded by 1.1(4+3.1416h/32)(4h)^h/(2i−4)^{h−1}, since 2i+3≤1.1(2i−4). Summing via the decreasing power integral yields the displayed tail. Choose s=⌊√K⌋ and h=⌊(2s−6)/16⌋ for sufficiently large K. Then 4h/(2s−6)≤1/4 and h=s/8+O(1), so the tail is O(s²4^{−h}); the head has exponent at least (1/2+o(1))√K. In particular Δ_K=O(e^{−√K/10}); for the repeat block this gives a total signed-second-moment cap O(e^{−√k/16}+b^k). This is an upper envelope for this method, not the actual decay law or a uniform-in-X statement. The separate unconditional growing-budget theorem in the paper already bounds the actual exceptional set by C X e^{−k/200} (over its stated range). The present gains concern much smaller explicit fixed thresholds and a sharper geometric minor component, not an improvement to that separate exponential theorem.

## Appendix A: `certify_signed.py`

```python
#!/usr/bin/env python3
"""Exact certificates for fixed budgets. No approximate maximum or sqrt is trusted."""
import json
from collections import defaultdict
from fractions import Fraction as F
from math import comb,isqrt
from pathlib import Path
from local_gram import gram

here=Path(__file__).resolve().parent
caps={int(j):F(v) for j,v in json.loads((here/'moment-caps.json').read_text()).items()}
regimes={
 'uncond':(F('.8413'),F('.789401'),F('3.25'),F('.60010')),
 'grh_prefix':(F('.7800'),F('.716345'),F('3.287421'),F('.50005')),
 'grh_window':(F('.7800'),F('.716345'),F('4.07'),F('.50005')),
}

def sqrt_lo(a,s=10**14):
    assert a>=0
    return F(isqrt(a.numerator*s*s//a.denominator),s)

def sqrt_up(a,s=10**14):
    r=sqrt_lo(a,s)
    return r if r*r==a else r+F(1,s)

def log_interval(x,N=100):
    assert x>0
    u=(x-1)/(x+1); p=u; s=0
    for j in range(N):
        s+=p/(2*j+1); p*=u*u
    e=2*abs(p)/((2*N+1)*(1-u*u))
    return 2*s-e,2*s+e

def bivar(a,j0):
    # u[n]=z^n+conj(z)^n, x=Re z and w=|z|².
    u=[{(0,0):2},{(1,0):2}]
    for n in range(2,len(a)):
        v=defaultdict(int)
        for (i,j),c in u[-1].items(): v[i+1,j]+=2*c
        for (i,j),c in u[-2].items(): v[i,j+1]-=c
        u.append(v)
    G=defaultdict(F)
    for i,ai in enumerate(a):
        G[0,j0+i-1]+=ai*ai
        for j,aj in enumerate(a[:i]):
            if ai*aj==0: continue
            for (x,w),c in u[i-j].items(): G[x,w+j0+j-1]+=ai*aj*c
    return {m:c for m,c in G.items() if c}

def bernstein(pol,l,h):
    n=max(pol)
    t=[F(0)]*(n+1)
    for i,c in pol.items():
        for j in range(i+1): t[j]+=c*comb(i,j)*l**(i-j)*(h-l)**j
    return [sum(t[j]*F(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]

def half(coeff):
    l=[]; r=[]
    while coeff:
        l.append(coeff[0]); r.append(coeff[-1])
        coeff=[(a+b)/2 for a,b in zip(coeff,coeff[1:])]
    return l,r[::-1]

def prove_nonnegative(pol,l,h):
    stack=[(bernstein(pol,l,h),0)]; count=0
    while stack:
        co,depth=stack.pop(); count+=1
        if min(co)>=0: continue
        if co[0]<0 or co[-1]<0 or depth==26: raise ArithmeticError('cap not verified')
        stack.extend((c,depth+1) for c in half(co))
    return count

def max_certificate(a,j0,lam,R,cap):
    d=lam*lam/2
    assert 0<R<1 and R*R<d*(1+R)  # x<=β is strictly inactive on the disk
    s=d*d+4*d
    lo=((sqrt_lo(s)-d)/2)**2; stop=R*R
    assert 0<lo and ((sqrt_up(s)-d)/2)**2<stop
    xr=1+d-d/stop
    assert -R<xr<R
    G=bivar(a,j0)
    p=max(0,max(i-j for i,j in G))
    f=defaultdict(F,{p:cap}); g=defaultdict(F,{0:cap})
    for (i,j),c in G.items():
        g[i]-=c*stop**j
        for l in range(i+1):
            f[p+j-i+l]-=c*comb(i,l)*(1+d)**l*(-d)**(i-l)
    return prove_nonnegative(f,lo,stop)+prove_nonnegative(g,xr,R)

def local_upper(a,j0,head=129):
    k=j0+len(a)-1
    G=gram(head,k,j0)
    exact=sum(ai*aj*G[i][j] for i,ai in enumerate(a) for j,aj in enumerate(a))
    rest=[caps[j0+i]-G[i][i] for i in range(len(a))]
    assert exact>=0 and min(rest)>=0
    return exact+sum(abs(v)*sqrt_up(t) for v,t in zip(a,rest))**2

def cdec(f,d):
    n=-((-f*10**d)//1); D=10**d
    return f'{n//D}.{n%D:0{d}d}'

def row(name,k,a,j0,M):
    lam,R,seed,ρ=regimes[name]
    assert sum(a)==1 and j0>=2 and j0+len(a)-1==k
    n=max_certificate(a,j0,lam,R,M)
    T=local_upper(a,j0)
    D=T+seed*M
    return D/(1+D),T,n

def explicit(k,j0,a):
    a=list(map(F,a)); a.append(1-sum(a)); assert j0+len(a)-1==k
    return a

def main():
    L2,U2=log_interval(F(2))
    assert L2>0
    assert ((F('3.3907')-1)*F('2.5568842')+F(2,3)*U2)/2 < regimes['grh_prefix'][2]
    assert (3*F('2.5568842')+F(2,3)*U2)/2 < regimes['grh_window'][2]
    theta=F(4,9)-F(1,1000)
    assert ((F('3.3907')-1)*F('2.5568842')+(1-theta)*U2)/2 < regimes['uncond'][2]
    assert max(1-theta/2,(1+1-theta)/2)<=F(4,5)
    for name,(lam,R,c,ρ) in regimes.items():
        i=(1+lam)/2*log_interval(1+lam)[0]+(1-lam)/2*log_interval(1-lam)[0]
        assert i>ρ*U2 and ρ>(F(3,5) if name=='uncond' else F(1,2))
        sample=[F(-1),F(2)]  # P(z) = z^9(2z−1), so Q=P/z
        ratecap=F('.007930') if name=='uncond' else F('.000996')
        base=F('.585') if name=='uncond' else F('.465')
        assert ratecap<base**9
        max_certificate(sample,9,lam,R,ratecap)
        print(name,'exception exponent above',ρ,'bits; repeat-block minor base',base)
    v=json.loads((here/'witnesses.json').read_text(),parse_float=F)
    f10={}; out={}
    for name,wits in v.items():
        out[name]={}
        for kk,(_float,M,_local,a,j0) in sorted(wits.items(),key=lambda e:int(e[0])):
            k=int(kk)
            a=explicit(k,j0,a[:-1]); cap=M*F(100001,100000)+F(1,10**14)
            val,T,n=row(name,k,a,j0,cap)
            out[name][k]=val
            print(name,k,'odd percent ≤',cdec(100*val,7),'M ≤',cdec(cap,13),'local ≤',cdec(T,13),'nodes',n)
            if k==10: f10[name]=val
    for name,cap in [('uncond','.9032'),('grh_prefix','.1656'),('grh_window','.1954')]:
        assert 100*f10[name]<F(cap)
    a=explicit(10,8,['1.76328222','-6.41849401'])
    simple,_,n=row('uncond',10,a,8,F('.00240293'))
    assert 100*simple<F('.9916')
    print('Three-term unconditional percent ≤',cdec(100*simple,7),'nodes',n)
    expected={'uncond':((10,14,19),(11,15,19)), 'grh_prefix':((8,11,14),(9,12,15)), 'grh_window':((9,11,15),(9,12,15))}
    for name,tab in out.items():
        alln={k:(v+tab[k-1])/2 for k,v in tab.items() if k-1 in tab}
        times=[]
        for t in (tab,alln):
            thresholds=[min(k for k,v in t.items() if v<F(1,10**j)) for j in (2,3,4)]
            print(name,'first certified budgets among listed witnesses',thresholds,
                  [cdec(100*t[k],7) for k in thresholds]); times.append(tuple(thresholds))
        assert tuple(times)==expected[name]

if __name__=='__main__': main()
```

## Appendix B: `local_gram.py`

```python
#!/usr/bin/env python3
"""Exact local Gram matrix over odd squarefree q, using only integer arithmetic."""
from fractions import Fraction as F
from math import gcd
from functools import lru_cache

def primes_and_sf_odd(n):
    pp=[]
    for p in range(3,n+1,2):
        if all(p%d for d in pp if d*d<=p): pp.append(p)
    for q in range(3,n+1,2):
        ps=[p for p in pp if q%p==0]
        if all(q%(p*p) for p in ps): yield q,ps

def divisors_mobius(ps):
    ds=[(1,1)]
    for p in ps: ds += [(d*p,-m) for d,m in ds]
    return ds

@lru_cache(None)
def gram(n,K,j0=2):
    js=range(j0,K+1)
    M=[[F(0) for _ in js] for _ in js]
    for q,ps in primes_and_sf_odd(n):
        phi=q
        for p in ps: phi=phi//p*(p-1)
        orb=[1]; u=2%q
        while u!=1: orb.append(u); u=(2*u)%q
        T=len(orb)
        A=[0]*q; A[0]=1; law={}
        for j in range(1,K+1):
            B=[0]*q
            for u in orb:
                B[u:]=[a+b for a,b in zip(B[u:],A[:q-u])]
                B[:u]=[a+b for a,b in zip(B[:u],A[q-u:])]
            assert sum(B)==T**j
            A=B
            if j>=j0: law[j]=A
        block=[[0 for _ in js] for _ in js]
        fac=divisors_mobius(ps)
        for d,u in fac:
            sign=u*((-1)**len(ps))      # μ(q/d)
            proj={j:[sum(law[j][r::d]) for r in range(d)] for j in js}
            for i,j in enumerate(js):
                for l in range(i+1):
                    v=j0+l
                    block[i][l]+=sign*d*sum(a*b for a,b in zip(proj[j],proj[v]))
        for i,j in enumerate(js):
            for l in range(i+1):
                val=F(block[i][l],phi*phi*T**(j+j0+l))
                M[i][l]+=val
                if l!=i: M[l][i]+=val
    return M

if __name__=='__main__':
    g=gram(3,10,2)
    assert g==[[F(1,2)*(-F(1,2))**(i+j) for j in range(2,11)] for i in range(2,11)]
    g=gram(128,10,2)
    print('Local Gram diagonals q ≤ 128:',[float(g[i][i]) for i in range(9)])
```

## Appendix C: `moment-caps.json`

```json
{
  "2": "0.0554900000000", "3": "0.0135980000000", "4": "0.0039920000000",
  "5": "0.0019712870695", "6": "0.0004788575168", "7": "0.0001350735213",
  "8": "0.0000451381000", "9": "0.0000133520588", "10": "0.0000054676982",
  "11": "0.0000033588049", "12": "0.0000017704397", "13": "0.0000010415000",
  "14": "0.0000006711043", "15": "0.0000004663596", "16": "0.0000003451547",
  "17": "0.0000002716615", "18": "0.0000002213140", "19": "0.0000001871299",
  "20": "0.0000001632297", "21": "0.0000001461384", "22": "0.0000001337157",
  "23": "0.0000001245970", "24": "0.0000001178856", "25": "0.0000001129274",
  "26": "0.0000001091930", "27": "0.0000001063921", "28": "0.0000001043119",
  "29": "0.0000001027927", "30": "0.0000001017145"
}
```

## Appendix D: `witnesses.json`

```json
{
  "uncond": {
    "6": [
      11.325289669669857,
      0.03430668441655398,
      0.01622052025270578,
      [
        -0.03299653,
        0.16654701,
        -0.21049328,
        -1.5959935,
        2.6729363
      ],
      2
    ],
    "7": [
      6.044240206283669,
      0.01708240339257252,
      0.008812893334936804,
      [
        -0.00064186,
        -0.0351966,
        0.22347125,
        0.0,
        -2.54214457,
        3.35451178
      ],
      2
    ],
    "8": [
      3.242531746440547,
      0.009053233830130243,
      0.004088943237367539,
      [
        -0.00442725,
        0.00055511,
        -0.0,
        0.24672885,
        -0.0,
        -2.98257668,
        3.73971997
      ],
      2
    ],
    "9": [
      1.7065682380915292,
      0.004710135464423998,
      0.002054036095514863,
      [
        0.00308529,
        -0.01361661,
        -0.0,
        0.0,
        0.40952268,
        -0.0,
        -3.72373827,
        4.32474691
      ],
      2
    ],
    "10": [
      0.9031342764770679,
      0.0024758153688221127,
      0.0010672513245861956,
      [
        2.37e-06,
        0.0058143,
        -0.02488908,
        0.0,
        0.0,
        0.59351297,
        -0.0,
        -4.49783937,
        4.92339881
      ],
      2
    ],
    "11": [
      0.49920863997392595,
      0.0013277387260013168,
      0.0007019814984447887,
      [
        0.00063923,
        0.0,
        -0.0,
        -0.02224482,
        0.0,
        0.0,
        0.75069665,
        -0.0,
        -5.18397113,
        5.45488007
      ],
      2
    ],
    "12": [
      0.2804494831468166,
      0.0007127987906777379,
      0.0004957860729486974,
      [
        0.00037845,
        -0.0,
        0.0,
        -0.0,
        -0.03066959,
        -0.0,
        -0.0,
        0.94936059,
        -0.0,
        -5.95936649,
        6.04029704
      ],
      2
    ],
    "13": [
      0.15894363617393328,
      0.0003967308954343882,
      0.0003025912813236962,
      [
        0.00052145,
        -0.0,
        0.0,
        0.0,
        -0.01832776,
        0.0,
        -0.0,
        0.02014015,
        0.98244663,
        0.0,
        -6.35813113,
        6.37335066
      ],
      2
    ],
    "14": [
      0.09137563605497616,
      0.00023524232363600415,
      0.00015005452305847392,
      [
        -0.00021448,
        0.00152677,
        -0.0,
        0.0,
        -0.0,
        -0.03913127,
        -0.00725823,
        -0.0,
        0.57926119,
        -0.0,
        0.0,
        -5.50307782,
        5.96889384
      ],
      2
    ],
    "15": [
      0.05363260631072631,
      0.00013138363963125196,
      0.00010961703430630364,
      [
        0.00059661,
        0.0,
        0.0,
        0.0,
        0.0,
        -0.00039456,
        -0.04130944,
        0.0,
        -0.0,
        0.63166055,
        0.0,
        -0.0,
        -5.8526481,
        6.26209494
      ],
      2
    ],
    "16": [
      0.03210979006981867,
      7.5089609710847e-05,
      7.715980611683417e-05,
      [
        0.0006921,
        0.0,
        0.0,
        0.0,
        0.0,
        0.0,
        -0.02115654,
        -0.0,
        0.0,
        0.00421692,
        0.60803692,
        0.0,
        -0.0,
        -5.96815251,
        6.37636311
      ],
      2
    ],
    "17": [
      0.019530772350253984,
      4.686765686519948e-05,
      4.302599124899062e-05,
      [
        0.00047818,
        0.00028076,
        -0.0,
        -0.0,
        -0.0,
        -0.0,
        0.0,
        -0.03802761,
        -0.0,
        0.0,
        0.41143285,
        0.0,
        0.0,
        -0.38262915,
        -4.58065537,
        5.58912034
      ],
      2
    ],
    "18": [
      0.011715984152924935,
      2.9462236169039115e-05,
      2.142130201671397e-05,
      [
        0.00032802,
        -0.0,
        -0.0,
        -0.0,
        -0.0,
        0.00580086,
        -0.0,
        -0.0,
        -0.08646756,
        0.0,
        0.0,
        0.73956106,
        0.0,
        0.0,
        -3.26935628,
        -0.0,
        3.6101339
      ],
      2
    ],
    "19": [
      0.007107397022286374,
      1.7178103942116555e-05,
      1.5250184279284521e-05,
      [
        0.00027707,
        0.0,
        -0.0,
        0.0,
        0.0,
        0.00374829,
        0.0,
        0.0,
        -0.04204538,
        0.0,
        0.0,
        0.0,
        0.65082505,
        0.0,
        -0.0,
        -3.21469078,
        -0.0,
        3.60188575
      ],
      2
    ],
    "20": [
      0.004441824525572083,
      1.0575090704920638e-05,
      1.0051173532880573e-05,
      [
        0.00019736,
        0.0,
        -0.0,
        0.0,
        -0.0,
        0.00243199,
        -0.0,
        0.0,
        -0.00024519,
        -0.06062215,
        -0.0,
        -0.0,
        0.4321426,
        0.0,
        0.0,
        0.0,
        -2.77120671,
        0.0,
        3.3973021
      ],
      2
    ],
    "21": [
      0.002817252693545839,
      6.334892928129197e-06,
      7.584918632673349e-06,
      [
        0.00018339,
        -0.0,
        0.0,
        -0.0,
        -0.0,
        0.00105857,
        -0.0,
        -0.0,
        -0.0,
        -0.02630206,
        0.0,
        0.0,
        0.0,
        0.35731679,
        -0.0,
        -0.0,
        -0.0,
        -2.68679401,
        0.0,
        3.35453732
      ],
      2
    ]
  },
  "grh_prefix": {
    "6": [
      4.561450825109995,
      0.012102792267251992,
      0.008007663662384328,
      [
        -0.01771715,
        0.12181246,
        -0.25450933,
        -0.94926357,
        2.09967759
      ],
      2
    ],
    "7": [
      1.980850852909725,
      0.0047949345534324785,
      0.0044458464690786915,
      [
        -0.00291746,
        -0.0,
        0.0902637,
        0.0,
        -1.70828963,
        2.62094339
      ],
      2
    ],
    "8": [
      0.859287809175536,
      0.0022070139115361554,
      0.0014119717419169375,
      [
        -0.0079267,
        0.02383771,
        -0.0,
        0.03931753,
        0.0,
        -1.73623343,
        2.68100489
      ],
      2
    ],
    "9": [
      0.37523805764446205,
      0.0009153668252673855,
      0.0007573178462203765,
      [
        0.00113968,
        -0.01128983,
        0.02259064,
        -0.0,
        0.13090933,
        0.0,
        -2.22105928,
        3.07770946
      ],
      2
    ],
    "10": [
      0.16552982867703234,
      0.00039035526555781115,
      0.00037478074479116034,
      [
        -0.0003108,
        -0.0,
        -0.00128299,
        -0.0,
        -0.0,
        0.24293403,
        -0.0,
        -2.68916879,
        3.44782855
      ],
      2
    ],
    "11": [
      0.07862985315154579,
      0.00018768808463945683,
      0.00016990753252630708,
      [
        0.00159842,
        -0.00459664,
        -0.0,
        -0.0,
        0.0,
        0.11833392,
        0.0,
        -0.0,
        -2.45645287,
        3.34111717
      ],
      2
    ],
    "12": [
      0.038771209240136266,
      8.674289999993951e-05,
      0.00010270204031100099,
      [
        0.00046,
        -0.0,
        -0.00409235,
        -0.0,
        0.0,
        0.02200031,
        0.09567261,
        -0.0,
        0.0,
        -2.56299953,
        3.44895896
      ],
      2
    ],
    "13": [
      0.019146004989210593,
      4.172059634237201e-05,
      5.434354931405928e-05,
      [
        0.00083531,
        -0.00054464,
        -0.00302446,
        0.0,
        0.0,
        0.0,
        0.06748231,
        0.01644026,
        0.0,
        -0.0,
        -2.50514168,
        3.4239529
      ],
      2
    ],
    "14": [
      0.009625434958515144,
      2.220170034932872e-05,
      2.3277279412747663e-05,
      [
        0.00051435,
        -0.0,
        -0.00097733,
        -0.0,
        -0.00540493,
        0.0,
        0.0,
        0.12430967,
        0.0,
        0.0,
        -0.75716585,
        -1.05908978,
        2.69781387
      ],
      2
    ],
    "15": [
      0.00479375943111711,
      1.1243058188054793e-05,
      1.0979226842652661e-05,
      [
        0.00033026,
        0.0,
        0.0,
        -0.0,
        -0.00222969,
        -0.00455074,
        -0.0,
        -0.0,
        0.16133236,
        0.0,
        0.0,
        -1.34290395,
        0.0,
        2.18802176
      ],
      2
    ],
    "16": [
      0.0024868726357517015,
      5.464991978398666e-06,
      6.9036154318288734e-06,
      [
        0.00026926,
        0.0,
        -0.0,
        -0.0,
        -0.00019156,
        -0.00531092,
        0.0,
        0.0,
        0.04662741,
        0.08008362,
        -0.0,
        0.0,
        -1.28197674,
        0.0,
        2.16049893
      ],
      2
    ],
    "17": [
      0.0013372894344514607,
      2.7247143492627215e-06,
      4.415790010441718e-06,
      [
        0.00019759,
        0.0,
        -0.0,
        -0.0,
        -0.00057731,
        -0.00222633,
        -0.0,
        -0.0,
        -0.0,
        0.08242317,
        0.0,
        0.0,
        0.0,
        -1.19216109,
        0.0,
        2.11234397
      ],
      2
    ],
    "18": [
      0.000754281304667103,
      1.4903515704890915e-06,
      2.6434568909200123e-06,
      [
        0.00014688,
        0.0,
        -0.0,
        -0.0,
        -0.0,
        -0.00266885,
        0.0,
        -0.0,
        -0.0,
        0.05212811,
        0.0,
        0.0,
        0.0,
        -0.16780567,
        -0.81330609,
        0.0,
        1.93150562
      ],
      2
    ],
    "19": [
      0.0004232787330055405,
      8.540903519768132e-07,
      1.4250506876338569e-06,
      [
        0.00010602,
        -0.0,
        0.0,
        0.0,
        -0.0,
        -0.00153525,
        -0.0,
        0.0,
        -0.0,
        -0.0,
        0.06249376,
        -0.0,
        0.0,
        -0.0,
        -0.67232874,
        -0.0,
        -0.0,
        1.61126421
      ],
      2
    ],
    "20": [
      0.00024880762257491266,
      4.474702947532205e-07,
      1.0170591724399077e-06,
      [
        7.994e-05,
        0.0,
        0.0,
        0.0,
        0.0,
        -0.00117057,
        -0.0,
        0.0,
        -0.0,
        -0.0,
        0.03502143,
        -0.0,
        -0.0,
        0.0,
        0.0,
        -0.60192685,
        0.0,
        -0.0,
        1.56799605
      ],
      2
    ],
    "21": [
      0.0001511818173787011,
      2.863718093872649e-07,
      5.70395759396965e-07,
      [
        6.558e-05,
        -0.0,
        -0.0,
        0.0,
        0.0,
        -0.00079932,
        -0.00044236,
        0.0,
        0.0,
        -0.0,
        0.02794417,
        -0.0,
        -0.0,
        -0.0,
        -0.0,
        -0.36856585,
        -0.0,
        -0.0,
        -0.0,
        1.34179778
      ],
      2
    ]
  },
  "grh_window": {
    "6": [
      5.40841703694302,
      0.011882049291047931,
      0.008816574118836658,
      [
        -0.01689162,
        0.10858694,
        -0.18842073,
        -1.06955169,
        2.1662771
      ],
      2
    ],
    "7": [
      2.3374413924206334,
      0.004727089694764381,
      0.004694598670356085,
      [
        -7.495e-05,
        -0.0169182,
        0.123943,
        0.0,
        -1.77452368,
        2.66757383
      ],
      2
    ],
    "8": [
      1.02505240687742,
      0.0021145436084390834,
      0.001750493036653372,
      [
        -0.00441752,
        0.01050063,
        0.0,
        0.09427226,
        0.0,
        -1.91017732,
        2.80982195
      ],
      2
    ],
    "9": [
      0.44450590852376326,
      0.0008730801482930219,
      0.000911469652023091,
      [
        0.0009794,
        -0.00538164,
        0.00162541,
        0.0,
        0.20775008,
        -0.0,
        -2.44130374,
        3.23633049
      ],
      2
    ],
    "10": [
      0.1953499517823301,
      0.0003773419869384687,
      0.0004215412608088889,
      [
        0.00024248,
        0.0,
        -0.00529931,
        0.0,
        0.0,
        0.28314981,
        -0.0,
        -2.83130903,
        3.55321605
      ],
      2
    ],
    "11": [
      0.09289492787589024,
      0.0001774739426425388,
      0.00020749408134541826,
      [
        0.00132341,
        -0.00374773,
        0.0,
        -0.0,
        -0.0,
        0.05857472,
        0.16394898,
        -0.0,
        -2.78634439,
        3.56624501
      ],
      2
    ],
    "12": [
      0.04539856562526801,
      8.401488540328964e-05,
      0.0001122512692476671,
      [
        0.00052364,
        0.0,
        -0.00379252,
        0.0,
        0.0,
        0.0,
        0.14362363,
        0.0,
        0.0,
        -2.68527897,
        3.54492422
      ],
      2
    ],
    "13": [
      0.022268648839484522,
      3.86357306466143e-05,
      6.548866498055912e-05,
      [
        0.00118206,
        -0.0021936,
        -0.00022131,
        0.0,
        -0.0,
        0.0,
        -0.0,
        0.15487415,
        0.0,
        0.0,
        -2.82499208,
        3.67135078
      ],
      2
    ],
    "14": [
      0.011290778135253256,
      2.0431046738612805e-05,
      2.9766170732998183e-05,
      [
        0.00054716,
        0.0,
        -0.00109543,
        -0.0,
        -0.00468949,
        -0.0,
        0.0,
        0.10938576,
        0.0,
        -0.0,
        -0.36262769,
        -1.88736121,
        3.1458409
      ],
      2
    ],
    "15": [
      0.005663189295174419,
      1.1054121673810715e-05,
      1.1644825092272334e-05,
      [
        0.00023021,
        0.00012835,
        0.0,
        0.0,
        0.0,
        -0.01018511,
        0.0,
        -0.0,
        0.17522684,
        -0.0,
        -0.0,
        -1.37727277,
        0.0,
        2.21187248
      ],
      2
    ],
    "16": [
      0.0029000916578002817,
      5.1985066304398566e-06,
      7.84383566966699e-06,
      [
        0.00025083,
        0.0,
        0.0,
        0.0,
        0.0,
        -0.00428544,
        -0.0,
        -0.0,
        0.0,
        0.16697716,
        -0.0,
        -0.0,
        -1.39452598,
        -0.0,
        2.23158343
      ],
      2
    ],
    "17": [
      0.0015492300088020936,
      2.7074227762688586e-06,
      4.473329403687087e-06,
      [
        0.00018872,
        -0.0,
        0.0,
        0.0,
        0.0,
        -0.00330436,
        0.0,
        0.0,
        -0.0,
        0.08485047,
        0.0,
        -0.0,
        -0.0,
        -1.20076858,
        -0.0,
        2.11903375
      ],
      2
    ],
    "18": [
      0.0008656713053082371,
      1.391254747518529e-06,
      2.994381170011568e-06,
      [
        0.0001413,
        0.0,
        0.0,
        -0.0,
        -0.0,
        -0.00245757,
        0.0,
        0.0,
        -0.0,
        0.04247294,
        0.00884692,
        -0.0,
        0.0,
        -0.0,
        -1.10225029,
        -0.0,
        2.0532467
      ],
      2
    ],
    "19": [
      0.0004891530068225161,
      8.353726227721714e-07,
      1.4915874207258703e-06,
      [
        9.493e-05,
        -0.0,
        0.0,
        -0.0,
        -0.0,
        -0.0,
        -0.00298255,
        -0.0,
        0.0,
        -0.0,
        0.06921832,
        0.0,
        0.0,
        -0.0,
        -0.69103467,
        -0.0,
        -0.0,
        1.62470397
      ],
      2
    ],
    "20": [
      0.0002837094949525146,
      4.385736695518324e-07,
      1.0521081635797768e-06,
      [
        7.157e-05,
        0.0,
        -0.0,
        -0.0,
        -0.0,
        -6.733e-05,
        -0.00207942,
        0.0,
        0.0,
        0.0,
        0.03884521,
        -0.0,
        0.0,
        0.0,
        0.0,
        -0.6153859,
        0.0,
        0.0,
        1.57861587
      ],
      2
    ],
    "21": [
      0.000172593885890482,
      2.620504023641536e-07,
      6.593967001528004e-07,
      [
        5.333e-05,
        -0.0,
        0.0,
        -0.0,
        -0.0,
        -3.266e-05,
        -0.00127264,
        -0.0,
        -0.0,
        -0.0,
        -0.0,
        0.05015983,
        0.0,
        0.0,
        0.0,
        -0.42877188,
        0.0,
        0.0,
        0.0,
        1.37986402
      ],
      2
    ]
  }
}
```

## Appendix E: `certified-results.txt`

```text
uncond exception exponent above 6001/10000 bits; repeat-block minor base 117/200
grh_prefix exception exponent above 10001/20000 bits; repeat-block minor base 93/200
grh_window exception exponent above 10001/20000 bits; repeat-block minor base 93/200
uncond 6 odd percent ≤ 11.3253774 M ≤ 0.0343070274835 local ≤ 0.0162205202528 nodes 30
uncond 7 odd percent ≤ 6.0442893 M ≤ 0.0170825742167 local ≤ 0.0088128933350 nodes 26
uncond 8 odd percent ≤ 3.2425593 M ≤ 0.0090533243625 local ≤ 0.0040889432374 nodes 24
uncond 9 odd percent ≤ 1.7065831 M ≤ 0.0047101825658 local ≤ 0.0020540360956 nodes 22
uncond 10 odd percent ≤ 0.9031422 M ≤ 0.0024758401270 local ≤ 0.0010672513246 nodes 18
uncond 11 odd percent ≤ 0.4992130 M ≤ 0.0013277520034 local ≤ 0.0007019814985 nodes 22
uncond 12 odd percent ≤ 0.2804518 M ≤ 0.0007128059187 local ≤ 0.0004957860730 nodes 20
uncond 13 odd percent ≤ 0.1589450 M ≤ 0.0003967348628 local ≤ 0.0003025912814 nodes 20
uncond 14 odd percent ≤ 0.0913764 M ≤ 0.0002352446761 local ≤ 0.0001500545231 nodes 22
uncond 15 odd percent ≤ 0.0536331 M ≤ 0.0001313849535 local ≤ 0.0001096170344 nodes 22
uncond 16 odd percent ≤ 0.0321101 M ≤ 0.0000750903607 local ≤ 0.0000771598062 nodes 26
uncond 17 odd percent ≤ 0.0195310 M ≤ 0.0000468681256 local ≤ 0.0000430259913 nodes 28
uncond 18 odd percent ≤ 0.0117161 M ≤ 0.0000294625309 local ≤ 0.0000214213021 nodes 26
uncond 19 odd percent ≤ 0.0071075 M ≤ 0.0000171782758 local ≤ 0.0000152501843 nodes 28
uncond 20 odd percent ≤ 0.0044419 M ≤ 0.0000105751965 local ≤ 0.0000100511736 nodes 26
uncond 21 odd percent ≤ 0.0028173 M ≤ 0.0000063349563 local ≤ 0.0000075849187 nodes 22
grh_prefix 6 odd percent ≤ 4.5614871 M ≤ 0.0121029132952 local ≤ 0.0080076636624 nodes 26
grh_prefix 7 odd percent ≤ 1.9808660 M ≤ 0.0047949825028 local ≤ 0.0044458464691 nodes 22
grh_prefix 8 odd percent ≤ 0.8592950 M ≤ 0.0022070359817 local ≤ 0.0014119717420 nodes 24
grh_prefix 9 odd percent ≤ 0.3752411 M ≤ 0.0009153759790 local ≤ 0.0007573178463 nodes 20
grh_prefix 10 odd percent ≤ 0.1655312 M ≤ 0.0003903591692 local ≤ 0.0003747807448 nodes 16
grh_prefix 11 odd percent ≤ 0.0786305 M ≤ 0.0001876899616 local ≤ 0.0001699075326 nodes 20
grh_prefix 12 odd percent ≤ 0.0387715 M ≤ 0.0000867437675 local ≤ 0.0001027020404 nodes 18
grh_prefix 13 odd percent ≤ 0.0191462 M ≤ 0.0000417210136 local ≤ 0.0000543435494 nodes 24
grh_prefix 14 odd percent ≤ 0.0096256 M ≤ 0.0000222019224 local ≤ 0.0000232772795 nodes 24
grh_prefix 15 odd percent ≤ 0.0047938 M ≤ 0.0000112431707 local ≤ 0.0000109792269 nodes 26
grh_prefix 16 odd percent ≤ 0.0024869 M ≤ 0.0000054650467 local ≤ 0.0000069036155 nodes 26
grh_prefix 17 odd percent ≤ 0.0013373 M ≤ 0.0000027247417 local ≤ 0.0000044157901 nodes 26
grh_prefix 18 odd percent ≤ 0.0007543 M ≤ 0.0000014903665 local ≤ 0.0000026434569 nodes 24
grh_prefix 19 odd percent ≤ 0.0004233 M ≤ 0.0000008540990 local ≤ 0.0000014250507 nodes 26
grh_prefix 20 odd percent ≤ 0.0002489 M ≤ 0.0000004474748 local ≤ 0.0000010170592 nodes 26
grh_prefix 21 odd percent ≤ 0.0001512 M ≤ 0.0000002863747 local ≤ 0.0000005703958 nodes 20
grh_window 6 odd percent ≤ 5.4084604 M ≤ 0.0118821681116 local ≤ 0.0088165741189 nodes 26
grh_window 7 odd percent ≤ 2.3374598 M ≤ 0.0047271369657 local ≤ 0.0046945986704 nodes 22
grh_window 8 odd percent ≤ 1.0250609 M ≤ 0.0021145647539 local ≤ 0.0017504930367 nodes 24
grh_window 9 odd percent ≤ 0.4445095 M ≤ 0.0008730888792 local ≤ 0.0009114696521 nodes 18
grh_window 10 odd percent ≤ 0.1953515 M ≤ 0.0003773457604 local ≤ 0.0004215412609 nodes 16
grh_window 11 odd percent ≤ 0.0928957 M ≤ 0.0001774757174 local ≤ 0.0002074940814 nodes 20
grh_window 12 odd percent ≤ 0.0453990 M ≤ 0.0000840157256 local ≤ 0.0001122512693 nodes 20
grh_window 13 odd percent ≤ 0.0222689 M ≤ 0.0000386361171 local ≤ 0.0000654886650 nodes 24
grh_window 14 odd percent ≤ 0.0112909 M ≤ 0.0000204312511 local ≤ 0.0000297661708 nodes 24
grh_window 15 odd percent ≤ 0.0056633 M ≤ 0.0000110542323 local ≤ 0.0000116448251 nodes 22
grh_window 16 odd percent ≤ 0.0029002 M ≤ 0.0000051985587 local ≤ 0.0000078438357 nodes 24
grh_window 17 odd percent ≤ 0.0015493 M ≤ 0.0000027074499 local ≤ 0.0000044733295 nodes 26
grh_window 18 odd percent ≤ 0.0008657 M ≤ 0.0000013912687 local ≤ 0.0000029943812 nodes 24
grh_window 19 odd percent ≤ 0.0004892 M ≤ 0.0000008353810 local ≤ 0.0000014915875 nodes 26
grh_window 20 odd percent ≤ 0.0002838 M ≤ 0.0000004385781 local ≤ 0.0000010521082 nodes 26
grh_window 21 odd percent ≤ 0.0001726 M ≤ 0.0000002620531 local ≤ 0.0000006593968 nodes 20
Three-term unconditional percent ≤ 0.9915758 nodes 14
uncond first certified budgets among listed witnesses [10, 14, 19] ['0.9031422', '0.0913764', '0.0071075']
uncond first certified budgets among listed witnesses [11, 15, 19] ['0.7011776', '0.0725048', '0.0094118']
grh_prefix first certified budgets among listed witnesses [8, 11, 14] ['0.8592950', '0.0786305', '0.0096256']
grh_prefix first certified budgets among listed witnesses [9, 12, 15] ['0.6172680', '0.0587010', '0.0072097']
grh_window first certified budgets among listed witnesses [9, 11, 15] ['0.4445095', '0.0928957', '0.0056633']
grh_window first certified budgets among listed witnesses [9, 12, 15] ['0.7347852', '0.0691473', '0.0084771']
```

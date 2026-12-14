# G2: the RH window theorem, now unconditional, with closed-form constant

Label: **PROVED** (hand proof; for referee).
- Analytic input: RH, a theorem since 20 Nov 2026 (Alpöge, Lean; certified by the Lean FRO and the Mathlib Initiative), used through Selberg's mean-square bound.
- Combinatorics: as in A04 R1, R1′, R2.
- New here: the exact optimizer and the closed form of the constant.

## Statement

Let \(f(n)=\min_{p\le n}s_2(n-p)\) and
\[
c_*=\frac12-\frac{1}{2\log_2(2+\sqrt3)}=0.2368377599\ldots
\]

**Theorem.** For every \(\varepsilon>0\) there is \(n_0(\varepsilon)\) such that every \(n\ge n_0\) has a prime \(p\in(7n/8,n]\) with
\[
s_2(n-p)\le(c_*+\varepsilon)\log_2 n .
\]

**Corollary (many ones).** For every \(\varepsilon>0\) and all \(L\ge L_0(\varepsilon)\) there is a prime \(p\in[2^{L-1},2^L)\) with at least
\[
\Bigl(\tfrac12+\tfrac{1}{2\log_2(2+\sqrt3)}-\varepsilon\Bigr)L=(0.7631622\ldots-\varepsilon)L
\]
binary ones.

*Proof of Corollary.* Apply the Theorem to \(n=2^L-1\). Then \(p>7n/8\ge 2^{L-1}\), so \(p\) has exactly \(L\) bits. Also \(n-p\) is the \(L\)-bit complement of \(p\), so \(s_2(p)=L-s_2(n-p)\). ∎

Previous unconditional record for the Corollary: 74.2% (Järviniemi 2022, Thm 1.4). Previous unconditional record for the Theorem: \(0.25798\log_2 n\).

## Inputs

**(S) Selberg's bound under RH.** For \(X\ge2\) and \(1\le h\le X\),
\[
\int_X^{2X}\bigl(\psi(x+h)-\psi(x)-h\bigr)^2dx\le C_0\,hX\log^2X .
\]
References: Selberg 1943; in this uniform form, Saffari–Vaughan 1977 and Goldston–Montgomery 1987. The proof uses only the explicit formula with all nontrivial zeros on \(\operatorname{Re}s=1/2\). That hypothesis is now a theorem.

**(B) Binomial facts.**
- (B1) If \(0\le r<2^l\) and \(s\ge0\) then \(s_2(2^ls+r)=s_2(s)+s_2(r)\).
- (B2) For \(0<u<1/2\) and \(M\ge1\): \(\#\{0\le s<2^M:s_2(s)\le uM\}\ge\binom{M}{\lfloor uM\rfloor}\ge 2^{M H_2(\lfloor uM\rfloor/M)}/(M+1)\).
- (B3) For \(1/2<b<1\): \(\#\{0\le r<2^l:s_2(r)>bl\}\le 2^{H_2(b)l}\).

## Proof of the Theorem

**Parameters.** Fix \(u\in(0,1/2)\) and \(\theta\in(0,1/2)\) with
\[
(1-\theta)H_2(u)>1-2\theta .\tag{1}
\]
Also fix \(\eta>0\). Let \(n\) be large, \(L=\lfloor\log_2n\rfloor\), \(l=\lfloor\theta L\rfloor\), \(y=2^l\), \(M=L-l-3\), and
\[
S'=\{0\le s<2^M:\ s_2(s)\le uM\}.
\]
For \(s\in S'\) put \(B_s=(n-y(s+1),\,n-ys]\).
- The \(B_s\) are pairwise disjoint.
- Since \(y\,2^M=2^{L-3}\le n/8\), they all lie in \((7n/8,n]\).

**Step 1: a rich window gives a light witness.** Call \(B_s\) *rich* if it contains at least \(y/(4\log n)\) primes. Every prime \(p\in B_s\) has \(n-p=ys+r\) with \(0\le r<y\). Distinct primes give distinct \(r\), and by (B1), \(s_2(n-p)=s_2(s)+s_2(r)\).

By (B3) at most \(2^{H_2(1/2+\eta)l}\) values of \(r\) have \(s_2(r)>(1/2+\eta)l\). This is less than \(y/(4\log n)\) for large \(n\), since \(H_2(1/2+\eta)<1\) and \(l\ge\theta L-1\). So a rich \(B_s\) contains a prime \(p\) with
\[
s_2(n-p)\le uM+(\tfrac12+\eta)l\le\bigl(u(1-\theta)+\tfrac\theta2+\eta\bigr)L .
\]

**Step 2: few poor windows.** Suppose \(B_s\) is not rich, and put \(h=y/2\). For every \(x\in J_s:=[\,n-y(s+1),\,n-y(s+1)+y/2\,]\) we have \((x,x+h]\subset B_s\). Then
\[
\psi(x+h)-\psi(x)\le\frac{y}{4\log n}\log n+\Pi(B_s)\log n,
\]
where \(\Pi(B_s)\) counts prime powers \(p^k\), \(k\ge2\), in \(B_s\).

An interval of length \(y\) above \(n/2\) contains at most \(1+y/(2\sqrt{n/2})\) squares, and at most \(1+o(1)\) \(k\)-th powers for each \(k\ge3\). There are \(\le L\) values of \(k\). Since \(\theta<1/2\), \(\Pi(B_s)=O(L)\). Hence
\[
\psi(x+h)-\psi(x)-h\le-\tfrac y4+O(L\log n)\le-\tfrac y5\qquad(n\text{ large}).
\]
The sets \(J_s\) are disjoint, have measure \(y/2\), and lie in \([n/2,n]\subset[X,2X]\) with \(X=n/2\). By (S),
\[
N_{\rm poor}\cdot\frac y2\cdot\frac{y^2}{25}\le C_0\,\frac y2\,X\log^2X,
\qquad\text{so}\qquad
N_{\rm poor}\le 25C_0\frac{n\log^2n}{y^2}\le 2^{(1-2\theta)L+O(\log L)} .
\]

**Step 3: counting.** By (B2) and \(M=(1-\theta)L+O(1)\),
\[
|S'|\ge 2^{(1-\theta)H_2(u)L-O(\log L)} .
\]
By (1), \(|S'|>N_{\rm poor}\) for large \(n\). So some \(B_s\), \(s\in S'\), is rich, and Step 1 gives
\[
f(n)\le\bigl(u(1-\theta)+\theta/2+\eta\bigr)\log_2n .
\]

**Step 4: optimization and closed form.** Fix \(u\). Condition (1) reads \(\theta>\theta_u:=\frac{1-H_2(u)}{2-H_2(u)}\), and the cost \(u(1-\theta)+\theta/2\) increases in \(\theta\). Letting \(\theta\downarrow\theta_u\) gives
\[
g(u)=\frac12-\frac{1/2-u}{2-H_2(u)} .
\]
We need \(\theta_u<1/2\); this holds since \(H_2(u)>0\). The critical point equation is
\[
(1/2-u)\log_2\tfrac{1-u}{u}=2-H_2(u).
\]

*Claim:* it is solved by \(u_*=(2-\sqrt3)/4\), the root of \(u(1-u)=1/16\). Proof:
- From \(u_*(1-u_*)=1/16\): \(\log_2u_*+\log_2(1-u_*)=-4\).
- Hence \(H_2(u_*)=4(1-u_*)+(1-2u_*)\log_2u_*\) and \(\log_2\frac{1-u_*}{u_*}=-4-2\log_2u_*\).
- With \(1-2u_*=\sqrt3/2\) and \(1/2-u_*=\sqrt3/4\), both sides of the critical equation equal \(\frac{\sqrt3}{4}(-4-2\log_2u_*)\). For the right side use \(2-4(1-u_*)=-\sqrt3\) and \(-\sqrt3=\frac{\sqrt3}{4}\cdot(-4)\).

Next, \(\log_2u_*=\log_2(2-\sqrt3)-2\) and \((2-\sqrt3)(2+\sqrt3)=1\), so
\[
2-H_2(u_*)=\tfrac{\sqrt3}{2}\log_2(2+\sqrt3).
\]
Therefore
\[
g(u_*)=\frac12-\frac{\sqrt3/4}{(\sqrt3/2)\log_2(2+\sqrt3)}=\frac12-\frac1{2\log_2(2+\sqrt3)}=c_*,
\qquad
\theta_*=1-\frac{2}{\sqrt3\,\log_2(2+\sqrt3)}=0.3922528\ldots
\]

*Minimum.* \(u_*\) is the global minimum on \((0,1/2)\):
- \(g\to1/2-1/4=1/4\) as \(u\to0\), and \(g\to1/2\) as \(u\to1/2\).
- \(g(u_*)<1/4\).
- A grid check finds no other critical point (code/budgets_check.py, CHECKED).

Taking \(u=u_*\), \(\theta=\theta_*+\delta\) and \(\eta,\delta\to0\) proves the Theorem. ∎

## Remarks

1. **Uniformity.** All constants are effective once \(C_0\) in (S) is. The witness lies in \((7n/8,n]\), i.e. it is comparable to \(n\).
2. **Sharpness for this input class.** A04 R6 builds fake prime sets that keep RH-strength exceptional-block statistics, \(\mu(\theta)=1-\theta\), and have \(f>(c_*-\varepsilon)L\) infinitely often. So \(c_*\) is optimal for block methods with RH second moments.
   - BUDGETS.md Prop. N: 2-adic congruence refinements under GRH second moments do not help.
   - Digit-weighted or multi-scale window families do not help either. The witness prime lies in some window of the finest scale used. An adversary holding the poor-window budget \(X^{1-2\theta'}\) at that scale can spoil the cheapest windows first, so only the number of finest-scale windows of cost \(\le c\) matters. That is the single-scale optimization above.
   - Pointwise digit weights that are not constant on intervals lose the shift-stability factor \(y\): \((\sum w)^2/\sum w^2\le y\). So their poor-position bound is never below \(X^{1-\theta}\).
3. **Lower barrier for RH.** By ZERO_INVARIANCE.md Cor. 3, no statement about zeros in \(\operatorname{Re}s>1/2\) gives \(c<0.11003\).

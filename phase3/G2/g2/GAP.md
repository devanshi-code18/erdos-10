# G2: the precise remaining gap below c* = 0.23684 (and why no proved input closes it)

Labels: PROVED (deductions), CHECKED (numerics), HYPOTHESIS, DEAD END. Date 2026-12-13.

## 1. What beats \(c_*\): exact thresholds (PROVED deductions, CHECKED numerics)

Write \(\Delta_h(x)=\psi(x+h)-\psi(x)-h\) and \(h=X^\theta\). Each condition below yields \(f(n)\le c\log_2 n\) with \(c<c_*\), via the window method of THEOREM_RH.

**(G1) Exceptional count beyond RH.** The number of disjoint prime-poor windows of length \(X^\theta\) is at most \(X^{E(\theta)}\), with \(E(\theta)<1-2\theta\) at some \(\theta\in(0.30,0.45)\). BUDGETS §D gives the exact values needed for each target \(c\); for \(c=0.23\), \(E(0.39)\le0.193\) (RH gives 0.22).

**(G2) A fourth-moment bound.** Suppose
\[
\int_X^{2X}|\Delta_h(x)|^4dx\ll X^{1+o(1)}h^{a}\qquad(h=X^\theta,\ \theta\approx0.38).
\]
Markov's inequality gives \(\mu(\theta)\le1-(4-a)\theta\). This beats RH's \(1-\theta\) exactly when \(a<3\). Resulting \(c\) (code/budgets_check.py variant):

| \(a\) | 3.0 (RH-equivalent) | 2.9 | 2.8 | 2.5 | 2.2 | 2.0 (Gaussian) |
|---|---|---|---|---|---|---|
| \(c\) | 0.23684 | 0.22694 | 0.21781 | 0.19421 | 0.17501 | 0.16408 |

So **any** power saving below \(X h^3\) at \(\theta\approx0.38\) gives a new theorem. Higher moments: a Gaussian \(2k\)-th moment gives \(c=0.124\) for \(k=3\) and \(0.083\) for \(k=5\) (A04 table, re-checked).

**(G3) Digit large deviations in short blocks** (F2's lane). For many windows, a prime whose low part has weight \(\le(1/2-\varepsilon)\log_2y\).

## 2. Why nothing proved supplies (G1) or (G2)

1. **RH via the explicit formula: second moment only (PROVED within the method).** Let \(Z(x)=\sum_{|\gamma|\le X/h}c_\gamma x^{i\gamma}\) with \(|c_\gamma|\asymp h/\sqrt X\). A poor window forces \(|Z|\ge h/2\) at a point spaced \(h\) from the others. The Halász–Montgomery inequality with the Landau kernel \(\sum_\gamma e^{i\gamma v}\ll N(T)/(T|v|)+\log^2T\) gives \(R\ll\|c\|^2(N(T)\log R+R\log^2T)/V^2\). The diagonal term dominates, so \(R\ll X\log^3X/h^2\): exactly Selberg's count. Gafni–Tao (2505.24017, §3) state that \(\mu(\theta)\le1-\theta\) "appears to be the limit of what one can accomplish purely from the explicit formula".
2. **Additive energy of zeros does not help on the critical line (PROVED).** Gafni–Tao's fourth-moment route uses
   \[
   N^*(\sigma,T)=\#\{|\gamma_1+\gamma_2-\gamma_3-\gamma_4|\le1\},\qquad
   \mu_{4,\sigma}=(1-\theta)(1-\sigma)A^*(\sigma)+4\sigma-3 .
   \]
   Under RH only \(\sigma=1/2\) occurs. There \(N^*(1/2,T)\ge N(T)^4/(4T)\gg T^3\log^4T\). Proof by Cauchy–Schwarz: let \(r(m)=\#\{(\gamma_1,\gamma_2):\gamma_1+\gamma_2\in[m,m+1)\}\). Then \(\sum_m r(m)=N(T)^2\) over at most \(4T\) unit cells, and \(N^*\ge\sum_m r(m)^2\ge N(T)^4/(4T)\). So \(\mu_4=2-3\theta\), worse than \(1-\theta\) for \(\theta<1/2\). Getting \(a<3\) needs *cancellation* among near-coincident 4-tuples, not a count of them. Expanding the fourth moment, that is averaged 3- and 4-point Hardy–Littlewood with power-saving error over shifts \(\le h\) (Montgomery–Soundararajan). It is unknown, even under RH.
3. **No gap-moment input under RH.** Under RH the known bounds are \(\max d_n\ll\sqrt x\log x\) and \(\sum d_n^2\ll x\log^3x\) (Selberg). No nontrivial bound on \(\sum d_n^3\), or on the fourth moment of \(\Delta_h\), is known beyond \(\max\cdot\sum d_n^2\). That trivial combination gives \(a=1+1/\theta\approx3.56>3\).
4. **Unconditional sieve inputs are weaker than RH in this range (CHECKED).**

   | \(\theta\) | source | unconditional \(E\) | RH \(E\) |
   |---|---|---|---|
   | 0.45 | Järviniemi | 0.18 | 0.10 |
   | 0.5 | Järviniemi | 0.07 | 0 |
   | 0.5 | Heath-Brown | 0.10 | 0 |
   | any | Stadlmann | \(1.23-2\theta\) | \(1-2\theta\) |

   With RH, the Lindelöf-level large-values theory behind those sieves reproduces \(1-2\theta\): Yu 1996, \(\sum_{d_n\ge h}d_n\ll x^{1+\varepsilon}/h\) under LH. Gafni–Tao's LH bound is weaker still, \(\mu\le1-\theta/2\).
5. **Matomäki–Radziwiłł-type results (DEAD END for this purpose).** They give almost-all short-interval results for bounded multiplicative functions, with exceptional measure saving only powers of \(\log h\). For primes they give \(P_2\) (Teräväinen), not primes. Power-saving counts are what (G1) needs.
6. **Explicit formula with digit weights** (ROUTE3.md, CHECKED): no gain. **GRH mod \(2^j\)** (Prop. N, PROVED): neutral. **Soft or multi-scale windows** (adversary argument, THEOREM_RH Remark 2): no gain.

## 3. Statement of the gap

Bounded \(k\) is blocked by robustness (A10 Y1′) and zero-invariance (refereed SOUND). The growing-budget frontier is
\[
c_*=\tfrac12-\tfrac{1}{2\log_2(2+\sqrt3)}=0.2368378\ \ (\text{RH, now unconditional}).
\]
It can be lowered by exactly one of:
- (G1) prime-poor window counts below the Selberg exponent \(1-2\theta\) near \(\theta=0.39\);
- (G2) a fourth moment \(\int|\Delta_h|^4\ll Xh^{3-\delta}\) at \(h\approx X^{0.38}\), which is a consequence of averaged 4-tuple Hardy–Littlewood with power savings;
- (G3) digit large deviations of primes in short blocks.

None follows from RH, GRH (Dirichlet), LH or any proved zero-density, sieve or short-interval theorem known to me.

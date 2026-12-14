# G2: the explicit-formula route under RH (A04 route 3) — DEAD END below \(c_*\)

Labels: PROVED (reduction), CHECKED (numerics, one code), HEURISTIC (asymptotics).

## Setup

Take the weight \(g=\mathbf 1_{yS'}*\mathbf 1_{[0,y)}\) on shifts \(d=ys+r\), with \(S'\subset[0,2^M)\) a digit set of mean weight \(u\). The explicit formula under RH gives
\[
\sum_d g(d)\Lambda(n-d)=\sum_dg(d)-\sum_{|\gamma|\le T}n^{\rho-1}K(\rho)+O(\cdot),\qquad
K(\rho)=\sum_dg(d)(1-d/n)^{\rho-1},\qquad |n^{\rho-1}|=n^{-1/2}.
\]
- **Linear regime.** The phase \(\gamma\log(1-d/n)\) is linear up to \(O(1)\) only when \(\gamma d^2/n^2\le1\). With \(T\approx n\log^3n/y\) this needs \(d\le\sqrt{ny}/\log^2n\), i.e. \(M\le(1-\theta)L/2\).
- **Kernel.** In this regime \(K\approx\hat{\mathbf 1}_{S'}(\gamma y/2\pi n)\,\hat{\mathbf 1}_{[0,y)}(\gamma/2\pi n)\).
- **Success condition** (triangle inequality over zeros, \(\sum_\rho|K|\lesssim n\log^{O(1)}n\int_0^1|\hat{\mathbf 1}_{S'}|\)):
\[
M\,R(S')>(\tfrac12-\theta)L,\qquad R(S'):=1-\mathrm{diff}(S'),\quad
\mathrm{diff}(S')=\tfrac1M\log_2\Bigl(\sum_{a<2^M}|\hat{\mathbf 1}_{S'}(a/2^M)|/|S'|\Bigr).
\]
- **Nonlinear regime (HEURISTIC; referee B1).** A04 mellin_l1.py found numerically that the \(L^1\) norm of the Mellin kernel tracks Cauchy–Schwarz. That gives exactly the counting condition \(\tfrac12(1-\theta)H_2(u)>\tfrac12-\theta\) of THEOREM_RH.
- So in a hybrid, a linear-regime bit at weight \(u\) contributes \(R(u)\) and a counting bit contributes \(H_2(u)/2\). There are at most \((1-\theta)L/2\) linear bits. This cap is HEURISTIC: it rests on the nonlinear-regime numerics. The linear-range reduction \(d\le\sqrt{ny}/\log^2n\) itself is SOUND (referee B1).

## Facts

- (PROVED, A04 R5(b)) \(R(u)\le H_2(u)\) for every weight supported on weight-\(\le uM\) numbers.
- (HEURISTIC) A Fourier transform with square-root-generic coefficients has \(R=H_2(u)/2\). In that case the explicit-formula route equals the counting route exactly.
- (CHECKED: FFT, \(M=20,22,24\), code/diff_digitset.py, diff_small_u.py) For \(S'=\{s_2(s)\le uM\}\), \(R(u)\) is slightly below \(H_2/2\) for \(u\lesssim0.13\) and slightly above for larger \(u\). Values at \(M=24\):

| \(u\) | 0.042 | 0.083 | 0.125 | 0.167 | 0.25 |
|---|---|---|---|---|---|
| \(R(u)\) | 0.104 | 0.193 | 0.270 | 0.338 | 0.449 |
| \(H_2(u)/2\) | 0.125 | 0.207 | 0.272 | 0.325 | 0.406 |

- (CHECKED, code/hybrid_opt.py; referee B2) The hybrid optimum with these \(R\) values equals the control exactly, \(0.2368378\), and it uses no linear bits. The earlier printed 0.23696 vs 0.23685 was a grid artifact. So there is no gain (verdict SOUND).
- Marginal test: a linear bit pays only if \(R(u)-1.90\,u>H_2(u_*)/2-1.90\,u_*=0.050\). The observed maximum of \(R(u)-1.90u\) is 0.035.
- With pure linear-regime digit sets (no counting bits), the best is \(1/4\). Intervals give exactly \(R=2u\), which is the single-window \(1/4\) line.

## Conclusion

Under RH, the explicit-formula route with digit-set weights does not beat \(c_*=0.23684\). It would beat it only if low-weight binary sets had Fourier \(L^1\) norms markedly below the square-root-generic size at small weight: \(R(u)>1.9u+0.05\) for some \(u\le0.13\). The numerics show the opposite.

## Corollary (exceptional sets at growing budget; PROVED, from (S) in THEOREM_RH)

For every fixed \(c\in(0,1/2)\),
\[
\#\{n\le X: f(n)>c\log_2n\}\le X^{1-2c+o(1)}.
\]
For \(c>c_*\) the set is finite.

*Proof.* Take a single window \((n-y,n]\) with \(y=2^{\lfloor 2c(1-\delta)\log_2n\rfloor}\). If \(n\) fails, the window holds fewer than \(y^{1-c(\eta)}\) primes (pigeonhole as in Step 1). Then \([n-y,n-y/2]\) lies in the Selberg exceptional set \(E\), whose measure is \(\ll X\log^2X/y\). Distinct failing \(n\) give distinct integer points \(n-y\in E\), each with \([n-y,n-y/2]\subset E\). ∎

For comparison: A02's unconditional bound at budget \(k=c\log_2X\) is \(X^{1-c/(200\ln2)}\).

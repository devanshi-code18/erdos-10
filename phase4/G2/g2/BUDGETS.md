# G2: weakest-sufficient-hypothesis table and quantified budgets (Erdős #10)

Author G2, 2026-12-13. Labels: PROVED, CHECKED, HYPOTHESIS, DEAD END, CITED.

## Notation and status note

- \(f(n)=\min_{p\le n}s_2(n-p)\) and \(L=\log_2 n\).
- \(H_2\) is the binary entropy function.
- "Robust" means the statement survives deleting \((\log x)^{w(x)}\) primes, for some \(w\to\infty\). By A10 Y1(b) and A06 Thm D′, no robust input implies YES.
- **Status update (13 Dec 2026).** RH, and GRH for all Dirichlet L-functions, are theorems. The source is Alpöge's Lean proof of 20 Nov 2026, certified by the Lean FRO and the Mathlib Initiative; checks are at math.mit.edu/~drew/grh. Scope: Dirichlet L-functions only, not Hecke, Dedekind or automorphic. In this file "RH" and "GRH" are unconditional inputs.

## A. The table

| input (strength) | robust? | what it gives for Erdős #10 | label / source |
|---|---|---|---|
| prime in every binary cube \(n-\{2^a+2^b+2^c\}\) (H_odd, "ME") | no | YES with budget 4; equivalent to YES(4) via Lemma R | PROVED (A06 Thm A*). This is the problem itself. At \(n=2^L-1\) it says: an \(L\)-bit prime with at most 3 zero bits. |
| any statement about zeros of Dirichlet/Hecke/Artin \(L\)-functions in \(\operatorname{Re}s>\beta\), \(\beta>0\): GRH (now a theorem), zero-density in any aspect, zero-free regions, LI, pair correlation, Lindelöf, moments | yes, in the strongest form: zeros are identical after deletion | no bounded \(k\). If \(\beta\ge 1/2\) and \(c<0.11003\): cannot even give \(f\le c\log_2 n\) | PROVED (ZERO_INVARIANCE.md, Cor. 2, 3) |
| RH (theorem) | yes | \(f(n)\le(0.236838+o(1))L\), unconditional | PROVED (A04 R2 + RH theorem; re-derived below) |
| \(\Rightarrow\) primes with many ones | — | a prime with \(\ge 76.316\%\) ones in every dyadic range | PROVED (transfer, §B) |
| GRH mod \(2^j\) (theorem), class-averaged second moments | yes | nothing beyond 0.236838: forcing low bits by \(p\equiv a\bmod 2^j\) is exactly neutral | PROVED (Prop. N, §C) |
| GRH mod \(2^m-1\) | yes | no gain found: residues mod \(2^m-1\) are not binary-aligned, and the carry-correct padded lift costs \(j\) extra bits (A09 §5) | no gain found, not proved neutral (HEURISTIC) |
| GRH pointwise, least prime in an AP mod \(2^j\) is at most \((q\log q)^2\) | yes | \(1/4+o(1)\) (single window, abundance) | PROVED (standard) |
| Järviniemi Thm 3.2 (\(E(0.45)=0.18\), \(E(0.5)=0.07\)) | yes | 0.257976 (superseded by RH) | PROVED (A09) |
| Guth–Maynard: \(N(\sigma,T)\le T^{30(1-\sigma)/13}\); asymptotic in every interval of length \(x^{17/30}\) | yes | 0.2833 pointwise. The almost-all version gives no power-count exceptional set | CITED / CHECKED arithmetic |
| Chen–Gupta–Li: powerful moduli \(2^j\), \(h/\varphi(q)\ge x^{17/30+\varepsilon}\) | yes | 0.2833 | PROVED (A09 §2) |
| Montgomery-type short APs mod \(2^j\) (\(y\ge q x^{\varepsilon}\)) | yes | \(\varepsilon L\) for every \(\varepsilon\), i.e. \(o(L)\) | PROVED implication (A06 Prop E(2)) |
| Chowla for \(2^j\): least prime in every class at most \(q^{1+\varepsilon}\) | yes | \(o(L)\) | PROVED implication (A09 §3) |
| Cramér-type gaps in APs mod \(2^j\), CAP(c) | yes | \(c\log_2\log n+2\). This is optimal from CAP: A06 (g′) builds a deleted set satisfying CAP(c+ε) with \(f>c\log_2\log n\) | PROVED (A06 Prop E(1), (g′)) |
| EH / BV at any level, all moduli | yes | nothing for bounded \(k\). The relevant moduli \(2^j\), \(2^m-1\) give one modulus per dyadic range, so averaging is empty | DEAD END (A06 (c); A09 §2) |
| uniform Hardy–Littlewood, \(o(X)\) error | yes | density statements only: at budget \(\ge h_0\), failure density is decided by local data (F1). Not YES | DEAD END for YES (A06 (e)); F1 conditional density theorem |
| dispersion / bilinear (Type I/II) for \(n-2^a\) or the \(K\)-cube | n/a; information about the shift set | level of distribution capped at the cube size \(\asymp L^K\) (G1's Type I cap lemma). Sieve depth only, roughness \((\log n)^{O(K)}\). Type II parity-breaking needs \(\lvert A\rvert\ge X^{\theta}\) | DEAD END (A10 Y2: divisor data \(\le\sqrt n/3\) is matched by a prime-free set; G1) |
| sub-Korobov geometric-progression sums \(\sum_{a<H}e(t2^a/m)\) beyond \(\sqrt m\) (G3) | n/a | **sieve depth only**: equidistribution of \(K\)-sums mod \(m\) up to \(m\le L^{K-\varepsilon}\), hence a dimension-1 sieve gives roughness \((\log n)^{K/2-\varepsilon}\). Current proved roughness is \(\exp(c\sqrt{\log\log n})\) (orders) and \(c_B(\log\log n)^B\) (all primes). Not sufficient for bounded \(k\) | DEAD END for YES (A10 Y2, G1). See remark. |
| finite congruence result (K avoids all forbidden residues) | — | removes every local obstruction; necessary for any fixed budget; not sufficient | PROVED (report.md) |
| **minimal L² input for density at fixed \(k\)** (F1 T2): a \((\log X)^{1+}\) saving over Parseval for \(\int_{H(\eta)}|S-S_Q|^2\) on the binary level sets \(H(\eta)=\{|U|\ge\eta^{1/k}L\}\), \(\eta\ge(\log X)^{-1/2}/\omega\). Equivalently, Hardy–Littlewood averaged against the kernel \(\hat 1_{H(\eta)}\) | yes (averaged) | upper density of failures \(\le P(D_\infty=0)\) at fixed \(k\). A density statement, not YES | F1 Thm 2 (PROVED by F1). GRH status: see §F |
| exceptional set \(E_h(X)=O((\log X)^C)\) | no | YES with budget \(h+\lfloor C\rfloor+1\) | PROVED (block amplification) |
| exceptional set \(E_h(X)=X^{o(1)}\) for every \(h\) | yes | **not** sufficient | PROVED (A10 Y1(e)). This corrects the brief's "discard \(X^{o(1)}\)". |

*Remark on GP sums.* As stated pointwise for all \(t\), "sub-Korobov" fails at \(H\asymp\log m\). Take \(t=1\): \(2^a/m<2^{-(\log_2 m-H)}\) for \(a<H\), so there is no cancellation. Also take \(m\mid 2^k-1\) with \(k\asymp\log m\): the progression has period \(k\). A correct version is a moment (additive-energy) bound for \(\{2^a\bmod m:a<H\}\), restricted to \(m\) composed of primes with large order of 2. Either version controls only residues of the candidate set, which is A10 Y2/Y3 territory.

## B. Transfer lemma (PROVED)

If \(f(n)\le c\log_2 n+o(\log n)\) for all large \(n\), then for every large \(L\) there is a prime \(p\in[2^{L-1-o(L)},2^L)\) with at least \((1-c-o(1))L\) binary ones.

*Proof.* Put \(n=2^L-1\) and take \(p\le n\) with \(s_2(n-p)\le cL+o(L)\). The digits of \(n-p=(2^L-1)-p\) are the complements of the \(L\)-bit digits of \(p\), so \(L-s_2(p)=s_2(n-p)\), counting leading zeros of \(p\) as zeros. ∎

There is no converse. Järviniemi's 0.257976 corresponds to his Theorem 1.4 (74.2% ones). With RH, A04's 0.236838 gives 76.316%.

## C. RH bound and neutrality of the 2-adic refinement

**Window method (A04 R1, R1′, R2; re-checked).**
- Take \(l=\lfloor\theta L\rfloor\), \(y=2^l\), and blocks \(B_s=(n-ys-y,\,n-ys]\) for \(s\in S'=\{s<2^{(1-\theta)L-3}: s_2(s)\le c'(1-\theta)L\}\).
- If fewer than \(|S'|\) blocks are prime-poor (fewer than \(y/(8\log n)\) primes), then \(f(n)\le((1-\theta)c'+\theta/2+o(1))L\). The reason: a rich block contains a prime whose low \(l\) bits have weight at most \((1/2+\eta)l\), by the binomial tail.
- RH (Selberg / Saffari–Vaughan) gives \(\int_X^{2X}(\psi(x+h)-\psi(x)-h)^2dx\ll hX\log^2X\). This yields at most \(\ll n\log^2n/y^2\) poor blocks, so the condition is \((1-\theta)H_2(c')>1-2\theta\).
- Optimizing: \(c=\tfrac12-\tfrac{1/2-c'}{2-H_2(c')}\), minimal value \(0.2368378\) at \(c'=0.06699\), \(\theta=0.3922\). CHECKED (code/budgets_check.py; exact minimum 0.2368378 at c'=0.066987, theta=0.392253. A04 printed 0.236841, a 6th-digit rounding difference with no effect).

**Proposition N (2-adic congruence refinement is neutral; PROVED).** Use the same windows, but additionally restrict \(p\) to residue classes \(a\equiv n-t\pmod q\), where:
- \(q=2^j=X^{\kappa}\) with \(\kappa<\theta\);
- \(t\in T_\gamma=\{t<q: s_2(t)\le\gamma j\}\).

A rich pair \((B_s,a)\) has at least \((y/q)/(C\log n)\) primes in \(B_s\cap(a\bmod q)\). For \(p\) in it, \(n-p=ys+qr'+t\) with \(r'<y/q\), so by binary-disjointness
\[
s_2(n-p)=s_2(s)+s_2(r')+s_2(t),
\]
and the cost is \(u(1-\theta)L+(\tfrac12+\eta)(\theta-\kappa)L+\gamma\kappa L\), where \(u=c'\).

*GRH input.* The number of poor pairs \((B,a)\), over all windows and all reduced classes, is \(\ll X^{1-2\theta+2\kappa+o(1)}\). Proof:
- A poor pair forces \(|\psi(x+y/2;q,a)-\psi(x;q,a)-\tfrac{y/2}{\varphi(q)}|\ge y/(4\varphi(q))\) on a set of \(x\) of measure \(\ge y/2\).
- \(\sum_a\int|\Delta(x;q,a)|^2=\varphi(q)^{-1}\sum_\chi\int|\Delta_\chi|^2\ll yX\log^2(qX)\), by GRH for each \(L(s,\chi)\), \(\chi\bmod 2^j\) (Selberg's argument per character).
- Hence the number of poor pairs is \(\ll X q^2\log^2/y^2\).

So the method succeeds when
\[
(1-\theta)H_2(u)+\kappa H_2(\gamma)>1-2\theta+2\kappa .
\]
*Claim.* The infimum of the cost over all \((\theta,\kappa,u,\gamma)\) satisfying this equals \(c_{RH}=0.236838\), the value at \(\kappa=0\).

*Proof.* Put \(\theta'=\theta-\kappa\), \(M=1-\theta'=(1-\theta)+\kappa\), and \(\beta=u(1-\theta)+\gamma\kappa\). By concavity of \(H_2\),
\[
(1-\theta)H_2(u)+\kappa H_2(\gamma)\le M\,H_2(\beta/M).
\]
The right side of the constraint is \(1-2\theta'\). So every feasible tuple gives \(M H_2(\beta/M)>1-2\theta'\), with cost \(\beta+(\tfrac12+\eta)\theta'\). That is exactly the RH problem at window exponent \(\theta'\) with top-block weight \(\beta\), whose infimum is \(c_{RH}\). The single-class version (\(\gamma=0\), \(H_2(0)=0\)) is weakly worse. ∎

CHECKED numerically: a grid optimization returns 0.236838 with \(\kappa\to0\).

**Sensitivity.** If the poor-pair exponent were \(1-2\theta+\lambda\kappa\), the refinement gains exactly when \(\lambda<2\). Hypothetically:
- \(\lambda=1.5\) gives \(c\le0.186\);
- \(\lambda=1\) gives \(c\le0.092\);
- \(\lambda=1/2\) gives \(c\le0.032\).

(Grid limited to \(\theta\le0.6\), so these are upper bounds for the hypothetical inputs.)

\(\lambda<2\) means beating the second-moment (Chebyshev) count for primes in APs in short intervals by a factor \(q^{\varepsilon}\). That is large-deviation information beyond GRH second moments.

## D. What would beat 0.2368: exceptional exponents needed (CHECKED)

\(E(\theta)\) is the exponent of the count of disjoint prime-poor intervals of length \(x^\theta\) in \([x,2x]\). The cost \(c\) is reached when \(E(\theta)\) is at most the entry. Values from the formula \(E=(1-\theta)H_2((c-\theta/2)/(1-\theta))\); "—" means \(c<\theta/2\), so that \(\theta\) cannot reach that \(c\).

| target \(c\) | \(\theta=0.25\) | 0.30 | 0.35 | 0.39 | 0.42 | 0.45 |
|---|---|---|---|---|---|---|
| 0.2368 (RH) | 0.456 | 0.379 | 0.295 | 0.220 | 0.157 | 0.082 |
| 0.23 | 0.438 | 0.359 | 0.272 | 0.193 | 0.126 | 0.041 |
| 0.22 | 0.411 | 0.328 | 0.236 | 0.151 | 0.073 | — |
| 0.20 | 0.352 | 0.260 | 0.153 | 0.042 | — | — |
| RH gives \(1-2\theta\) | 0.50 | 0.40 | 0.30 | 0.22 | 0.16 | 0.10 |

A04 R6 shows the window method is exactly sharp for this kind of input. Below 0.2368 one needs any one of:
1. Exceptional counts beyond RH second moments: a fourth-moment or large-deviation lower tail for primes in short intervals. This needs zero-correlation information that GRH does not supply.
2. Large-deviation digit statistics of primes in short blocks.
3. A non-block weight with an explicit-formula \(L^1\) gain. A04 R7: square-root minor arcs plus GRH give 0.229; GRH alone gives only \(x^{3/4}\) on minor arcs.

Lower barrier from zeros: Corollary 3 of ZERO_INVARIANCE.md says no zero statement in \(\operatorname{Re}s>1/2\) gives \(c<0.11003\). The window \([0.110,0.2368]\) is open.

## E. Weakest sufficient hypothesis: conclusion

Every robust input is insufficient (A10 Y1′, A06 BARRIER, Cor. 2 here). The only sufficient inputs found are non-robust pointwise prime detection in polylog-size families, and these are equivalent to YES itself (H_odd \(\Leftrightarrow\) YES(4) via Lemma R). The minimal special case is "for each large \(L\), a prime with all but \(K\) of its \(L\) bits equal to 1". By the transfer lemma, unconditional knowledge stops at 76.3% ones.

**Answer to the route question.** There is no hypothesis strictly weaker than the problem that implies bounded \(k\) and is open to known methods. Turning conditional results into unconditional ones on this route yields the RH bound 0.236838, now unconditional, and nothing bounded.

## F. Does RH/GRH supply F1's kernel-weighted L² saving? (CHECKED threshold, PROVED deduction)

**Pointwise GRH input.** Dirichlet approximation at \(Q=\sqrt X\) together with GRH gives \(\sup_\alpha|S-S_Q|\ll X^{3/4}\log^2X\) (F1 Thm 3). Hence
\[
\mu_T(H)\le \operatorname{meas}(H)\,X^{3/2}\log^4X .
\]
This is \(\le X^{1-\delta}\) exactly when \(\operatorname{meas}H\le X^{-1/2-\delta}\).

**Level-set measure.** Write \(\operatorname{meas}\{|U|\ge\lambda L\}=2^{-(I(\lambda)/\ln2+o(1))L}\). Here \(I\) is the large-deviation rate of the Birkhoff average of \(e(\cdot)\) under the doubling map:
\[
I(\lambda)=\min_\phi\sup_t\bigl(t\lambda-P_\phi(t)\bigr),
\]
with \(P_\phi\) the log spectral radius of \((\mathcal L_tf)(x)=\tfrac12\sum_{2y\equiv x}e^{t\cos(2\pi y-\phi)}f(y)\).

Numerics (code/ldrate.py, ldrate2.py; transfer operator on 4096 points, 33 phases). CHECKED with two codes: the transfer-operator pressure \(P_\phi(t)\) agrees to 5 digits with an independent grid computation of \(\frac1L\log\mathbb E\,e^{t\operatorname{Re}(e^{-i\phi}U_L)}\) at \(L=12,16,20\), extrapolated in \(L\) (code/pressure_check.py, \(t=1,2,4\)). The rate is the Legendre transform of this pressure.

| \(\lambda\) | 0.5 | 0.6 | 0.7 | 0.72 | 0.8 | 0.9 |
|---|---|---|---|---|---|---|
| \(I(\lambda)/\ln2\) (bits per digit) | 0.253 | 0.362 | 0.479 | 0.504 | 0.615 | 0.777 |

The threshold \(I/\ln2=1/2\) is at \(\lambda_{1/2}\approx0.717\). F1's McDiarmid bound \(\exp(-\lambda^2L/4\pi^2)\) is much weaker; it never reaches \(X^{-1/2}\).

**Conclusion.**
- At levels \(\lambda\ge0.717+\delta\), i.e. \(\eta\ge(0.717+\delta)^k\), GRH alone gives F1's needed bound \(\mu_T(H(\eta))\le X^{1-\delta'}\), with a power saving.
- At levels \(\lambda<0.717\), which include all of F1's binding levels \(\lambda\to0\), no zero statement can supply the saving. F1 Thm 3(2) (masking) and ZERO_INVARIANCE Cor. 2 show this.
- Method remark (HEURISTIC). \(H(\eta)\) has measure \(X^{-I(\lambda)/\ln2+o(1)}\). The \(X^{-1+o(1)}\)-neighbourhoods of rationals with \(q\le X^{o(1)}\) have total measure only \(X^{-1+o(1)}\). So for \(\lambda<1\), almost all of \(H(\eta)\) (in measure) lies outside the range where the explicit-formula approximation \(S\approx S_Q\) is accurate.

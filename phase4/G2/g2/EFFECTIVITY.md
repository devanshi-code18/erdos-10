# G2 phase 4: effectivity of Theorems 1–4 (OC_DENSITY.md) and the explicit-K question

Labels: PROVED / CHECKED / HYPOTHESIS. Date 2026-12-14.

"Effective" means every constant is computable in principle. "Explicit" means a number is written down.

## 1. Dependency trace

| statement | inputs | K_univ? | Bourgain–Chang? | atom lemma? | status |
|---|---|---|---|---|---|
| Thm 1: \(S(Y)\ll(\log Y)^7/Y\) | (E1)–(E4): Mertens, Chebyshev, Rankin | no | no | no | effective; constants absolute and elementary |
| Theorem F (DENSITY.md) | Parseval on cosets of \(\langle2^M\rangle\), Cantelli | no | no | no | effective, exact |
| Thm 2: \(\Pr(D_\infty^{(k)}=0)=\pi_{\rm cov}(k)\), every \(k\ge1\) | Thm 1, Thm F, F1 Thm 1(c) | no | no | no | effective |
| Thm 2 corollary: \(D_\infty>0\) a.s. for \(k\ge K_{\rm univ}\) | finite congruence theorem (report.md) | **yes** | no | **yes** (\(A=4\)) + two-prime bound | effective, not explicit |
| Thm 3, part 1 (primes \(\le(\log X)^3\)): exceptions \(\le(\pi_{\rm cov}(k)+\varepsilon)X\) | Thm 1, Thm F, fundamental lemma (IK Lemma 6.3) | no | no | no | effective; \(c(k,\varepsilon)\) explicit (below) |
| Thm 3, part 2 (all primes of order \(\le\log_2n\)) | SLL §2 | no | no | **yes** (\(A=5\)) | effective, not explicit |
| Thm 4 (under UHL⁺): failure density \(=\pi_{\rm cov}(k)\) | F1 Thm 1 (Siegel–Walfisz mod \(P_z\), Brun–Selberg), Thm 2 | no | no | no | effective (see 1.1) |
| Thm 4 corollary: almost all \(n\) are \(p+\le K_{\rm univ}\) powers | Thm 4 + congruence theorem | **yes** | no | yes | effective, not explicit |

**Bourgain–Chang is not used anywhere in Theorems 1–4.** It appears only in the pointwise routes: G1's Q2, and F3's NC_K bounded-\(\omega\) tier.

**1.1 Siegel–Walfisz.** F1's Step 1 uses the prime number theorem modulo \(P_z\) with \(z\) fixed as \(X\to\infty\). For a fixed modulus this is effective once one excludes Siegel zeros of the finitely many \(L(s,\chi)\), \(\chi\bmod P_z\). GRH for Dirichlet \(L\)-functions is now a theorem (Alpöge, Lean, Nov 2026; scope verified). So every character has its zeros on \(\operatorname{Re}s=1/2\), and \(\psi(x;q,a)=x/\varphi(q)+O(\sqrt x\log^2(qx))\) holds with an absolute constant. Thm 4's only analytic input beyond UHL⁺ is therefore explicit.

**1.2 The constant in Thm 3, part 1 (PROVED, explicit).**
- On a non-covered head class \(r_0\bmod P_{\mathcal H_Y}\), some tuple \(a\bmod M_Y\) survives the head. So the head factor is \(\ge M_Y^{-k}\), where \(M_Y=\operatorname{lcm}(1..Y)\le e^{1.04Y}\) (Rosser–Schoenfeld).
- Choose \(Y=Y(\varepsilon)\) with \(4S(Y)\le\varepsilon/2\) (Thm 1).
- Then \(c(k,\varepsilon)=\tfrac12M_{Y(\varepsilon)}^{-k}\ge\tfrac12\exp(-1.04\,k\,Y(\varepsilon))\).

## 2. Where the ineffectivity sits: the finite congruence theorem

Only two statements need \(K_{\rm univ}\): the corollaries of Thm 2 and Thm 4. Both use the identity
\[
\pi_{\rm cov}(k)=0\iff\text{uniform }k\text{-avoidance (no finite covering at budget }k).
\]
*Proof.* \(\Pr_r\) restricted to a finite \(\mathcal Q\) is uniform on classes mod \(P_{\mathcal Q}\). A covered class has measure \(\ge1/P_{\mathcal Q}>0\). ∎

So **explicit density zero at budget \(k\) is equivalent to an explicit uniform avoidance theorem at budget \(k\).** Measure or variance bounds alone cannot give it, because a single covered class has positive measure.

The report's proof of the congruence theorem uses the following constants. Item numbers refer to report.md.

| constant | where | source | explicit replacement |
|---|---|---|---|
| \(\eta_A\), \(K_A\) for \(p<d^{2A+2}\) | atom lemma (2), \(A=4\) | Bourgain–Glibichuk–Konyagin at \(\lvert H\rvert\ge p^{1/10}\) | Bourgain–Konyagin argument with Rudnev's point–plane bound (explicit \(\varepsilon(\delta)\); see Shakan's exposition) |
| \(\delta\), \(C\) in flattening, \(p\ge d^{2A+2}\) | atom lemma (2) | Balog–Szemerédi–Gowers (polynomial), Plünnecke–Ruzsa | Schoen's explicit BSG; Petridis' Plünnecke; explicit ratio-set steps (\(J_A\)) |
| \(\eta\) in the two-prime bound | layer pairs | same flattening in \(\mathbb F_p\times\mathbb F_{p'}\) (report) | same explicit tools; the idempotent step is explicit |
| \(Q\) (leak \(<1\)) | layers | \(\rho_Q\gg(\log Q)^{-2}\), \(W_q\ll(\log q)^3/q\), \(C_A\) | explicit given \(C_A\) (Mertens, Brun–Titchmarsh) |
| \(D\) (smooth tail \(<\rho_Q/4\)) | head | (1), (2) | explicit given \(C_A\) |
| head mixing \(K\) | TV on \(\mathbb Z/N\), \(N=\prod\{p: d_p\text{ is }Q\text{-smooth},\le D\}\) | "support contains 1, 2" | **explicit now** (Lemma 2.1) |

**Lemma 2.1 (head mixing, explicit; PROVED).** Let \(N\) be odd and \(T=\operatorname{ord}_N2\). Let \(X\) be uniform on \(\{2^j\bmod N:j<T\}\). Then for every \(\xi\not\equiv0\bmod N\),
\[
|\mathbb Ee(\xi X/N)|\le1-0.2928/T .
\]
Hence the \(k\)-fold sum is within total variation \(\varepsilon\) of uniform on \(\mathbb Z/N\) once \(k\ge3.42\,T\log(N/\varepsilon)\). With \(N\le2^{D^2}\) and \(T\le D^{\pi(Q)}\): \(K_{\rm head}\le 3.42\,D^{\pi(Q)}(D^2+\log(1/\varepsilon))\).

*Proof.*
- Put \(x=\xi/N\in\mathbb R/\mathbb Z\setminus\{0\}\) and \(x_j=2^jx\), with period \(T\ge2\).
- **Some \(x_j\) satisfies \(\|x_j\|\ge1/4\).** Otherwise \(\|x_{j+1}\|=2\|x_j\|\) for every \(j\), so \(\|x_0\|=\|x_T\|=2^T\|x_0\|\), forcing \(x_0=0\).
- Fix any \(\theta\). If \(\|x_j-\theta\|\) and \(\|2x_j-\theta\|\) were both \(<1/8\), then \(\|x_j\|\le\|2x_j-\theta\|+\|\theta-x_j\|<1/4\). So one of the two terms has real part \(\le\cos(\pi/4)\).
- Hence \(\operatorname{Re}\bigl(e(-\theta)\sum_je(x_j)\bigr)\le T-(1-\cos\frac\pi4)\).
- Total variation: \(\le\frac12\sqrt N\max|\hat\mu|^k\). ∎

## 3. An explicit bound on the obstruction measure, with no sum-product input (PROVED)

**Theorem E.** For every \(k\ge2\),
\[
\pi_{\rm cov}(k)\le\Pr\bigl(D^{(k)}_\infty=0\bigr)\le\Delta_k\le\sum_{j\ge1}2^{-j}\bigl(e^{A_1(2^{j+1})}-1\bigr)\Bigl(1-\frac{0.2928}{2^{j+1}}\Bigr)^{2k-2}\le C_E\frac{\log k}{k},
\]
where \(A_1(\tau)=\sum_{q\text{ odd},\,d_q<\tau}1/(q-2)\).

*Proof.*
- Theorem V and Cantelli give the first two inequalities.
- For the third: Lemma P bounds the \(e\)-term by \(w(e)\eta_e^{2k-2}/T_e\). Lemma 2.1 (the same proof works for \(\operatorname{supp}\xi=e\)) gives \(\eta_e\le1-0.2928/T_e\). Group by \(T_e\in[2^j,2^{j+1})\) as in Lemma 1 of OC_DENSITY.
- For the last: every \(q\) with \(d_q<\tau\) divides \(\prod_{d<\tau}(2^d-1)\), whose \(\log_2\) is \(<\tau^2/2\). Rosser–Schoenfeld Mertens plus \(\sum_{p\text{ odd}}\frac{2}{p(p-2)}<0.93\) give
  \[
  A_1(\tau)\le\log\log P_\tau+1.2,\qquad\log P_\tau\le2\log\tau+\log\log\tau+2 .
  \]
  So \(e^{A_1(2^{j+1})}\le3.4\,(1.4\,j+5)\) for \(j\ge3\); \(j\le2\) is checked directly.
- The sum is dominated by \(2^j\asymp k\). This gives \(C_E\log k/k\). ∎

(The \(\log k\) power is \(1\), not the \(3\) that (E2) with \(Y=1\) would suggest. Here \(z=Y\) plays no role and \(e^{A_1}\ll\log\tau\) directly.)

**Explicit constant (CHECKED, evaluating the displayed series).** \(C_E=57\) works for every \(k\ge10\). Values of the series:

| \(k\) | 10 | 100 | 1000 | \(10^4\) | \(10^5\) | \(10^6\) |
|---|---|---|---|---|---|---|
| bound on \(\Delta_k\) | 13.1 (trivial) | 2.14 (trivial) | 0.291 | 0.0369 | 0.00446 | 0.00052 |
| bound \(\cdot\,k/\log k\) | 57.0 | 46.4 | 42.1 | 40.0 | 38.8 | 38.0 |

The two "trivial" entries exceed 1, so they say nothing about \(\pi_{\rm cov}\). The actual values computed in DENSITY.md (\(\Delta_3\approx0.015\)) are far smaller. Theorem E is about explicitness, not sharpness. Small-\(j\) check: \(A_1(4)=1.2\) (\(q=3,7\)) and \(A_1(8)=1.576\).

**Comparison.** A02 (refereed effective) gives \(E_k(X)\ll Xe^{-k/200}\). Combined with F1 Thm 1(a), \(\pi_{\rm cov}(k)\le C_0e^{-k/200}\). That rate is better, but \(C_0\) depends on the atom-lemma constants and is not explicit. Theorem E is weaker in rate but fully explicit and elementary.

## 4. What an explicit \(K_{\rm univ}\) needs (program; not done)

Effectivize report.md's congruence proof by plugging in the explicit replacements in the table of §2. The only non-elementary inputs are:
1. an explicit \(\varepsilon(\delta)\) for subgroup sums at \(|H|\ge p^{1/10}\) — Bourgain–Konyagin with Rudnev;
2. explicit flattening, giving the atom lemma for \(p\ge d^{10}\) with \(A=4\) — Schoen BSG plus Petridis–Plünnecke plus explicit scalar closure;
3. the same in \(\mathbb F_p\times\mathbb F_{p'}\).

Each is explicit in the literature only in pieces, and assembling them is a multi-day effectivization. The resulting \(K\) would be a tower of exponentials in \(1/\eta\).

**Why there is no shortcut** (PROVED observations):
- (a) Variance or measure arguments cannot give \(\pi_{\rm cov}(k)=0\) (§2).
- (b) Elementary atom bounds miss the sparse primes by a hair. Stepanov-type energy bounds \(T_K(H)\ll|H|^{2K-2+2^{1-K}}\) give atoms \(\approx d^{-2+2^{1-K}}\). Summed over the \(\le d/(3\log_2d)\) sparse primes of order \(d\), that diverges like \(\sum d^{-1+2^{1-K}}/\log d\). One needs \(d^{-2-\epsilon}\), i.e. growth of \(K\)-fold sums of small subgroups beyond \(|H|^2\) in energy. That is exactly flattening.
- (c) The short-window carry trick (F1) gives only \((\log p)^{-K}\) per prime.

## 5. Fully explicit theorems available now

1. **Thm 1** (explicit up to an absolute constant, elementary). Numerics: \(S(10)=0.0495\), \(S(20)=0.0302\).
2. **Thm 2** for every \(k\): the infinite local obstruction measure equals the finite covering measure.
3. **Thm E:** \(\pi_{\rm cov}(k)\le C_E\log k/k\), explicit.
4. **Thm 3, part 1, made explicit.** For every \(k\ge2\) and \(\varepsilon>0\), all but \((C_E\log k/k+\varepsilon)X\) of the \(n\in[X,2X]\) have at least \(\tfrac12e^{-1.04kY(\varepsilon)}V_zH^k\) tuples \(a\in[0,H)^k\) with \(n-s(a)\) free of primes \(\le(\log X)^3\). Fully explicit.
5. **Thm 4, made explicit** (under UHL⁺, with GRH as a theorem). The failure density at \(k\) powers is \(\le C_E\log k/k\).
6. **Density exactly 0 at an explicit fixed \(k\):** needs the §4 program.

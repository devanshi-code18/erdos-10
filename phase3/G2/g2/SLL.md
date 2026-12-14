# G2: the structured local lemma (SLL) — formulation, reductions, status

Labels: PROVED / PROVED-sketch / OPEN / DEAD END. Date 2026-12-13. Built on A06 §11–13, report.md (atom lemma, distorted law, pointwise sieve), and G1 milestones 2–7 (cluster lemma, Q2 via Bourgain–Chang).

## 0. Statement

For odd \(n\), let \(L=\lfloor\log_2(n/6)\rfloor\). Let \(\mathcal Q_L\) be the set of odd primes \(q\) with \(d_q:=\operatorname{ord}_q 2\le L\), and \(V_{\mathcal Q}=\prod_{q\in\mathcal Q_L}(1-1/q)\). For a family \(\mathcal F_K(n)\) of \(K\)-tuples of exponents in \([1,L)\), define
\[
R^{\mathcal Q}_K(n)=\#\{a\in\mathcal F_K(n):\ \gcd(n-\textstyle\sum_i2^{a_i},\ 2\prod_{q\in\mathcal Q_L}q)=1\}.
\]
**SLL(K):** \(R^{\mathcal Q}_K(n)\ge |\mathcal F_K(n)|\,V_{\mathcal Q}\,(\log L)^{-C}\) for all large odd \(n\).

With this, A06's threshold hypothesis built on the full natural local model implies YES at budget \(K+1\). The \(K=3\) case gives budget 4. The reason: Pred \(=R/(V\ln n)\gg L^{K-1}/(\log L)^C\), which exceeds the calibrated \(T_0=(1+\varepsilon)\ln n\) for \(K\ge3\).

## 1. SLL(3) contains an open covering problem (PROVED)

SLL(3) implies **uniform 3-avoidance**: for every finite set \(P\) of odd primes and all residues \(r_p\), some \(2^{a}+2^{b}+2^{c}\) avoids every \(r_p\).

*Proof.* Suppose \((P,r_p)\) were a covering, so every 3-sum hits some \(r_p\) mod \(p\). Use CRT to pick \(n\equiv r_p\) mod \(p\) for \(p\in P\). Once \(L\ge\max_P d_p\), we have \(P\subset\mathcal Q_L\). Every \(n-m\), \(m\in\mathcal F_3(n)\), then has a factor in \(P\), so \(R^{\mathcal Q}_3(n)=0\) for infinitely many \(n\). ∎

Uniform 3-avoidance is proved only for primes \(\le10^4\) and for prime-power orders (report.md; F1). So the \(K=3\) form is out of reach, and only a **relative** form is meaningful. In the relative form, \(\mathcal F_3(n)\) is restricted by a CHECKED avoiding triple at a fixed set \(S\) (e.g. \(S_{200}\), A06 §12), and the claim is that the primes of \(\mathcal Q_L\setminus S\) cost at most a polylog factor. Per-prime control for \(K=3\) also fails with known tools:
- The hit density is \(\rho_q\le Cd^{-4/3}\) (Heath-Brown–Konyagin), not \(1/q+o(1/q)\).
- \(\sum_q d_q^{-4/3}\) over primes with \(d_q\le L\) can be as large as \(L^{2/3}/\log L\), because up to \(d/\log d\) primes can have order \(d\).
- Reaching \(1/q+O(d^{-2-\delta}\log q)\) needs \(O(d^{o(1)})\) representations \(u+v=\xi\) in \(\langle-1,2\rangle\). That is A06's open point.

## 2. The \(K\)-power family, \(K\ge K_A\): large primes are free (PROVED-sketch)

Let \(K\ge K_A\) (the refereed subgroup atom lemma: every atom of a \(K\)-fold sum of coset-uniform measures of a subgroup of order \(d\) is \(\le1/p+C_Ad^{-A}\)). Take exponents \(a_i\in[1,L)\) in fixed classes mod a fixed modulus \(M\). Let \(\nu\) be any law on such tuples with density \(\le(\log L)^{C'}\) relative to the product of uniform laws on these progressions.

**Claim.** If \(A>C'+3\) and \(\delta>0\), then
\[
\sum_{q\in\mathcal Q_L,\ q>L^{2+\delta}}\nu(q\mid m)=o(1).
\]

*Proof.*
1. Each exponent's law mod \(q\) is dominated by \(2M\cdot\)(uniform on a coset of \(\langle2^M\rangle\)) (referee fix: \(2M\), not \(M\)). For odd \(K\), apply the even case to \(K-1\) draws and use monotonicity of atoms under convolution. If the progression contains at least one full period of \(2^{Ma}\), it is near-uniform on the coset. Otherwise it is uniform on a subset of size \(\ge d'/M\), where \(d'=d_q/\gcd(d_q,M)\).
2. By the atom lemma, \(\nu(q\mid m)\le(\log L)^{C'}(2M)^K(1/q+C_Ad'^{-A})\).
3. *The \(1/q\) part.* Primes with \(d_q\le L\) divide \(\prod_{d\le L}(2^d-1)\), so \(\sum\log_2q\le L^2/2\). At most \(L^2/(2(2+\delta)\log_2L)\) of them exceed \(L^{2+\delta}\), so \(\sum_{q>L^{2+\delta}}1/q\le L^{-\delta}\).
4. *The \(d'^{-A}\) part.* Such \(q\) have \(d_q\ge(2+\delta)\log_2L\) and at most \(d\) primes have order \(d\). So \(\sum d'^{-A}\le M^{A}\sum_{d\ge2\log_2L}d^{1-A}\ll M^A(\log L)^{2-A}\).
5. Multiply by \((\log L)^{C'}(2M)^K\). ∎ (Referee: SOUND, upgraded to PROVED given the refereed atom lemma.)

This generalizes A06 Prop F, which is the \(K=3\) case for \(q>\exp(L^{2/3+o(1)})\), to every prime above \(L^{2+\delta}\), with polylog conditioning allowed.

## 3. What remains: a lower-bound sieve for \(\mathcal Q_L\cap[1,L^{2+\delta}]\) (OPEN; equals G1's core)

After §2, SLL(K) for \(K\ge K_A\) reduces to the following. For the primes \(q\le L^{2+\delta}\) of order \(\le L\) — every prime up to \(L\), plus the order-\(\le L\) primes in \((L,L^{2+\delta}]\), whose reciprocal mass is \(\le\log2+o(1)\) — the survivors must number \(\ge|\mathcal F|\prod(1-1/q)(\log L)^{-C}\). Brun or Bonferroni needs \(\Pr(e\mid m)\) for squarefree \(e\) up to a level \(D\ge L^{2s}\). The obstructions are exactly those G1 identified:

- **(i) Level vs. complete orbits.** Equidistribution mod \(e\) is exact (complete orbits) only when \(\operatorname{lcm}(d_q:q\mid e)\le\) the exponent range. With the head/tail split of G1 m3/m5, that holds for \(e\le J^{1/2}\approx L^{1/4}\), which sieves primes only up to \(L^{1/(4s)}\). Above that, one needs short-GP sums mod \(e\).
- **(ii) Bourgain–Chang (GAFA 2006).** Cor. 4.5 and Thm 4.7 give power savings mod \(e\) when \(\omega(e)\le C_0\) is bounded and every \(p\mid e\) has \(\operatorname{ord}_p2>e^{\delta}\).
  - For \(q\in(L^{\eta},L^{2+\delta}]\) and \(e\le L^{s}\), \(\omega(e)\le s/\eta\) is bounded, so (ii) applies to the primes whose orders are \(\ge q^{\varepsilon_1}\).
  - Primes there with \(d_q<q^{\varepsilon_1}\) have reciprocal mass \(\le L^{2C\varepsilon_1-\eta}\).
  - So the range \((L^\eta,L^{2+\delta}]\) is covered by bounded-\(C_0\) inputs (PROVED-sketch), **provided** the conditioning from the lower stage does not destroy the orbits. That is (iii).
- **(iii) Head/tail interface (G1 m3, "T2 primes").** Conditioning on survival at small primes fixes \(j\) modulo moduli up to \(J^{1/2}\). Orbits \(\langle2^{M^*m_1}\rangle\) mod \(p\) can then collapse whenever \(d_p\) is mostly \(m_1\)-smooth. And a polylog density loss cannot be absorbed by a union bound over a reciprocal mass of order 1.
- **(iv) Unbounded cliques (G1 m7).** In the stage \((Y,L^\eta]\), divisors can contain many primes sharing the large prime factor \(\ell\) of their orders. Bounded-\(C_0\) Bourgain–Chang does not apply, and uniform bounds are false (Lemma M at Mersenne-type moduli). What Brun needs is factorial moments \(E\binom{N_\ell}{s}\approx(EN_\ell)^s/s!\) for unbounded \(s\).

**Conclusion.**
- SLL(K) for \(K\ge K_A\) is reduced to G1's cluster lemma (CL) at stage \((Y,L^{\eta}]\), plus the head/tail interface (iii).
- SLL(3) additionally contains uniform 3-avoidance (§1).
- Neither is closed here. §2 is new and PROVED-sketch.
- The bounded-\(C_0\) part of stage \((L^\eta,L^{2+\delta}]\) is PROVED-sketch, conditional on (iii).

## 4. Inputs for F3's dense-prime remainder (MP)

F3's target: dense primes \(q\le A'H\) with \(\operatorname{ord}_q2\ge\max(Z_0,q^{1/10})\); squarefree \(d\le(A'H)^{2+\eta}\);
\[
\sum_d\max_c\Bigl|\nu_K(d,c)-\prod_{q\mid d}\nu_K(q,c_q)\Bigr|\le(\log H)^{-B}.
\]
Notation. \(\varphi_e(\xi)=\frac1H\sum_{a<H}e(\xi2^a/e)\). The difference for \(d\) involves only frequencies whose support \(e\mid d\) has \(\omega(e)\ge2\). Both \(|\varphi_e(\xi)|^K\) and \(\prod_{q\mid e}|\varphi_q(\xi_q)|^K\) appear, with \(\xi\in\mathbb Z_e^*\).

**4.1 Periodic moduli, uniformly in \(\omega\) (PROVED from a cited theorem).** Bourgain [B3] (J. Anal. Math. 2005, "q arbitrary") proves the following, as recorded in Bourgain–Chang GAFA 2006, Remark 4.8. For every \(\delta>0\) there is \(\varepsilon(\delta)>0\) such that for **every** modulus \(q\) and every subgroup \(H<\mathbb Z_q^*\) with \(|H|>q^\delta\),
\[
\max_{\xi\in\mathbb Z_q^*}\Bigl|\sum_{x\in H}e_q(\xi x)\Bigr|<q^{-\varepsilon}|H| .
\]
Consequence: let \(e\le H^{2+\eta}\) with \(T=\operatorname{ord}_e2\in[H^{\eta/4},H^{1-\varepsilon'}]\) (complete orbits). Then \(|H_e|=T\ge e^{\delta}\) with \(\delta=\eta/(8+4\eta)\), so
\[
|\varphi_e(\xi)|\le e^{-\varepsilon(\delta)}+O(T/H)\qquad\text{for every unit }\xi,
\]
with no dependence on \(\omega(e)\). This closes F3's "periodic moduli whose lcm of orders exceeds \(H^{\eta/4}\)" in the complete range. (Caveat: I have [B3] only through Remark 4.8, which says \(\varepsilon\) depends only on \(\delta\); the original is not checked.)

**4.2 One big prime suffices for incomplete moduli (PROVED, given Bourgain's prime short-orbit theorem and BGK; referee SOUND in F3's setting).** Let \(e=q_1m\), with \(H^\beta\le q_1\le A'H\) a prime, \(\gcd(q_1,m)=1\), and \(m\) **arbitrary** (any number of prime factors). If one only assumes \(q_1\le e/m\), the trivial piece contributes \(H^{-\varepsilon+\varepsilon_0(1+\varepsilon+\eta)}\) instead of \(H^{-\varepsilon/2}\). Let \(T_m=\operatorname{ord}_m2\le H^{1-\varepsilon}\), and suppose \(s=\operatorname{ord}_{q_1}(2^{T_m})\ge q_1^{\varepsilon_0}\) with \(\varepsilon_0<\varepsilon/2\). Then for every \(\xi\) with \(\xi\not\equiv0\) mod \(q_1\),
\[
|\varphi_e(\xi)|\le 2q_1^{-\delta(\varepsilon_0)}+O(H^{-\varepsilon/2}).
\]
*Proof.* Write \(a=r+T_mk\) with \(0\le r<T_m\) and \(0\le k<K_r\), where \(K_r\ge H^{\varepsilon}/2\). Then \(2^a\equiv2^r\) mod \(m\), so
\[
\sum_{a<H}=\sum_{r}e(\xi_m2^r/m)\sum_{k<K_r}e(\xi_12^r\gamma^k/q_1),\qquad\gamma=2^{T_m}.
\]
In each inner sum, the full periods of \(\gamma\) (subgroup of order \(s\ge q_1^{\varepsilon_0}\)) save \(q_1^{-\delta}\) by BGK. The final incomplete piece of length \(\ge q_1^{\varepsilon_0}\) saves the same by Bourgain's short-orbit theorem; if it is shorter, it is \(<q_1^{\varepsilon_0}\) trivially. Summing over \(r\): \(\le 2Hq_1^{-\delta}+T_mq_1^{\varepsilon_0}\). ∎

This covers F3's example \(q_1\cdot m\), with \(q_1\sim H\) and \(m\) a product of small dense primes, whenever \(\operatorname{ord}_m2\le H^{1-\varepsilon}\) and the order of \(q_1\) is not swallowed by \(T_m\).

**4.3 Remaining cases (OPEN).**
- (R1) Incomplete \(e\) whose small-prime part already has \(\operatorname{lcm}>H^{1-\varepsilon}\), and that has no single large prime with large relative order. The Korobov range \(e\le H^{2-2/K}\) is handled by F3. The range \((H^{2-2/K},H^{2+\eta}]\) with unbounded \(\omega\) is open.
- (R2) Concentrated periodic \(e\), i.e. \(\operatorname{ord}_e2\le H^{\eta/4}\). All \(q\mid e\) divide \(2^T-1\) and are \(\le T^{10}\). Parseval bounds each such \(e\)'s contribution by \(\ll(\log H)/T\). Summing needs a bound on how many dense primes divide \(2^T-1\), i.e. small prime factors of Mersenne numbers. This is G1's cluster obstruction.

**4.4 Caution on the target with a fixed head (PROVED, elementary).** Take fixed \(Z_0\) and \(K\), and pairs \(q,q'\) of dense primes with orders just above \(Z_0\) that share a factor. The complete-model joint law of \((2^a\bmod q,2^a\bmod q')\) is a diagonal subgroup, not a product. The two-prime bound makes the difference \(\ll(qq')^{-\eta_0K}\) per coefficient, but it is not zero, and it does not depend on \(H\). So \(\sum_d\max_c|\nu_K(d,c)-\prod\nu_K(q,c_q)|\gg_{Z_0,K}\sum_{d}\frac1d\cdot(\cdot)\) stays of constant size and cannot be \(\le(\log H)^{-B}\). Two fixes:
- let \(Z_0\) grow, e.g. \(Z_0=(\log H)^{c}\) with \(K\ge (B+O(1))/(2\eta_0c)\) — this is the original growing-head plan; or
- compare with the complete-model joint law \(\nu_{\rm comp}(d)\) instead of the product. Then \(\nu_K(d)-\nu_{\rm comp}(d)=O(H^{-\varepsilon})\) unless \(\operatorname{lcm}(d_q)>H^{1-\varepsilon}\). Concentrated moduli (R2) are complete, so they drop out, and only 4.1, 4.2 and (R1) remain. **Caveat:** \(\nu_{\rm comp}\) is not multiplicative, so the \(\beta\)-sieve main-term theory does not apply directly. The lower bound has to come from a complete-model argument (report.md (5): entropy / distorted law, \(U(G)\ge(\log Z)^{-C_0}\)) plus a transfer whose error involves only incomplete-orbit moduli. The report's Bazzi–Razborov transfer is one such; it is capped (G1 m2). An efficient transfer of this kind is not available.

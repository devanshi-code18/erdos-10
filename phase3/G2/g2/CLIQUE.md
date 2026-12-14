# G2: the clique bound (b2) for F3's NC_K — analysis

Labels: PROVED / HEURISTIC / OPEN. Date 2026-12-13.

## Setting

Complete-model law. Take \(x_i\) independent and uniform on cosets of \(H_d=\langle 2^{M'}\rangle\bmod d\), and set \(\nu(d)=\Pr(d\mid n-\sum_{i\le K}x_i)\).

The statement under test is (b2): \(\nu(d)\le C^{\omega(d)}\prod_{q\mid d}\nu(q)\) for squarefree \(d\le H^\gamma\) composed of small dense primes (\(\operatorname{ord}_q2>Z_0\) and \(\operatorname{ord}_q2\ge q^{1/10}\)), uniformly in \(n\).

For such primes, \(\nu(q)\in[1/(2q),2/q]\) once \(K\ge K_A\) with \(A\ge20\) and \(Z_0\) is large (by the atom lemma). So (b2) is equivalent to \(\nu(d)\le(2C)^{\omega(d)}/d\).

## 1. (b2) fails on heavy cliques (PROVED mechanism; existence HEURISTIC)

Suppose every \(q\mid d\) has \(\operatorname{ord}_q2\mid T\). Then each \(x_i\) takes at most \(T\) values mod \(d\), so \(\sum x_i\) takes at most \(T^K\) residues. By CRT, choose \(n\) in one of those residue classes. Then \(\nu(d)\ge T^{-K}\).

So (b2) fails whenever such a \(d\le H^\gamma\) has \(d>(2C)^{\omega(d)}T^K\). Call such \(d\) a **heavy clique**.

**Existence (HEURISTIC).** Take \(T=P\cdot\operatorname{lcm}(1..m)\), where \(P=1\) or \(P\) is a prime above the head bound. The primes \(q\in(T_1^{9},T_1^{10})\) with \(\operatorname{ord}_q2=T_1\mid T\) are dense. By the standard prime-factor-size heuristic for \(2^{T_1}-1\), there is about a fraction \(\log(10/9)\) of a prime factor in that range per divisor \(T_1\). Their number grows like \(\tau(\operatorname{lcm}(1..m))\), so their product exceeds \(T^K(2C)^{\omega}\) while staying \(\le H^\gamma\), once \(\log m\gg K\).
- This works at every order scale, so enlarging the head does not remove it.
- It is avoided only if the head covers all orders up to \(H^{\gamma/K}\) (then \(T\ge H^{\gamma/K}\ge d^{1/K}\), so \(d\) is non-concentrated and [B3] applies). But that is the SLL itself.

**Consequence.** (b2) with fixed \(C\) is expected to be false. Proving it would require showing that Mersenne numbers \(2^{T_1}-1\) have few prime factors in \((T_1^9,T_1^{10})\) for all \(T_1\) dividing highly composite \(T\). That is beyond current methods, and the opposite is expected. So NC_K must not rely on (b2).

## 2. The true survival is unharmed (PROVED)

For any set \(B\) of primes whose orders divide \(T\le H^{1-\varepsilon}\), the box law of \((x_i\bmod q)_{q\in B}\) is exactly the \(T\)-periodic complete law. So
\[
\Pr(\text{no }q\in B\text{ divides }m)\ \ge\ 1-\sum_{q\in B}\nu(q)
\]
holds exactly, with no expansion into subsets. Clique concentration is positive correlation, which only helps survival. The failure in §1 is a sieve-bookkeeping problem: it comes from expanding a clique into all its subsets with signed weights.

## 3. Direction (ii): one-prime insertion (PROVED, given [B3] and the sieve for the generic part)

Split the small dense primes as \(P=P_{\rm gen}P_{\rm clq}\). Require that every \(d'\mid P_{\rm gen}\) with \(d'\le H^\gamma\) is non-concentrated: \(|H_{d''}|\ge d''^{\delta}\) for all \(d''\mid d'\). Then
\[
\mathbf 1_{(m,P)=1}\ \ge\ \sum_{d\mid P_{\rm gen}}\lambda^-_d\mathbf 1_{d\mid m}\ -\ \sum_{q\mid P_{\rm clq}}\mathbf 1_{q\mid m}\sum_{d\mid P_{\rm gen}}\lambda^+_d\mathbf 1_{d\mid m}.
\]
Proof of the inequality: \(\mathbf 1_{\rm gen}\mathbf 1_{\rm clq}\ge\mathbf 1_{\rm gen}-\sum_q\mathbf 1_{q\mid m}\mathbf 1_{\rm gen}\), then use \(\lambda^-\le\mathbf 1\le\lambda^+\).

Adding one prime \(q\) to a non-concentrated \(d\) keeps it non-concentrated with \(\delta''=1/(10+1/\delta)\). The reason is \(q\le(\operatorname{ord}_q2)^{10}\le\operatorname{lcm}^{10}\). So [B3] controls both sieves, and
\[
\text{survival}\ \ge\ V_{\rm gen}\Bigl(1-\epsilon-(1+\epsilon)\sum_{q\mid P_{\rm clq}}\nu(q)\Bigr).
\]
**This works iff the clique primes have total reciprocal mass below \(1/2\).** It does not need \(\ll(\log H)^{-1}\).

**Open point (OPEN).** Find a split in which \(P_{\rm gen}\) is concentration-free and \(\sum_{q\in P_{\rm clq}}1/q<1/2\).
- Grouping by \(\ell_q=P^+(\operatorname{ord}_q2)\) (G1) makes transversals with distinct \(\ell\) non-concentrated. But every prime lies in some \(K_\ell\), and \(\sum_\ell W_\ell\) diverges.
- So the clique set must be chosen adaptively. One option: only the primes of \(K_\ell\) beyond the first \(c/\delta\) members in a fixed order. Then \(P_{\rm gen}\) has at most \(c/\delta\) primes per \(\ell\) and no concentration. The question becomes whether the mass of the "excess members" is small, i.e. \(\sum_\ell\sum_{q\in K_\ell,\ \mathrm{rank}>c/\delta}1/q<1/2\). Brun–Titchmarsh gives \(W_\ell\ll(\log\log z)/\ell\). The excess mass is at most \(\sum_\ell W_\ell\cdot\Pr(\mathrm{rank}>c/\delta)\), which needs \(|K_\ell\cap[1,z]|\) to be small for most \(\ell\). This is unproved, but it is a mass statement, not a pointwise one. This is the precise form of direction (ii).

## 4. F3's lemma (PS): citation status

**Claim (PS).** For fundamental-lemma weights, \(\sum_e\lambda_{d'e}g(e)=\mu(d')\,(V/V_{d'})\,(1+O(e^{-s}C^{\omega(d')}))\).

- **Brun pure-sieve weights** \(\lambda_d=\mu(d)\mathbf 1_{\omega(d)\le 2r}\) (PROVED, elementary). Here \(\sum_e\lambda_{d'e}g(e)=\mu(d')\sum_{e\mid P/d',\ \omega(e)\le2r-\omega(d')}\mu(e)g(e)\). The Bonferroni tail is \(\le e^{G}G^{2r-\omega(d')+1}/(2r-\omega(d')+1)!\) with \(G=\sum g\), which gives the claimed form while \(\omega(d')\le r\).
- **\(\beta\)-sieve or Rosser weights.** These are not "restricted-divisor closed". I found no theorem with this exact statement. Friedlander–Iwaniec, *Opera de Cribro* §6 (fundamental lemma) applied to the sifting range \(P/d'\) does not literally give it.
- Recommendation: F3 should use Brun-type (pure or Brun's sieve) weights for the pre-sieve, where PS holds as above, or prove PS for its weights directly.

## 5. (PS) for β-sieve weights (PROVED, from Iwaniec–Kowalski Lemma 6.3)

**Input (IK Lemma 6.3, Fundamental Lemma).** Let \(\kappa>0\), \(z\ge2\), \(D=z^s\), \(s\ge9\kappa+1\). There are weights \(\lambda^\pm\) of level \(D\) with \(|\lambda|\le1\), supported on \(d\mid P(z)\). For **every** multiplicative \(g\) with \(0\le g(p)<1\) and \(\prod_{w\le p<z}(1-g(p))^{-1}\le K(\log z/\log w)^\kappa\),
\[
\sum_d\lambda^\pm_dg(d)=V(z)\bigl(1+O_\kappa(e^{-s}K^{10})\bigr).
\]
The weights do not depend on \(g\).

**Lemma PS.** Let \(d'\mid P(z)\) and \(\omega=\omega(d')\). Then
\[
\sum_{e\mid P(z)/d'}\lambda^\pm_{d'e}\,g(e)=\mu(d')\frac{V}{V_{d'}}\bigl(1+O_\kappa(e^{-s}K^{10}C^{\omega})\bigr),\qquad C=2^{13}.
\]

*Proof.*
1. For \(t\in[0,1/2]\), let \(g_t=g\) off \(d'\) and \(g_t(p)=t\) for \(p\mid d'\). Then \(g_t\) satisfies the dimension condition with \(K'=2^{\omega}K\).
2. Writing \(d=fe\) with \(f\mid d'\) and \((e,d')=1\), the sum \(G(t)=\sum_d\lambda_dg_t(d)=\sum_{f\mid d'}t^{\omega(f)}\sum_e\lambda_{fe}g(e)\) is a polynomial of degree \(\omega\). Its \(t^\omega\) coefficient is the left side of Lemma PS.
3. By IK, \(|G(t)-V_0(1-t)^{\omega}|\le V_0\,O(e^{-s}K^{10}2^{10\omega})\) on \([0,1/2]\), where \(V_0=V/V_{d'}\).
4. Chebyshev, rescaled from \([-1,1]\) to \([0,1/2]\): a polynomial of degree \(\le\omega\) bounded by \(\varepsilon\) on \([0,1/2]\) has \(t^\omega\) coefficient at most \(8^\omega\varepsilon/2\).
5. The \(t^\omega\) coefficient of \(V_0(1-t)^\omega\) is \(\mu(d')V_0\). ∎

So F3 can use β-sieve weights at level \(H^\gamma\), and Brun's depth problem does not arise. (Referee note: IK Lemma 6.3 is one-sided for each of \(\lambda^\pm\); the other side follows from the random-\(N\) model. PS does not address the cell-density issue for head-entangled primes.)

## 6. The clique-mass split is impossible (PROVED, given a shifted-smooth-primes theorem)

**Input.** For some fixed \(\vartheta<1\): \(\#\{q\le x:\ P^+(q-1)\le x^{\vartheta}\}\ge c_0\pi(x)\). This is Friedlander (1989) for every \(\vartheta>1/(2\sqrt e)\approx0.3033\), with \(\gg\pi(x)\); see Granville's survey arXiv:0810.2067 §7. (Referee correction: Baker–Harman's \(\vartheta=0.2961\) gives only \(x/(\log x)^{C_1}\), which does not suffice.) Below, take \(\vartheta=0.31\), so \(1/\vartheta<3.3\).

**Claim.** Fix \(\delta\in(0,1/20)\), \(Z_0\), and a fixed head \(M'\). Let \(\mathcal Q\) be the small dense primes up to \(z\ge(\log D)^4\). Suppose \(\mathcal Q=P_{\rm gen}\sqcup P_{\rm clq}\), where every squarefree \(d\mid P_{\rm gen}\) with \(d\le D\) has \(|\langle2^{M'}\rangle\bmod d|\ge d^\delta\). Then
\[
\sum_{q\in P_{\rm clq}}1/q\ \ge\ c\log\log\log D-O_{\delta,Z_0}(1)\ \to\infty .
\]

*Proof.*
1. **Many primes of one power-smooth period.** Let \(m=x^{\vartheta}\) and \(T=\operatorname{lcm}(1..m)\), so \(\log T\sim m\). Remove from the input set:
   - the \(q\) divisible by a prime power \(\ell^j>m\) with \(j\ge2\) (at most \(\ll xm^{-1/2}\) of them);
   - the \(q\) with \(\operatorname{ord}_q2<q^{1/10}\) or \(\le Z_0\) (\(\ll x^{1/5}\)).

   Take \(K_0>4/c_0\). Then \(\mathcal Q_x=\{q\in(x/K_0,x]: \operatorname{ord}_q2\mid T\}\cap\mathcal Q\) has at least \(c_0\pi(x)/2\) elements. Their log-mass is \(\gg x\).
2. **Bounded log-mass in \(P_{\rm gen}\).** Suppose \(P_{\rm gen}\cap\mathcal Q_x\) had log-mass \(>\log T/\delta+\log x\). Adding its primes one at a time gives a product \(d\in(T^{1/\delta},T^{1/\delta}x]\). That \(d\) has \(|\langle2^{M'}\rangle\bmod d|\le T<d^\delta\), and \(d\le D\) once \(2m/\delta\le\log D\). This contradicts concentration-freeness.
3. **Most of \(\mathcal Q_x\) is in the clique part.** So \(P_{\rm clq}\supseteq\mathcal Q_x\) minus a set of log-mass \(\le2m/\delta=o(x)\). Hence \(\#(P_{\rm clq}\cap\mathcal Q_x)\ge c_0\pi(x)/4\), with reciprocal mass \(\gg1/\log x\).
4. **Sum over scales.** Sum over the disjoint ranges \(x=K_0^j\) with \(x_0(\delta)\le x\le(\delta\log D/2)^{1/\vartheta}\le z\). Here \((\log D)^{1/\vartheta}\le(\log D)^{3.3}\), so take \(z\ge(\log D)^4\). The masses \(\gg1/j\) give the bound. ∎

**Answer to the coordinator's question.** The trivial bound does not decide this, and neither does any per-\(T\) count of excess members. The obstruction comes from the union over \(T=\operatorname{lcm}(1..m)\), \(m\le\delta\log D\). A positive proportion of primes have power-smooth orders, so every concentration-free split must discard reciprocal mass that grows without bound (like \(\log\log\log D\)).

CHECKED (code/clique_mass.py): \(T=\operatorname{lcm}(1..m)\) has \(\sum_{q\le10^7,\ \operatorname{ord}_q2\mid T}\log q=86,177,371,495,870\times\log T\) for \(m=12,16,20,24,30\). So concentration already sets in at \(\delta\approx10^{-2}\) and small \(m\).

**Consequence for NC_K (OPEN).** A fixed head plus [B3] cannot handle the small dense primes. What is needed is Fourier decay for **concentrated** moduli \(e\mid2^{T}-1\) with \(e>T^{1/\delta}\). Equivalently: multiples of \(Q=(2^T-1)/e\) have binary expansions without the doubling-map bias, i.e. \(|\frac1T\sum_{a<T}e(2^ak/(2^T-1))|\) is small for \(Q\mid k\), \(e\nmid k\). That is heuristically true for generic \(e\) (the expected number of biased multiples is \(e\,2^{-I(\eta)T}\ll1\)) and false for special \(e\) (Lemma M: \(e=2^t-1\)). This is exactly G1's open cluster lemma (CL), now with a proof that no mass argument can avoid it.

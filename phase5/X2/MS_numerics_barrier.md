# Erdős #10 — Missing Statement (MS / MS♮): Pure-Clique Proof, $K=2$ Counterexample, Large-$\Lambda$ Survivor Numerics, and the X1-Regime Barrier

## Executive Summary

We analyze the narrower target **MS♮** (where $G = \bigcap_{p \in P_{\mathrm{head}}} \{\sum_{i=1}^K 2^{a_i} \not\equiv t_p \pmod p\}$ is the actual head-sieve survivor event, with $d_p = \operatorname{ord}_p(2) \le Z_1 = \exp((\log H)^{c'})$, $0 < c' < 1$, and $Q'$ is a set of dense middle primes with $q \in (Z_1, H^{10\eta})$ and $d_q \in (\max(Z_1, q^{1/10}), H^\eta)$), alongside the arbitrary-head statement **MS**.

1. **[PROVED] Exact counterexample to MS♮ for $K=1, 2$:** The head-survivor lower bound $U(G) \ge c \prod_{p \in P_{\mathrm{head}}}(1 - 1/p)$ is **false** for $K = 2$ (and $K = 1$). Using the Fermat-order chain $p_j \mid 2^{2^{j-1}} + 1$ ($j = 1, \dots, J = \lfloor \log_2 Z_1 \rfloor$) with $t_{p_j} = 0$, we obtain exact survivor mass $U(G) = 2^{-J} \asymp Z_1^{-1}$ while $\prod_{j=1}^J (1 - 1/p_j) > 0.419$ (in fact $> 0.498$) and total bit cost $< Z_1 + \log_2 Z_1 = o(H)$.
2. **[PROVED] Pure-clique and extended joint-period proof of MS and MS♮:** For *any* set $Q'$ of dense middle primes whose joint period $T = \operatorname{lcm}_{q \in Q'} d_q$ satisfies $T \le H^\eta$ (pure clique), pure arithmetic plus Rankin's trick gives
   $$\sum_{q \in Q'} \frac{1}{q} \le \exp\!\Big(-(c' - o(1))(\log H)^{c'}\Big).$$
   More generally, $\sum_{q \in Q'} 1/q = o((\log Z_1)^{-C})$ holds all the way up to the doubly exponential joint-period threshold
   $$\log(2\log T) \le \frac{(\log H)^{c'} \log\log\log H}{(1 + Cc' + 2\varepsilon_0)\log\log H}.$$
   Consequently, the depth-1 Bonferroni sieve weights $w^-(a) = 1 - \sum_{q \in Q'} \mathbf{1}_{B_q}(a)$ (level $\le H^{10\eta} \le H^{1/2-\varepsilon}$ for $\eta < \frac{1}{20} - \frac{\varepsilon}{10}$) and $w^+(a) \equiv 1$ prove both **MS** (for *arbitrary* head events $G$ with $U(G) \ge (\log Z_1)^{-C}$) and the middle-sieve factor of **MS♮**, with asymptotic ratio $1 \pm o(1)$. For $K \ge K_0 := \lceil 1/\nu(1/10) \rceil$ this uses single-prime BGK; for **every** $K \ge 3$, it holds without BGK on $d_q \ge q^{3/4}$ (via Weil + Parseval, all $c' \in (0,1)$) and on all $d_q \ge q^{1/10}$ when $c' > 2/3$ (via Stepanov's polynomial method / Heath-Brown–Konyagin). For head-coprime or large-residual-order pure cliques ($r_q = d_q/\gcd(d_q, M) \ge q^\delta$), exact CRT factorization gives the same bound fiberwise with **no** lower bound on $U(G)$.
3. **[PROVED] X1 does not transfer directly to its own survivor event, and Lemma 3.1 pinpoints the exact phase transition:** On X1's own head primes $P_{\mathrm{X1}}$, orders are pairwise coprime so $U(G_{\mathrm{X1}}) \ge 1/\sqrt{2} - o(1) > 0.707$ for every $K \ge 3$, and $U(G_{\mathrm{X1}} \cap \mathrm{avoid}\,Q') \ge 1/\sqrt{2} - 1/4 - o(1) > 0.45$ for $K \ge K_0$. Any counterexample to MS or MS♮ (for $K \ge K_0$) must have $\log\log T \gg (\log H)^{c'} \frac{\log\log\log H}{\log\log H}$, right near X1's scale $T \mid M_{Z_1}$ ($\log\log T \sim \log Z_1$).
4. **[CHECKED] Exact and complete-model numerics for $K = 3, 4, 5$:**
   - Reproduces `U(G)/Pi ≈ 0.71–0.74` for $\Lambda \le 96$, $K = 3$ (verified exact global optima at $\Lambda = 12, 24$; exact streamed evaluations up to $\Lambda = 720$, reaching `0.6533`).
   - Extending to $\Lambda = 720{,}720$ ($203$ primes $\le 10^6$) and to **all** head primes $d_p \le Z$ ($p \le 10^6$) up to $Z = 250$ ($275$ primes), $U(G)/\Pi$ **plateaus cleanly**: at **$0.554$** for $K = 3$ (`0.5626` at $Z=120$, `0.5538` at $Z=180$, `0.5541` at $Z=250$), at **$0.800$** for $K = 4$ (`0.7998` at $Z=120$, `0.7999` at $Z=250$), and at **$0.919$** for $K = 5$ ($\Lambda = 720{,}720$).
   - The drop for $K = 3$ from `0.71` to `0.554` is completely explained: dense primes ($p \le 80$) freeze at `0.690` by $d \le 40$, while sparse even-order head primes exploit the codimension-2 cancellation locus $C_{d,r}$ (density $\sim c(d)/d^2$), whose marginal drops decay as $\sim 0.5(\log Z)/Z^2$ (integrable).
   - In the X1 head-dividing regime ($d_q \mid M_Z$, $d_q > Z$), both greedy and ratio-adversarial joint head+middle optimization give $U(\mathrm{avoid}\,Q' \mid G)/\Pi(Q') \to 1$ monotonically (`0.887 → 0.990` at $K=3$, `0.965 → 0.9988` at $K=4$ for $Z = 12 \to 80$; exact joint optimization on $\Lambda \le 240$ rises to `0.9902`).
5. **[PROVED + CHECKED] Precise analytic barrier in the X1 regime:** At depth $2$ ($\gcd(d_1, d_2)=1$, $d_q = d_1 d_2$), $U(B_q \cap B_{p_1} \cap B_{p_2})$ is a bilinear inner-product count over $X_1 \times X_2 \subset H_1^K \times H_2^K$ with $|X_1||X_2| < d_q^K < q^K$, strictly below the $q^K$ threshold of generic Cauchy–Schwarz/spectral bilinear bounds. Also, exact containment $B_{p_1} \cap B_{p_2} \subset B_q$ ($U(B_q \mid B_{p_1} \cap B_{p_2}) = 1$) actually occurs for sparse primes (verified exactly for $(3, 127 \to 43)$ at $K=3$), proving that any proof of MS♮ in the head-dividing regime must control the alternating sieve cancellation of $\mathbf{1}_G = \prod_{p \in P_{\mathrm{head}}}(1 - \mathbf{1}_{B_p})$ globally.

---

## 1. Setup and Notation

Fix $K \ge 1$, $0 < c' < 1$, $\eta > 0$, $A > 0$, $C > 0$. Set $H = \log_2 n$ and $Z_1 = \exp((\log H)^{c'})$. For any odd prime $r$, write $d_r = \operatorname{ord}_r(2)$ and, for a chosen target $t_r \in \mathbb{F}_r$ (equivalently forbidden residue $r_r \equiv n - t_r \pmod r$),
$$B_r = \left\{a \in (\mathbb{Z}/L\mathbb{Z})^K : \sum_{i=1}^K 2^{a_i} \equiv t_r \pmod r\right\}, \qquad E_r = B_r^c,$$
where $L = \operatorname{lcm}(M, T)$, $M = \operatorname{lcm}_{p \in P_{\mathrm{head}}} d_p$, $T = \operatorname{lcm}_{q \in Q'} d_q$, and $U$ is the uniform probability measure on $(\mathbb{Z}/L\mathbb{Z})^K$.

The head primes $P_{\mathrm{head}}$ are odd primes $p$ with $d_p \le Z_1$, defining the head-sieve survivor event $G = \bigcap_{p \in P_{\mathrm{head}}} E_p$. The dense middle primes $Q'$ are odd primes $q \in (Z_1, H^{10\eta})$ with $d_q \in (\max(Z_1, q^{1/10}), H^\eta)$. All selected primes obey the bit-cost constraint $\prod_{p \in P_{\mathrm{head}}} p \cdot \prod_{q \in Q'} q \le 2^{AH}$. Write $\Pi(S) = \prod_{r \in S} (1 - 1/r)$.

---

## 2. [PROVED] Counterexample to MS♮ (Head-Survivor Lower Bound) for $K = 2$

**Theorem 2.1 [PROVED].** *For $K = 2$, $0 < c' < 1$, and all sufficiently large $H$, there exists an admissible head set $P_{\mathrm{head}}$ of size $J = \lfloor \log_2 Z_1 \rfloor$ with $\prod_{p \in P_{\mathrm{head}}} p < 2^{Z_1 + \log_2 Z_1} = 2^{o(H)}$ and targets $t_p = 0$ (equivalently $r_p = 0$ for $n \equiv 0 \pmod{\prod p}$) such that the head-sieve survivor event $G = \bigcap_{p \in P_{\mathrm{head}}} E_p$ satisfies*
$$U(G) = 2^{-J} \asymp \frac{1}{Z_1}, \qquad \Pi(P_{\mathrm{head}}) > 0.419, \qquad \frac{U(G)}{\Pi(P_{\mathrm{head}})} < 2.4 \cdot 2^{-J} \asymp \frac{1}{Z_1} \to 0.$$
*In particular, the dimension-one head-survivor lower bound $U(G) \ge c \Pi(P_{\mathrm{head}})$ of MS♮ fails exponentially in $\log Z_1$ for $K = 2$ (and for $K = 1$, Erdős's 1950 covering $\{3, 5, 7, 13, 17, 241\}$ at $\Lambda = 24$ already yields $U(G) = 0$ with $\Pi = 0.3955$).*

*Proof.* For each $j = 1, 2, \dots, J := \lfloor \log_2 Z_1 \rfloor$, choose any prime divisor $p_j$ of the Fermat number $F_{j-1} = 2^{2^{j-1}} + 1$.

1. Since $2^{2^{j-1}} \equiv -1 \pmod{p_j}$ and $p_j$ is odd, we have $2^{2^j} \equiv 1 \pmod{p_j}$ while $2^{2^{j-1}} \not\equiv 1 \pmod{p_j}$, so $d_{p_j} = 2^j \le Z_1$. Distinctness of orders guarantees distinctness of primes $p_1, \dots, p_J$.
2. The bit cost satisfies $\log_2 \prod_{j=1}^J p_j \le \sum_{j=1}^J \log_2(2^{2^{j-1}} + 1) < \sum_{j=1}^J (2^{j-1} + 1) = 2^J - 1 + J < Z_1 + \log_2 Z_1 = o(H)$.
3. With $t_{p_j} = 0$,
   $$2^{a_1} + 2^{a_2} \equiv 0 \pmod{p_j} \iff 2^{a_1 - a_2} \equiv -1 \equiv 2^{2^{j-1}} \pmod{p_j} \iff a_1 - a_2 \equiv 2^{j-1} \pmod{2^j}.$$
   By induction on $j = 1, \dots, J$, avoiding $a_1 - a_2 \equiv 2^{j-1} \pmod{2^j}$ on the prior survivor set $\{a_1 \equiv a_2 \pmod{2^{j-1}}\}$ leaves precisely $\{a_1 \equiv a_2 \pmod{2^j}\}$. Thus $G = \{(a_1, a_2) \in (\mathbb{Z}/2^J\mathbb{Z})^2 : a_1 \equiv a_2 \pmod{2^J}\}$, giving $U(G) = 2^{-J}$ exactly.
4. Since $d_{p_j} = 2^j \mid (p_j - 1)$, we have $p_j \ge 2^j + 1$ for every $j \ge 1$. Hence
   $$\Pi(P_{\mathrm{head}}) = \prod_{j=1}^J \left(1 - \frac{1}{p_j}\right) > \prod_{j=1}^\infty \left(1 - \frac{1}{2^j + 1}\right) = 0.419422\ldots$$
   (Using the actual prime factors for $j \le 8$ and Lucas's congruence $p_j \equiv 1 \pmod{2^{j+2}}$ for $j \ge 6$, $\Pi(P_{\mathrm{head}}) > 0.4987$ for all $J$.) $\blacksquare$

**Remark (Why $K = 2 \to K \ge 3$ is a sharp structural threshold) [PROVED / HEURISTIC].**
At $K = 2$, $2^{a_1} + 2^{a_2} \equiv 0 \pmod{p_j}$ is shift-invariant and codimension $1$ ($\Delta = a_1 - a_2 \equiv d/2 \pmod d$), so each dyadic step kills half of the previous diagonal. For $K \ge 3$, every algebraic cancellation locus has codimension $\lceil K/2 \rceil \ge 2$:
- For $K = 3$ and even $d_p = d$, $t_p = 2^r \pmod p$ hits the locus $C_{d,r} = \{\exists \{i,j,k\}: a_i - a_j \equiv d/2 \pmod d,\; a_k \equiv r \pmod d\}$ of unconditional density $(3d - 2)/d^3 \approx 3/d^2$.
- For $K = 4$ and even $d_p = d$, $t_p = 0 \pmod p$ hits the pairing locus $\{a_i - a_j \equiv d/2,\; a_k - a_\ell \equiv d/2 \pmod d\}$ of unconditional density $\approx 3/d^2$ (and all tuples with an odd number of even exponents escape the entire Fermat $t = 0$ chain).

Because $\sum_{j \ge 1} 2^{-\lceil K/2 \rceil j} < \infty$ for $K \ge 3$, the telescoping Fermat mechanism halts at a positive constant for all $K \ge 3$.

---

## 3. [PROVED] Pure-Clique and Extended Joint-Period Theorem (MS and MS♮)

### 3.1. Arithmetic Bound on the Reciprocal Mass of a Clique

**Lemma 3.1 [PROVED].** *Let $T \ge 3$ be a positive integer, $Z_1 = \exp((\log H)^{c'})$ ($0 < c' < 1$), $D_{\max} = H^\eta$ ($\eta > 0$), and $Q'$ be any set of primes $q$ satisfying $d_q = \operatorname{ord}_q(2) \mid T$ and $Z_1 < d_q \le D_{\max}$. Then:*
1. *(Pure-clique regime $T \le H^\eta$):* For all sufficiently large $H$,
   $$\sum_{q \in Q'} \frac{1}{q} \le \exp\!\Big(-(c' - o(1))(\log H)^{c'}\Big).$$
2. *(Extended joint-period regime):* Fix any $C > 0$ and $\varepsilon_0 > 0$. Whenever $T$ satisfies
   $$\log(2\log T) \le \frac{(\log H)^{c'} \log\log\log H}{(1 + C c' + 2\varepsilon_0)\log\log H},$$
   we have $\sum_{q \in Q'} \frac{1}{q} = o((\log Z_1)^{-C})$ as $H \to \infty$.

*Proof.* Partition $Q'$ by $d = d_q$. Fix a divisor $d \mid T$ with $Z_1 < d \le D_{\max}$, and list the primes in $Q'$ with $d_q = d$ as $q_1 < q_2 < \dots < q_m$.
- Since $d = \operatorname{ord}_{q_j}(2) \mid (q_j - 1)$, each $q_j = k_j d + 1$ for distinct positive integers $1 \le k_1 < \dots < k_m$, so $k_j \ge j$.
- Since $q_1, \dots, q_m$ are distinct prime divisors of $2^d - 1$ and each $q_j > d$, we have $d^m < \prod_{j=1}^m q_j \le 2^d - 1 < 2^d$, hence $m < d / \log_2 d \le d$ (for $d \ge 2$).
- Therefore,
  $$\sum_{\substack{q \in Q' \\ d_q = d}} \frac{1}{q} = \sum_{j=1}^m \frac{1}{k_j d + 1} < \frac{1}{d}\sum_{j=1}^m \frac{1}{j} \le \frac{1 + \log m}{d} \le \frac{1 + \log D_{\max}}{d}.$$

Summing over all divisors $d \mid T$ with $d > Z_1$:
$$\sum_{q \in Q'} \frac{1}{q} \le (1 + \eta\log H) \sum_{\substack{d \mid T \\ d > Z_1}} \frac{1}{d}. \tag{3.1}$$

For any $\alpha \in (0, 1)$, let $\gamma = 1 - \alpha \in (0, 1)$. By Rankin's trick,
$$\sum_{\substack{d \mid T \\ d > Z_1}} \frac{1}{d} \le Z_1^{-\alpha} \sum_{d \mid T} d^{-\gamma} = Z_1^{-\alpha} \prod_{p^e \| T} \left(\sum_{j=0}^e p^{-j\gamma}\right) \le Z_1^{-\alpha} \prod_{p \mid T} \frac{1}{1 - p^{-\gamma}}.$$
Let $k = \omega(T)$ and let $r_1 < r_2 < \dots < r_k$ be the first $k$ primes. Since $p_i \ge r_i$ for each $i$, we have both $\theta(r_k) = \sum_{i=1}^k \log r_i \le \log T$ and $\prod_{p \mid T} (1 - p^{-\gamma})^{-1} \le \prod_{p \le r_k} (1 - p^{-\gamma})^{-1}$. By Chebyshev's lower bound ($\theta(x) \ge \frac{1}{2}x$ for all $x \ge 5$), $r_k \le y := \max(3, 2\log T)$. Setting $C_\gamma := \frac{-\log(1 - 2^{-\gamma})}{2^{-\gamma}}$ (since $\frac{-\log(1-x)}{x}$ increases on $(0,1)$),
$$\log \prod_{p \le y} \frac{1}{1 - p^{-\gamma}} \le C_\gamma \sum_{p \le y} p^{\alpha - 1}. \tag{3.2}$$

We now evaluate (3.2) in two regimes using Chebyshev's upper bound $\pi(t) \le \frac{2t}{\log t}$ ($t \ge 2$):

- **Proof of (1) ($T \le H^\eta$):** Here $y \le 2\eta\log H$. Take $\alpha = c'$, $\gamma = 1 - c'$. Partial summation gives
  $$\sum_{p \le y} p^{c'-1} = \pi(y)y^{c'-1} + (1 - c')\int_2^y \pi(t) t^{c'-2}\,dt \le \frac{2y^{c'}}{\log y} + 2(1 - c')\left(\frac{y^{c'/2}}{c'\log 2} + \frac{2y^{c'}}{c'\log y}\right) \ll_{c'} \frac{y^{c'}}{\log y}.$$
  Since $y^{c'}/\log y \ll_{c',\eta} (\log H)^{c'}/\log\log H = (\log Z_1)/\log\log H = o(\log Z_1)$, (3.1)–(3.2) yield
  $$\sum_{q \in Q'} \frac{1}{q} \le (1 + \eta\log H)\exp\!\big(-(c' - o(1))\log Z_1\big) = \exp\!\Big(-(c' - o(1))(\log H)^{c'}\Big).$$

- **Proof of (2) (extended $T$):** If $y = 2\log T \le (\log Z_1)^2$, choose $\alpha = 1/2$ ($\gamma = 1/2$); then $\sum_{p \le y} p^{-1/2} \ll y^{1/2}/\log y \ll (\log Z_1)/\log\log Z_1 = o(\log Z_1)$, giving $\sum_{q \in Q'} 1/q \le (1 + \eta\log H) Z_1^{-1/2 + o(1)} = o((\log Z_1)^{-C})$.

  If $y > (\log Z_1)^2$, set $u := \frac{\log Z_1}{\log y}$ and $\alpha := \frac{\log u}{\log y}$. For sufficiently large $H$ under the hypothesis on $T$, $u \to \infty$ (in particular $u \ge e^2$) and $\alpha = \frac{\log\log Z_1 - \log\log y}{\log y} < \frac{\log\log Z_1}{2\log\log Z_1} = \frac{1}{2}$, so $\gamma = 1 - \alpha > 1/2$ and $C_\gamma < C_{1/2} = 1.7366\ldots < 1.74$. Substituting $s = \alpha\log t$ into partial summation:
  $$\sum_{p \le y} p^{\alpha - 1} \le \frac{2 y^\alpha}{\log y} + 2\int_2^y \frac{t^{\alpha-1}}{\log t}\,dt = \frac{2u}{\log y} + 2\int_{\alpha\log 2}^{\log u} \frac{e^s}{s}\,ds.$$
  Splitting the integral at $s = 1$ and $s = \frac{1}{2}\log u$ (using $u^{1/2} \le u/\log u$ for $u \ge e^2$):
  $$\int_{\alpha\log 2}^{1} \frac{e^s}{s}\,ds \le e\log\frac{1}{\alpha\log 2} \le e\log\log y, \qquad \int_{1}^{\log u} \frac{e^s}{s}\,ds \le u^{1/2} + \frac{2u}{\log u} \le \frac{3u}{\log u}.$$
  Since $-\alpha\log Z_1 = -u\log u$ and $\log\log y \le \log\log Z_1 < \log\log H$, (3.1)–(3.2) give
  $$\sum_{q \in Q'} \frac{1}{q} \le \exp\!\Big(-(1 - o(1))u\log u + \log\log H + O(\log\log Z_1)\Big).$$
  The hypothesis on $\log(2\log T) = \log y$ implies $u \ge \frac{(1 + C c' + 2\varepsilon_0)\log\log H}{\log\log\log H}$, hence $u\log u \ge (1 + C c' + \frac{3}{2}\varepsilon_0)\log\log H$ for large $H$, giving $\sum_{q \in Q'} 1/q \le (\log H)^{-Cc' - \varepsilon_0} = (\log Z_1)^{-C}(\log H)^{-\varepsilon_0} = o((\log Z_1)^{-C})$. $\blacksquare$

### 3.2. Main Pure-Clique Theorem (MS and MS♮)

**Theorem 3.2 [PROVED].** *Fix $0 < c' < 1$, $\eta \in (0, \frac{1}{20})$, $\varepsilon \in (0, \frac{1}{2} - 10\eta)$, and $C > 0$. Let $Q'$ be any set of dense middle primes whose joint period $T = \operatorname{lcm}_{q \in Q'} d_q$ satisfies either $T \le H^\eta$ or the extended bound of Lemma 3.1(2). Define the depth-1 sieve weights*
$$w^-(a) := 1 - \sum_{q \in Q'} \mathbf{1}_{B_q}(a), \qquad w^+(a) := 1.$$
*Then $w^\pm$ have sieve level $\le H^{10\eta} \le H^{1/2-\varepsilon}$, satisfy $|\lambda^\pm_d| \le 1$ and $w^-(a) \le \mathbf{1}_{\mathrm{avoid}\,Q'}(a) \le w^+(a)$ pointwise, and for **every** event $G$ (arbitrary or head-survivor) with $U(G) \ge (\log Z_1)^{-C}$:*
$$\mathbb{E}[\mathbf{1}_G w^-] = (1 - o(1))\,U(G)\,\Pi(Q'), \qquad \mathbb{E}[\mathbf{1}_G w^+] = (1 + o(1))\,U(G)\,\Pi(Q'),$$
*in each of the following unconditional regimes:*
1. *(General dense middle primes, BGK):* $K \ge K_0 := \lceil 1/\nu(1/10) \rceil$, where $\nu(1/10) > 0$ is the Bourgain–Glibichuk–Konyagin exponent for subgroups of size $\ge q^{1/10}$.
2. *(All $K \ge 3$, large-order dense primes, no BGK):* Any $K \ge 3$, all $c' \in (0, 1)$, provided $d_q \ge q^{3/4}$ for all $q \in Q'$.
3. *(All $K \ge 3$, full dense range $d_q \ge q^{1/10}$, pure clique $T \le H^\eta$, no BGK):* Any $K \ge 3$, provided $c' > 2/3$.

*In particular, in all three regimes, **MS** holds unconditionally for pure cliques (and up to the doubly exponential threshold of Lemma 3.1(2)), and **MS♮** holds conditionally on the head-only lower bound $U(G) \ge c_1 \Pi(P_{\mathrm{head}})$.*

*Proof.* By Lemma 3.1, $\Pi(Q') = \exp(-\sum_{q \in Q'} 1/q + O(Z_1^{-1})) = 1 - o(1)$, which immediately gives the $w^+$ identity. For $w^-$,
$$\mathbb{E}[\mathbf{1}_G w^-] = U(G) - \sum_{q \in Q'} U(G \cap B_q) \ge U(G) - \sum_{q \in Q'} U(B_q).$$
It suffices to show $\sum_{q \in Q'} U(B_q) = o((\log Z_1)^{-C})$:
- **Regime (1):** By Bourgain–Glibichuk–Konyagin (e.g. Kowalski, *Exponential sums over small subgroups, revisited*, Theorem 1.1), $\max_{\xi \in \mathbb{F}_q^\times} |d_q^{-1}\sum_{x \in \langle 2 \rangle_q} e_q(\xi x)| \ll q^{-\nu(1/10)}$. Additive Fourier inversion on $\mathbb{F}_q$ gives $U(B_q) = 1/q + O_K(q^{-K\nu(1/10)}) \ll_K 1/q$ for $K \ge K_0$. Thus $\sum_{q \in Q'} U(B_q) \ll_K \sum_{q \in Q'} 1/q = o((\log Z_1)^{-C})$ by Lemma 3.1.
- **Regime (2):** For $K \ge 3$ and $d_q \ge q^{3/4}$, Weil's bound $|\sum_{x \in \langle 2 \rangle_q} e_q(\xi x)| \le \sqrt{q}$ ($\xi \neq 0$) combined with Parseval $\sum_{\xi \in \mathbb{F}_q} |\sum_{x \in \langle 2 \rangle_q} e_q(\xi x)|^2 = q d_q$ gives
  $$U(B_q) \le \frac{1}{q} + \frac{1}{q}\sum_{\xi \neq 0} \left|\frac{1}{d_q}\sum_{x \in \langle 2 \rangle_q} e_q(\xi x)\right|^3 \le \frac{1}{q} + \frac{\sqrt{q}}{d_q} \cdot \frac{1}{q d_q^2}(q d_q) = \frac{1}{q} + \frac{\sqrt{q}}{d_q^2} \le \frac{2}{q}.$$
  Lemma 3.1 then gives $\sum_{q \in Q'} U(B_q) = o((\log Z_1)^{-C})$.
- **Regime (3):** For $K \ge 3$ and any prime $q$, split according to whether $d_q \ge \frac{q-1}{(q-1)^{1/4}+1}$. When $d_q \ge \frac{q-1}{(q-1)^{1/4}+1}$, Weil + Parseval as in Regime (2) gives $U(B_q) \le \frac{1}{q} + \frac{\sqrt{q}}{d_q^2} \ll \frac{1}{q}$. When $d_q < \frac{q-1}{(q-1)^{1/4}+1}$, fix $a_3, \dots, a_K$ arbitrarily and set $\mu \equiv t_q - \sum_{i=3}^K 2^{a_i} \pmod q$. The event $\mu \equiv 0 \pmod q$ occurs for at most one $a_3 \bmod d_q$ (probability $\le 1/d_q$) and then $2^{a_1} + 2^{a_2} \equiv 0 \pmod q$ has probability $\le 1/d_q$, contributing $\le d_q^{-2}$. For $\mu \not\equiv 0$, Heath-Brown–Konyagin (2000, Lemma 1; Stepanov's polynomial method for cosets $H \times (-H)$) bounds $\#\{(x, y) \in \langle 2 \rangle_q^2 : x + y = \mu\} \ll d_q^{2/3}$, giving conditional probability $\ll d_q^{-4/3}$. Hence unconditionally for every $K \ge 3$ and every prime $q$,
  $$U(B_q) \ll \frac{1}{q} + \frac{1}{d_q^{4/3}}. \tag{3.3}$$
  Using $m_d = \#\{q \in Q' : d_q = d\} < d/\log_2 d$, we have $\sum_{q \in Q'} d_q^{-4/3} \le \sum_{d \mid T, \, d > Z_1} d^{-1/3}$. Applying Rankin's trick with $\alpha = c' - 2/3 \in (0, 1/3)$ (so $\gamma := 1/3 - \alpha = 1 - c' \in (0, 1/3)$):
  $$\sum_{\substack{d \mid T \\ d > Z_1}} d^{-1/3} \le Z_1^{-\alpha} \prod_{p \le 2\eta\log H} \frac{1}{1 - p^{-(1-c')}} \le \exp\!\left(-(c' - 2/3)\log Z_1 + O_{c',\eta}\!\left(\frac{\log Z_1}{\log\log H}\right)\right) = o((\log Z_1)^{-C}).$$
  Together with Lemma 3.1(1) for $\sum_{q \in Q'} 1/q$, this gives $\sum_{q \in Q'} U(B_q) = o((\log Z_1)^{-C})$. $\blacksquare$

### 3.3. Exact CRT Fiberwise Factorization (No Lower Bound on $U(G)$)

**Proposition 3.3 [PROVED].** *Let $M = \operatorname{lcm}_{p \in P_{\mathrm{head}}} d_p$, let $T = \operatorname{lcm}_{q \in Q'} d_q$ satisfy Lemma 3.1(1) or (2), and suppose every $q \in Q'$ has residual order $r_q := d_q/\gcd(d_q, M) \ge q^\delta$ for a fixed $\delta > 0$ (for example, $\gcd(M, T) = 1$). Then for $K \ge \lceil 1/\nu(\delta) \rceil$, on **every** head fiber $a \equiv h \pmod M$ we have $U(B_q \mid a \equiv h \pmod M) = 1/q + O_\delta(q^{-K\nu(\delta)}) \ll 1/q$, and hence for **every** head-measurable event $G$ of any positive mass (no lower bound $U(G) \ge (\log Z_1)^{-C}$ needed),*
$$\mathbb{E}[\mathbf{1}_G w^-] = \big(1 - o(1)\big)\,U(G)\,\Pi(Q').$$

*Proof.* Write $a_i = h_i + M b_i$ with $b = (b_1, \dots, b_K)$ uniform on $(\mathbb{Z}/(T/\gcd(M,T))\mathbb{Z})^K$. Modulo $q \in Q'$, $2^{a_i} \equiv 2^{h_i} (2^M)^{b_i} \pmod q$ runs uniformly over the coset $2^{h_i} H_q^{(M)}$ of the subgroup $H_q^{(M)} = \langle 2^M \rangle_q$ of exact order $r_q \ge q^\delta$. Since multiplication by $2^{h_i} \in \mathbb{F}_q^\times$ permutes nonzero frequencies $\xi \in \mathbb{F}_q^\times$, BGK gives $\max_{\xi \neq 0} |r_q^{-1}\sum_{b=0}^{r_q-1} e_q(\xi 2^{h_i}(2^M)^b)| \ll_\delta q^{-\nu(\delta)}$ uniformly in $h$. Summing over $q \in Q'$ and applying Lemma 3.1 yields $U(\text{avoid } Q' \mid a \equiv h \pmod M) \ge 1 - \sum_{q \in Q'} U(B_q \mid a \equiv h \pmod M) = 1 - o(1)$ uniformly in $h$. Averaging over $h \in G$ completes the proof. $\blacksquare$

### 3.4. Supporting Head Facts and Non-Transfer of X1 to Its Own Survivor Event

**Proposition 3.4 (Head reciprocal mass) [PROVED].** *For all $Z \ge 3$,*
$$\sum_{\substack{p \text{ odd prime} \\ d_p \le Z}} \frac{1}{p} \le \log\log Z + O(1), \qquad \text{hence} \qquad \prod_{p \in P_{\mathrm{head}}} \left(1 - \frac{1}{p}\right) \ge c\,(\log Z_1)^{-1}.$$
*Proof.* Split at $p \le Z^2$ and $p > Z^2$. By Mertens' theorem, $\sum_{3 \le p \le Z^2} 1/p = \log\log(Z^2) + O(1) = \log\log Z + O(1)$. For $p > Z^2$ with $d_p \le Z$, all such primes divide $\prod_{d=1}^{\lfloor Z \rfloor} (2^d - 1) < 2^{Z^2/2 + Z}$, so their count $N$ satisfies $(Z^2)^N < 2^{Z^2/2 + Z}$, i.e., $N \ll Z^2 / \log Z$. Each contributes $< Z^{-2}$, giving $\sum_{p > Z^2,\, d_p \le Z} 1/p \ll 1/\log Z = o(1)$. $\blacksquare$

**Proposition 3.5 (X1 does not transfer directly to its own survivor event) [PROVED].** *Let $P_{\mathrm{X1}} = \{p_{\ell^{e_\ell}} : \ell \le Z_1 \text{ prime}\}$ and $Q'$ ($\sum_{q \in Q'} 1/q \le 1/4$) be the prime sets constructed in an internal note (X1), and let $G_{\mathrm{X1}} = \bigcap_{p \in P_{\mathrm{X1}}} E_p$ be its actual head-sieve survivor event for any choice of targets $t_p$. Then for every $K \ge 3$,*
$$U(G_{\mathrm{X1}}) \ge \frac{1}{\sqrt{2}} - o(1) > 0.707,$$
*and for every $K \ge K_0 := \lceil 1/\nu(1/10) \rceil$ (so that $U(B_q) = 1/q + O(q^{-K\nu})$ on $Q'$),*
$$U(G_{\mathrm{X1}} \cap \mathrm{avoid}\,Q') \ge \frac{1}{\sqrt{2}} - \frac{1}{4} - o(1) > 0.45.$$

*Proof.* For each prime $\ell \le Z_1$, $t = \ell^{e_\ell}$ is the largest power of $\ell$ at most $Z_1$, so $\ell t > Z_1$. In particular:
- If $\ell \le Z_1^{1/2}$, then $t > Z_1 / \ell \ge Z_1^{1/2}$ and $p_t > t > Z_1^{1/2}$; there are $\pi(Z_1^{1/2}) \le 2 Z_1^{1/2}/\log Z_1$ such primes, contributing $\sum_{\ell \le Z_1^{1/2}} 1/p_t \le 2/\log Z_1 = o(1)$.
- If $Z_1^{1/2} < \ell \le Z_1$, then $t = \ell$ is an odd prime and $p_\ell$ is an odd prime with $\ell \mid (p_\ell - 1)$, so $p_\ell \equiv 1 \pmod{2\ell}$ and hence $p_\ell \ge 2\ell + 1$. Thus $\sum_{Z_1^{1/2} < \ell \le Z_1} 1/p_\ell \le \frac{1}{2}\sum_{Z_1^{1/2} < \ell \le Z_1} 1/\ell = \frac{1}{2}\log 2 + o(1)$.

Now bound $U(B_{p_t})$ for any $K \ge 3$:
- If $t \ge p_t^{4/5}$, Weil + Parseval gives $U(B_{p_t}) \le \frac{1}{p_t} + \frac{p_t^{1/2}}{t^2} \le \frac{1}{p_t} + t^{-11/8}$.
- If $p_t^{3/4} \le t < p_t^{4/5}$, then $p_t > t^{5/4}$, so Weil + Parseval gives $U(B_{p_t}) \le \frac{2}{p_t} < 2 t^{-5/4}$.
- If $t < p_t^{3/4}$, (3.3) gives $U(B_{p_t}) \ll \frac{1}{p_t} + t^{-4/3} \ll t^{-4/3} \le t^{-5/4}$ (since $p_t > t^{4/3}$).

Summing the error terms over all $\ell \le Z_1$ (where every $t > Z_1^{1/2}$):
$$\sum_{\ell \le Z_1} t^{-5/4} \le \pi(Z_1^{1/2})\, Z_1^{-5/8} + \sum_{Z_1^{1/2} < \ell \le Z_1} \ell^{-5/4} = O(Z_1^{-1/8}) = o(1).$$
Because the orders $t = \ell^{e_\ell}$ are pairwise coprime, the events $E_{p_t}$ are mutually independent by CRT, giving
$$U(G_{\mathrm{X1}}) = \prod_{\ell \le Z_1} (1 - U(B_{p_t})) \ge \exp\!\left(-\sum_{\ell \le Z_1} \frac{1}{p_t} - o(1)\right) \ge \exp\!\left(-\frac{1}{2}\log 2 - o(1)\right) = \frac{1}{\sqrt{2}} - o(1).$$
Finally, for $K \ge K_0$, $U(\bigcup_{q \in Q'} B_q) \le \sum_{q \in Q'} (1/q + O(q^{-K\nu})) \le 1/4 + o(1)$, so $U(G_{\mathrm{X1}} \cap \mathrm{avoid}\,Q') \ge 1/\sqrt{2} - 1/4 - o(1) > 0.45$. $\blacksquare$

---

## 4. [CHECKED] Exact and High-Precision Complete-Model Computations

All computations were run in the exact complete model $(\mathbb{Z}/L\mathbb{Z})^K$ using exact enumeration / streaming for $\Lambda \le 720$ and exact CRT prime-power sampling on $(\mathbb{Z}/M_Z\mathbb{Z})^K$ (with optimization on $N_{\mathrm{opt}} = 5\times 10^5\text{–}10^6$ and strictly separate unbiased evaluation on fresh $N_{\mathrm{eval}} = 2\text{–}3 \times 10^6$, standard error $\le 0.0003$) for larger $\Lambda$ and $M_Z$.

### 4.1. Exact Head Minima for $K = 3$, $\Lambda \le 720$ (All Primes Dividing $2^\Lambda - 1$)

Exhaustive enumeration over all target vectors at $\Lambda = 12, 24$ confirmed that greedy + coordinate descent attains the exact global minimum (`572/1728` at $\Lambda=12$, `4048/13824` at $\Lambda=24$). Exact evaluations across $\Lambda \le 720$ reproduce the prior data point (`0.71–0.74` for $\Lambda \le 96$) and show a continuing slow decline through $\Lambda = 720$:

| $\Lambda$ | $\#\{p \mid 2^\Lambda - 1\}$ | Method | $U(G)$ | $\Pi(P)$ | $U(G)/\Pi(P)$ |
|---:|---:|---|---:|---:|---:|
| 12 | 4 | Exact global min | `0.331019` | `0.421978` | `0.784445` |
| 24 | 6 | Exact global min | `0.292824` | `0.395508` | `0.740375` |
| 30 | 6 | Exact (CD) | `0.405667` | `0.497885` | `0.814780` |
| 36 | 8 | Exact (CD) | `0.288945` | `0.380116` | `0.760148` |
| 48 | 9 | Exact (CD) | `0.279821` | `0.389328` | `0.718729` |
| 60 | 11 | Exact (CD) | `0.261241` | `0.352554` | `0.740995` |
| 72 | 12 | Exact (CD) | `0.254378` | `0.355440` | `0.715670` |
| 84 | 12 | Exact (CD) | `0.294201` | `0.389791` | `0.754765` |
| 96 | 12 | Exact (CD) | `0.276094` | `0.387305` | `0.712859` |
| 120 | 15 | Exact (CD) | `0.230119` | `0.330433` | `0.696416` |
| 144 | 17 | Exact (CD) | `0.242475` | `0.349280` | `0.694214` |
| 240 | 21 | Exact (CD) | `0.219633` | `0.325270` | `0.675232` |
| 360 | 29 | Exact (CD) | `0.197917` | `0.294831` | `0.671288` |
| 480 | 28 | Exact streamed | `0.217053` | `0.323565` | `0.670818` |
| 600 | 34 | Exact streamed | `0.223665` | `0.323924` | `0.690486` |
| 720 | 39 | Exact streamed | `0.189285` | `0.289721` | `0.653333` |

### 4.2. Large-$\Lambda$ Stabilization ($\Lambda$ up to $720{,}720$) and Factor I vs Factor II Decomposition ($K = 3, 4, 5$)

Decomposing $U(G)/\Pi = \underbrace{\prod_p \frac{1 - U(B_p(t_p))}{1 - 1/p}}_{\text{Fac1 (1-prime bias)}} \times \underbrace{\frac{U(G)}{\prod_p (1 - U(B_p(t_p)))}}_{\text{Fac2 (inter-prime corr.)}}$ on all primes $p \le 10^6$ with $d_p \mid \Lambda$ (unbiased $N_{\mathrm{eval}} = 2\text{–}3 \times 10^6$, SE $\approx 0.00025$):

| $\Lambda$ | $P(\le 10^6)$ | $\Pi$ | $K=3$ $U/\Pi$ (Fac1 / Fac2) | $K=4$ $U/\Pi$ (Fac1 / Fac2) | $K=5$ $U/\Pi$ (Fac1 / Fac2) |
|---:|---:|---:|---|---|---|
| 720 | 28 | `0.2897` | `0.6566` (`0.796` / `0.818`) | `0.8417` (`0.888` / `0.948`) | `0.9380` (`0.969` / `0.966`) |
| 2,520 | 51 | `0.2652` | `0.6472` (`0.790` / `0.821`) | `0.8385` (`0.891` / `0.942`) | `0.9327` (`0.966` / `0.964`) |
| 5,040 | 62 | `0.2603` | `0.6308` (`0.781` / `0.806`) | `0.8309` (`0.881` / `0.942`) | `0.9275` (`0.963` / `0.964`) |
| 27,720 | 93 | `0.2415` | `0.6227` | `0.8232` | `0.9269` |
| 55,440 | 110 | `0.2369` | `0.6062` | `0.8169` | `0.9229` |
| 110,880 | 120 | `0.2348` | `0.6012` | `0.8143` | `0.9238` |
| 720,720 | 203 | `0.2220` | **`0.5957`** | **`0.8124`** | **`0.9194`** |

*(By contrast, the exact $K=2$ Fermat chain drops to $U/\Pi = 0.000489$ by $\Lambda = 4096$.)*

### 4.3. Full Head Sieve $P_{\mathrm{head}} = \{p \le 10^6 : d_p \le Z\}$ up to $Z = 250$ — Plateau Confirmed

Using exact CRT sampling on $(\mathbb{Z}/M_Z\mathbb{Z})^K$ ($N_{\mathrm{eval}} = 2 \times 10^6$, SE $\le 0.0003$):

| $Z$ | $|P_{\mathrm{head}}|$ | $\Pi(P_{\mathrm{head}})$ | $K = 3$ $U(G)/\Pi$ | $K = 4$ $U(G)/\Pi$ |
|---:|---:|---:|---:|---:|
| 12 | 11 | `0.32336` | `0.70149` | `0.85395` |
| 20 | 19 | `0.28882` | `0.66091` | `0.83769` |
| 30 | 34 | `0.26518` | `0.62250` | `0.82063` |
| 50 | 60 | `0.24184` | `0.58998` | `0.80761` |
| 80 | 97 | `0.21595` | `0.57453` | `0.80339` |
| 120 | 144 | `0.19941` | `0.56259` | `0.79984` |
| 180 | 205 | `0.18452` | `0.55375` | `0.79954` |
| 250 | 275 | `0.17551` | **`0.55408`** | **`0.79991`** |

**Diagnostic mechanism for $K = 3$ [CHECKED]:** Separating primes in $d_p \le 80$ on the fresh evaluation sample shows:
- Dense primes ($p \le 80$) freeze completely at `0.6899` by $d \le 40$ (`0.6906` at $d \le 40$, `0.6899` at $d \le 80$).
- The extra drop from `0.690` to `0.554` is driven by **sparse even-order head primes** ($p \gg d_p^2$) picking $t_p = 2^r \pmod p$ and hitting the cancellation locus $C_{d,r}$ with conditional density $\approx c(d)/d^2$ ($c(d) \approx 7\text{–}11$: e.g., at $\Lambda = 360$, both $p = 168692292721$ and $p = 469775495062434961$ with $d = 360$ hit `0.000083` and `0.000081` $\approx 10.6/360^2$). Step drops per $\Delta Z = 10$ across $Z \in [10, 80]$ (`0.0599, 0.0361, 0.0187, 0.0151, 0.0081, 0.0052, 0.0039`) track $0.5\,(\log Z)/Z^2$ closely, whose tail $\int_{250}^\infty \frac{0.5\log x}{x^2}\,dx < 0.014$ explains the plateau at $\approx 0.55$ (including the few sparse primes $> 10^6$ with $d_p \le 250$ shifts this floor by only a few percent, well above $0.50$).

### 4.4. Adversarial Head + X1-Style Middle Primes ($d_q \mid M_{\mathrm{head}}$, $d_q > Z$)

1. **Exact joint coordinate descent minimizing $U(\mathrm{avoid}\,Q' \mid G)/\Pi(Q')$** on single-$\Lambda$ splits ($H = \{p \mid 2^\Lambda - 1 : d_p \le Z\}$, $M = \{q \mid 2^\Lambda - 1 : Z < d_q \mid \operatorname{lcm}(d_p : p \in H)\}$, $K = 3$, distinct primes with exact orders):
   - $\Lambda = 12, Z = 4$: `0.9643`; $\Lambda = 24, Z = 8$: `0.9509`; $\Lambda = 48, Z = 16$: `0.9773`; $\Lambda = 72, Z = 24$: `0.9836`; $\Lambda = 96, Z = 32$: `0.9887`; $\Lambda = 120, Z = 30$: `0.9864`; $\Lambda = 180, Z = 36$: `0.9870`; $\Lambda = 240, Z = 48$: **`0.9902`**.
2. **Full $M_Z$ complete model** with all head primes ($d_p \le Z$) and up to $200$ smallest X1-style middle primes ($d_q > Z, d_q \mid M_Z$, fresh unbiased $N_{\mathrm{eval}} = 2 \times 10^6$):

| $Z$ | $|H|$ | $|Q'|$ | $\Pi(Q')$ | $K=3$ $\frac{U(\mathrm{avoid}\,Q'\mid G)}{\Pi(Q')}$ (greedy $G$) | $K=3$ (ratio-adv. $G$, $|Q'| \le 100$) | $K=4$ (greedy $G$) |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 11 | 73 | `0.7469` | `0.88667` | `0.89195` | `0.96540` |
| 20 | 18 | 200 | `0.7185` | `0.89944` | `0.90444` | `0.97112` |
| 30 | 33 | 200 | `0.6955` | `0.94254` | `0.95190` | `0.98528` |
| 50 | 58 | 200 | `0.7033` | `0.97041` | `0.98141` | `0.99734` |
| 80 | 93 | 200 | `0.7524` | **`0.98974`** | — | **`0.99884`** |

Even under direct adversarial ratio-minimization of the head targets against X1-style middle primes whose orders divide $M_Z$, the conditional survival ratio converges steadily to $1$.

---

## 5. [PROVED + CHECKED] Precise Barrier in the X1 Transition Regime

1. **Exact location of the barrier [PROVED]:** Lemma 3.1 + Theorem 3.2 prove that **no** pure clique ($T \le H^\eta$) and **no** joint-period set $Q'$ with $\log(2\log T) \le \frac{(\log H)^{c'}\log\log\log H}{(1 + Cc' + 2\varepsilon_0)\log\log H}$ can break MS or MS♮ (for $K \ge K_0$, and for $K \ge 3$ in the stated sub-regimes). Thus any genuine obstruction must live in the doubly exponential joint-period regime $\log\log T \asymp \log Z_1$ (such as X1's $T \mid M_{Z_1} = e^{(1+o(1))Z_1}$), where $\sum_{q \in Q'} 1/q = \Theta(1)$ becomes possible.
2. **The depth-2 bilinear subgroup barrier [PROVED + CHECKED]:** In the head-dividing regime $d_q \mid M_{Z_1}$ (e.g., $q \in [Z_1^u, Z_1^v]$ with $u > 2$), consider the simplest interaction: two head primes $p_1, p_2$ with $\gcd(d_1, d_2) = 1$, $d_1, d_2 \le Z_1$, and $d_q = d_1 d_2$. By CRT, $2^{a_i} \equiv u_i v_i \pmod q$ with $u_i \in H_1$ ($|H_1| = d_1$) and $v_i \in H_2$ ($|H_2| = d_2$). Then $B_{p_1} = X_1 \times H_2^K$, $B_{p_2} = H_1^K \times X_2$, and
   $$U(B_q \cap B_{p_1} \cap B_{p_2}) = \frac{1}{d_q^K} \#\left\{(u, v) \in X_1 \times X_2 : \sum_{i=1}^K u_i v_i \equiv t_q \pmod q\right\}.$$
   - Generic bilinear Fourier / Cauchy–Schwarz bounds for $\sum_{u \in X_1, v \in X_2} e_q(\xi u \cdot v)$ over $\mathbb{F}_q^K \times \mathbb{F}_q^K$ give $\sqrt{|X_1||X_2| q^K}$, which **never** beats the trivial bound $|X_1||X_2|$ because $|X_1||X_2| \le |H_1|^K |H_2|^K = d_q^K < q^K$ always.
   - Exact pointwise failure of depth-2 quasi-independence also occurs **[CHECKED]**: Exact enumeration for $K = 3, 4$ on coprime triples $(p_1, p_2 \to q)$ with $d_q = d_1 d_2$ gives:
     - $(3[d=2], 127[d=7] \to 43[d=14])$, $K=3$: $\max U(B_{43} \mid B_3 \cap B_{127}) = \mathbf{1.0000}$ ($43\times$ over $1/43$, exact containment $B_3 \cap B_{127} \subset B_{43}$), yet $\min U(E_{43} \mid E_3 \cap E_{127})/(1 - 1/43) = 0.9891$.
     - $(17[d=8], 7[d=3] \to 241[d=24])$, $K=3$: $\max U(B_{241} \mid B_{17} \cap B_7) = 80.33/241$ ($K=4$: $35.06/241$), yet survivor ratio $= 0.9932$ ($K=4$: $0.9947$).
     - $(13[d=12], 31[d=5] \to 61[d=60])$, $K=3$ (both $13$ and $61$ primitive roots): $\max U(B_{61} \mid B_{13} \cap B_{31}) = 6.88/61$, yet survivor ratio $= 0.99941$.
   - **Consequence for proving MS♮:** Any proof of MS♮ in the X1 head-dividing regime ($d_q \mid M_{Z_1}$) cannot proceed by bounding individual inclusion-exclusion intersections $U(B_q \cap \bigcap_{p \in S} B_p)$ generically via Cauchy–Schwarz or fiberwise BGK; it must either exploit the algebraic structure of $X_1 = \{\sum 2^{x_i} \equiv t_{p_1} \pmod{p_1}\}$ inside $H_1^K$ (cross-modulus decoupling between $\mathbb{F}_{p_1}, \mathbb{F}_{p_2}$ and $\mathbb{F}_q$) or prove a global lower bound on the sieve $\mathbf{1}_G w^-$ that absorbs sparse-prime degeneracies via their tiny $O(d_p^{-\lceil K/2 \rceil})$ mass.

---

## 6. [HYPOTHESIS / HEURISTIC] Conjectural Picture for $K \ge 3$

- **[HYPOTHESIS]** For every fixed $K \ge 3$, there exists $c(K) > 0$ (numerically $\approx 0.50\text{–}0.55$ for $K=3$, $\approx 0.80$ for $K=4$, $\approx 0.91$ for $K=5$, and $1 - O(2^{-K})$ as $K \to \infty$) such that $U(G) \ge c(K)\Pi(P_{\mathrm{head}})$ for every admissible head set $P_{\mathrm{head}}$ and every choice of targets $t_p$.
- **[HEURISTIC]** For $K \ge 3$ (and certainly for $K$ sufficiently large), MS♮ holds across all dense middle sets $Q'$, including the X1 head-dividing regime $d_q \mid M_{Z_1}$; the numerical trend $U(\mathrm{avoid}\,Q' \mid G)/\Pi(Q') \to 1$ as $Z$ grows suggests that the actual survivor event $G$ exhibits essentially zero adversarial alignment with $Q'$.

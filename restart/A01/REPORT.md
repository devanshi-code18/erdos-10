# A01 report: disproof beyond congruences

Summary (final).
| Result | Label |
|---|---|
| Lemma 1: at budget k >= 3 a prime q of order d covers at most `1/q + O(d^{-4/3})` of k-term sums (budget 2, Fermat primes: `1/d`) | PROVED (cites Shkredov–Vyugin) |
| Thm 1: capacity criterion, a necessary condition for every covering + Brun–Titchmarsh construction | PROVED |
| Thm 2: Fermat-factor moduli (any residues, `log W <= o(log log n) log n`) leave >= 13.2% of k-term sums uncovered, every k >= 3 | PROVED + CHECKED |
| Thm 2', Cor 2: plus Erdős's primes {3,5,7,13,17,241} (>= 6.7%), plus one prime per order >= 2e8 | PROVED + CHECKED |
| Thm 3: identity-based (cyclotomic, Aurifeuillian) coverage densities 1, 1/4, 3/7 at k = 2, 3, 4 | PROVED + CHECKED |
| Greedy coverings, exact head minima (L <= 72: >= 25.4%), structure gain 1.3-1.7x at k >= 3 vs 13-31x at k = 2 | CHECKED |
| General barrier: modulus `>= exp(exp(c (log n)^{k-1}))` | HEURISTIC; proof reduces to (Omega) + a short-progression sieve (DEAD END now) |
| Thm 4: `#{odd n <= x : n != p + 2^a + 2^b} >> x exp(-(32/9+eta)(lll x/ll x) log x)` (DSZ: 4) | PROVED modulo DSZ, Hong (3.1), Schinzel; coordinator referee: SOUND |
| Thm 4, limsup form: constant 16/9 for an unbounded set of x | PROVED (same proof) |
| Beyond 32/9 in the DSZ framework: mass cap + forced dyadic rounding + only Aurifeuillian splittings | PROVED analysis; DEAD END unconditionally |
| GRH: constant 96/31 | HEURISTIC sketch |
No construction beats budget 3 (odd) / 4 (even). Inputs that would move things: least-prime-factor bounds for Fermat numbers, large-prime lower bounds
for `omega(Phi_d(2))`, prime distribution in `Q(zeta_k, 2^{1/k})`, (Omega), equidistribution of geometric progressions of length H modulo `m <= H^{O(1)}`.

Labels: PROVED, CHECKED (reproducible command), HEURISTIC, HYPOTHESIS, DEAD END.

## 0. Setup

- `E_j(H)` = j-subsets of `[0,H)`, `s(A) = sum_{a in A} 2^a`. `S_k(H) = union_{j<=k} E_j(H)`; `|S_k(H)| ~ C(H,k)`.
- n in `[2^{H-1}, 2^H)` is k-bad if `n - s` is not prime for all `s in S_k`, `s <= n`.
- Shift (PROVED, elementary): odd n is k-bad iff `n - 2s'` is composite or `<= 2` for all `s' in S_k`, `2s' <= n` (odd s gives even `n-s`).
  Even `n+1` is (k+1)-bad when odd n is k-bad and `n = 31 mod 32` (prior report). So the frontier is the budget-3 covering problem for odd n:
  odd 3-bad n <=> (up to O(H^3) exceptions) every `s' in S_3(H-1)` has `n - 2s'` composite. Granville–Soundararajan conjecture: finitely many odd 3-bad n.
- Class CD (covering + density; Erdős, Crocker, Pan, Ding–Sun–Zhao): odd squarefree W, residue beta, uncovered set
  `U(W,beta) = {A in S_k(H) : gcd(beta - s(A), W) = 1}`. Brun–Titchmarsh gives `>> X/W` k-bad n = beta (W) in `[X,2X]` when
  `W <= X^{1/3}` and `|U| * W/phi(W) <= c0 log X`. Pure covering CC: `U` empty and some n = beta (W) in range (forces `W <~ n` to be constructive).
- Every k-bad n has a trivial certificate (W = product of least prime factors of all n - s), so a meaningful barrier must bound W (CRT feasibility).
- Notation: q odd prime, `d = d_q = ord_q(2)`, `G = <2> in F_q^*`, `M_k(q) = max_r #{(x_1..x_k) in G^k : sum x_i = r} / d^k`.

## 1. Why budget 2 works (recap, PROVED in DSZ arXiv 2607.05357)
Fermat primes `gamma_s | F_s` with residue 0 cover all pairs with `v_2(b-a) = s`: capacity exactly `1/d`, disjoint classes, union = all but `b-a = 0 mod 2^m`.
That leaves `2K = O(log log X)` one-parameter slices `b-a = t 2^m`; each slice gets dedicated primes `q_d` (capacity `1/d` inside its slice) with `sum 1/d >= log(AK)`;
leftover `O(H/A)` pairs go to Brun–Titchmarsh. Two features are essential: (i) a prime with capacity `1/d` (residue 0, `-1 in G`), (ii) few slices.

## 2. Capacity lemma (PROVED; cites one Stepanov-method bound)
Lemma 1. (a) `M_k(q) <= M_3(q)` for k >= 3. (b) `M_3(q) <= 1/q + sqrt(q)/d^2`.
(c) Let `t = d` if d even, `t = 2d` if d odd. If `q >= 4t(t^{1/3}+1)` then `M_3(q) <= (8(t^{1/3}+1)^2 + 1)/d^2`.
(d) For every q: `M_3(q) <= 1/q + (8(t^{1/3}+1)^2 + 1)/d^2 = 1/q + O(d^{-4/3})`.
Contrast k = 2: `M_2(q) >= 1/d` whenever d is even (r = 0, `x + y = 0`).

Proof. (a) `mu^{*k} = mu^{*3} * mu^{*(k-3)}`, a probability average of translates. (b) `d^3 mu^{*3}(r) = q^{-1} sum_u S(u)^3 e(-ur/q)`, `S(u) = sum_{x in G} e(ux/q)`;
`|S(u)| < sqrt q` for `u != 0` (Gauss periods: `S(u) = m^{-1} sum_{y != 0} e(u y^m / q)`, `m = (q-1)/d`, and `|sum_y e(uy^m/q)| <= (m-1) sqrt q`);
Parseval `sum_u |S(u)|^2 = qd`. So `d^3 mu^{*3}(r) <= d^3/q + sqrt(q) d`.
(c) Shkredov–Vyugin, Cor. 1.2, in the form of Shparlinski arXiv 1301.2872 Lemma 3 (m = 2): if `q >= 4t(t^{1/3}+1)` then `#((G'+b_1) cap (G'+b_2)) <= 8(t^{1/3}+1)^2`
for a subgroup G' of order t and distinct `b_i`. Take `G' = G` (d even, `-1 in G`) or `G' = G cup -G` (d odd). Then `#{x,y in G : x+y = c} <= #(G' cap (G'+c)) <= 8(t^{1/3}+1)^2`
for `c != 0`, and `#{x+y = 0} <= d`. In `d^3 mu^{*3}(r) = sum_{z in G} #{x+y = r-z}` at most one z has `r = z`. (d) If (c) fails, `q < 4t(t^{1/3}+1)` and (b) gives
`sqrt q <= 2 sqrt(t(t^{1/3}+1)) <= 8(t^{1/3}+1)^2`. QED.

Counting. For `A` ranging over `E_k(H)`: `cov_q(r) := #{A : s(A) = r mod q} <= (H+d)^k M_k(q) / k!` (each residue mod d has `<= ceil(H/d)` preimages in `[0,H)`),
and `cov_q(r) <= H^{k-1}/k!` when `d >= H` (k-1 exponents fix the last one mod d).

## 3. Capacity criterion (PROVED)
Theorem 1. k >= 3, `H >= 2k`, W odd squarefree, any beta. With `rho_H = H^k/(k! C(H,k)) = 1 + O(k^2/H)`:
`|U cap E_k(H)| / C(H,k) >= 1 - rho_H sum_{q | W, d_q < H} (1 + d_q/H)^k M_3(q) - rho_H omega_{>=H}(W)/H`,
`omega_{>=H}(W) = #{q | W : d_q >= H} <= log_2 W / log_2(H+1)`.
Proof: union bound over q | W with the counting bounds; `q = 1 mod d_q` gives `q >= H+1` when `d_q >= H`. QED.

Corollary 1. A CD or CC construction at budget k >= 3 with `log_2 W <= C H` needs
`sum_{q | W, d_q < eps H} M_3(q) >= (1+eps)^{-k} (1 - O(C/log H)) - 8 sum_{q|W, eps H <= d_q < H} M_3(q)`.
Since `M_3(q) <= 1/q + O(d^{-4/3})`, coverage must come from (i) many small primes (`sum 1/q` large: the generic sieve regime) or (ii) many primes of small order.
No single prime has capacity `>> 1/d` as Fermat primes do at k = 2. A dedicated slice (one-parameter family `2^a c`, c fixed) is covered at rate `1/d` only for
`<= d/q + O(d^{-1/3})` of the `~H^{k-1}` slices; DSZ-type slice dedication needs `>= #slices` distinct primes.

## 4. Fermat moduli at budget 3 (PROVED)
Theorem 2. Let W be any product of distinct primes dividing Fermat numbers, beta any residue, `log_2 W <= C H`. Then
`|U cap E_3(H)| >= (delta_0 - O(C/log H) - o_{H->oo}(1)) C(H,3)`, with `delta_0 = 0.132` unconditionally, `delta_0 = 0.253` using the published primality of the
large cofactors of F_9, F_10, F_11. Same for the shifted set `{2s'}` (residues beta/2), so Fermat-type moduli give no infinite family of odd 3-bad or even 4-bad n,
with any residues and any density help. For C -> oo the bound survives while `C = o(log H)`: a Fermat-type pure covering needs `W > n^{c log log n}`.

Proof. Theorem 1 with k = 3. Exact `M_3(q)` for all Fermat factors with `d <= 128` (q = 3, 5, 17, 257, 65537, 641, 6700417, 274177, 67280421310721):
0.375, 0.2031, 0.0645, 0.0139, 0.0032, 0.00228, 0.00077, 0.00019, 0.00019. Known prime factors of F_7..F_11: Lemma 1(d).
Cofactors of F_9, F_10, F_11 (not assumed prime): their prime factors are `1 mod 2^{s+2}`, at most `bits/(s+2)` of them, each bounded by Lemma 1(d).
`s >= 12`: at most `(2^s+1)/(s+2)` prime factors, each `= 1 mod 2^{s+2}`; `sum_{q | F_s} 1/q <= (1 + ln m_s)/2^{s+2}`; structured part by Lemma 1(d). Tail <= 0.0607.
Total <= 0.868. Primes with `d >= sqrt H` contribute `o(1)` (tail of a convergent series) even with the factor `(1+d/H)^3 <= 8`. QED.
CHECKED: `python3 exp/fermat_capacity.py` (sympy for primality of the listed factors; prints every term).

Theorem 2 holds verbatim for every budget k >= 3 (`M_k <= M_3`).

Theorem 2' (Erdős's covering primes plus the Fermat engine, PROVED + CHECKED). Let `P_E = {3,5,7,13,17,241}` (Erdős's covering set for one power).
If every prime of W lies in `P_E` or divides a Fermat number, `log_2 W <= C H`, residues arbitrary, then
`|U cap E_3(H)| >= (0.0673 - O(C/log H) - o(1)) C(H,3)` (0.189 with published cofactor primality).
Proof. Head: orders divide 24; residues mod 24 of a uniform 3-set are uniform on `(Z/24)^3` up to O(1/H); the exact minimum over all residue choices of the
uncovered share of `(Z/24)^3` is 4048/13824 = 0.2928 (CHECKED: exhaustive `python3 exp/head_min.py 24 3 5 7 13 17 241`, branch-and-bound
`python3 exp/head_bb.py 24 3 7 5 17 13 241` agrees). Tail: Fermat factors other than 3, 5, 17 have capacity <= 0.8679 - 0.6426 = 0.2253
(0.1043 with primality). Subtract. QED.
So the k = 1 covering and the k = 2 Fermat engine together cannot reach budget 3.

Exact head minima (periodic model, all primes of order dividing L, CHECKED with `exp/head_bb.py`): L = 12 {3,5,7,13}: 0.3310; L = 24: 0.2928;
L = 36 {3,5,7,13,19,37,73,109}: 0.2889; L = 48 {3,5,7,13,17,97,241,257,673}: 0.2798; L = 60 (all 11 primes; 1321 by union bound): >= 0.2593; L = 72 (12 primes; 38737 by union bound): >= 0.2540. Random residues give `prod(1-1/q)` = 0.396 (L = 24): optimal residues gain a factor 1.35 only.

Corollary 2 (PROVED). Theorem 2' persists if W may also contain primes q with `d_q >= D`, `q >= d_q^2`, at most one per order, where
`D = 2*10^8` (unconditional) or `D = 9*10^6` (with cofactor primality): their capacity is `<= sum_{d>=D} (d^{-2} + (8((2d)^{1/3}+1)^2+1)/d^2) <= 38 D^{-1/3}`.
This contains the Ding–Sun–Zhao second stage (one Stewart prime per order) whenever its orders are `>= D`.

Conditional form (HYPOTHESIS => PROVED implication). (Omega) `omega(Phi_d(2)) <= d^{1/3-eta}` for large d. (GI) generic independence: for odd W with
`log_2 W <= H^{10}` and any beta, `|U cap E_3(H)| >= c C(H,3) exp(-C sum_{q|W} (M_3(q)-1/q)^+) prod_{q|W}(1-1/q)`.
Omega makes the structured sum bounded; GI then gives `|U| >> H^3 / log log W`, so a CD construction (`|U| <= C'H`) needs `W >= exp(exp(c (log n)^2))`.
6c is evidence for GI (optimal residues beat independence by a bounded factor); Omega is the standard expectation (`omega(Phi_d(2)) ~ log d` on average).

## 5. Algebraic coverage: cyclotomic and Aurifeuillian identities (PROVED)
Call A (min element `a_0`) algebraically covered if `Phi_d(x) | f_A(x) = sum_{a in A} x^{a-a_0}` in Z[x] for some d; then `n = 0 mod Phi_d(2)` covers A for every exponent
pattern in the family, with d growing with the exponents. Theorem 3. The density of algebraically covered sets in `E_k(H)` tends to
`c_2 = 1`, `c_3 = 1/4`, `c_4 = 3/7`.
Proof. `Phi_d | f_A` iff `f_A(zeta_d) = 0` (f_A in Z[x], Galois). k=2: `1 + zeta^t = 0` for `d = 2^{v_2(t)+1}`. k=3: `1 + a + b = 0`, `|a|=|b|=1` forces `{a,b} = {w, w^2}`,
w a primitive cube root of 1; with `u, v` the gaps, `g = gcd(u,v)`, this holds for some d iff `3 | u/g + v/g`; coprime pairs are equidistributed over the 8 nonzero classes
mod 3, two of which qualify: 1/4. k=4: four unit vectors with zero sum form two antipodal pairs, so A is covered iff some perfect matching of A has equal 2-adic
valuations of its two differences. Split by parity: 2+2 always qualifies (cross matching, both differences odd), 3+1 never, 4+0 recurses:
`c_4 = 6/16 + (2/16) c_4 = 3/7`. CHECKED: `python3 exp/cyclo_density.py` (claims match direct root-of-unity evaluation for all gaps < 24 resp. 14; Monte Carlo 0.2508, 0.4277).
Aurifeuillian identities add nothing: an Aurifeuillian factor `A_d(w)` of `Phi_d(2w^2)` dividing `f_A(2w^2)` in Z[w] forces `f_A(zeta_d^j) = 0` at its roots, hence `Phi_d | f_A`.
Perfect-power targets `n = x^m`: `x^m - s` is reducible in Q[x] iff s is a p-th power (p | m) (Capelli; `-4y^4` impossible for s > 0); perfect powers in `E_3(H)` are `O(H^2)`
(Szalay 2002, equations `2^a+2^b+1 = y^2` and higher powers; cited, not re-derived), a vanishing fraction.

## 6. Computations (CHECKED)
6a. Greedy covering capacity (`python3 exp/greedy.py k H 20000 1000000 2H`): lazy greedy over all primes <= 2e4 and all primes <= 1e6 of order <= 2H, maximizing newly covered
elements of `S_k(H)` per bit; bits = `log_2 W`.

| k | H | bits/H to leave <= H uncovered | bits/H for full cover | uncovered fraction after 8H bits |
|---|---|---|---|---|
| 2 | 30, 60, 100, 150, 200, 250 | 0.75, 0.78, 0.56, 0.38, 0.39, 0.30 | 2.77, 2.26, 1.79, 1.51, 1.62, 1.52 | 0 |
| 3 | 20, 30, 45, 60, 75, 90 | 22.7, 41.5, 75.5, 119.3, 168.7, 233.6 | 27.8, 47.1, 81.6, 126.0, 176.0, 243.2 | 0.099, 0.101, 0.097, 0.101, 0.096, 0.095 |
| 4 | 15, 20, 25, 30 | 55.1, 110.8, 189.0, 296.9 | 60.7, 117.2, 196.3, 305.1 | 0.164, 0.166, 0.162, 0.160 |
| 5 | 14, 18 | 114.9, 263.8 | 124.9, 275.3 | 0.196, 0.199 |

At k = 2 the needed modulus is `< n` and shrinking relative to n. At k = 3, bits/H grows like `H^{1.55}` (H = 20..90); the uncovered fraction after
spending `W = n^8` is flat in H (~10%), and the tail of the greedy assigns about one prime per remaining element (trivial certificates, `log W ~ |U| log |U|`).
Greedy is not optimal; the gap between k = 2 and k = 3 is two orders of magnitude and widening.
6c. Structure gain (`python3 exp/structure_gain.py <greedy file> k H B trials`): same primes as greedy (bit budget B), greedy residues vs random residues.

| k | H | B | primes | uncovered, greedy residues | uncovered, random residues | prod(1-1/q) |
|---|---|---|---|---|---|---|
| 1 | 60 | 30 | 7 | 0 | 0.348 | 0.360 |
| 2 | 100 | 50 | 8 | 0.0275 | 0.353 | 0.360 |
| 2 | 100 | 100 | 15 | 0.0097 | 0.306 | 0.296 |
| 3 | 45 | 45 | 11 | 0.200 | 0.289 | 0.299 |
| 3 | 45 | 180 | 32 | 0.127 | 0.221 | 0.227 |
| 4 | 25 | 100 | 20 | 0.200 | 0.258 | 0.253 |

Choosing residues cleverly gains a factor 13-31 at k = 2 (covering-system phenomenon) and only 1.3-1.7 at k >= 3: random residues behave like
independent sieving (`prod(1-1/q)`), and clever residues cannot escape it.
6b. Zero-residue Mersenne moduli (`python3 exp/zero_res.py T`): fraction of normalized pairs `0<u<v<T` with `gcd(1+2^u+2^v, 2^T-1) = 1`:
T = 64: 0.522, 256: 0.504, 720: 0.279, 840: 0.294, 1260: 0.296, 2520: 0.269, 5040: 0.259. Budget 2 analogue (`gcd(1+2^t, 2^T-1) = 1`): 0 for T = 2^m.
Mersenne targets `n = 2^T - 1` inherit exactly this: `gcd(n - s, n) = gcd(s, n)`.

## 7. The barrier statement of the brief: status
"Any disproof in class C needs infinitely many primes, and then the CRT modulus exceeds n."
- Infinitely many primes: PROVED for k >= K (prior uniform congruence avoidance A(K)); at k = 3 equivalent to A(3) (open; prior: checked for primes <= 1e4 and prime-power orders).
- "then the modulus exceeds n": REFUTED as a general implication at k = 2 (DSZ: infinitely many primes, `W <= n^{1/3}`). PROVED at k = 3 for Fermat-type moduli
  (Theorem 2: needs `W > n^{c log log n}`). PROVED necessary condition for all CD constructions (Theorem 1). Open in general.
- HEURISTIC (generic regime): if, beyond a structured part of capacity `kappa_k < 1`, primes act independently, `|U|/|E_k| ~ prod_{q|W}(1 - 1/q) >> 1/log(max q)`;
  `|U| <= c log X` forces `log max q >> H^{k-1}`, i.e. `W >= exp(exp(c (log n)^{k-1}))`. Consistent with 6a.
- DEAD END for a general proof: the generic regime needs a pointwise sieve lower bound for `s(A) mod m`, `A in E_k(H)`, m a product of primes up to `n^{O(1)}`.
  For `ord_m(2) >> H` this needs incomplete sums `sum_{a<H} e(u 2^a/m)` of length far below the period; current bounds reach only primes up to `(log H)^B`
  (prior bounded-exponent sieve). Any general theorem here would be a new equidistribution result for very short geometric progressions.

Roadmap for a general proof (what is missing, precisely). Split the primes of W at `H^{1+eps}`.
(i) Primes `q >= H^{1+eps}`: their `1/q` mass is `<= omega(W) H^{-1-eps} -> 0`; their structured mass is `sum 13 d_q^{-4/3}`, which is `o(1)` under
(Omega) `omega(Phi_d(2)) <= d^{1/3-eta}` (PROVED implication via Theorem 1), but unconditionally the worst case (many primes of one small order) is not excluded.
(ii) Primes `q < H^{1+eps}`: need a sieve lower bound for `s(A) mod m`, `A in E_3(H)`, with moduli m up to `H^{O(1)}` whose orders exceed H, i.e.
equidistribution of a geometric progression of length H modulo m with period up to `H^{O(1)}`. Known bounds cover only primes up to `(log H)^B` (prior report).
So the general barrier at budget 3 reduces to (Omega) plus a short-progression sieve; neither is available.

## 7b. Model count (HEURISTIC) and where the dividing line sits
Granville-type model: n - s prime with probability `S_z(n-s)/log n`, `S_z(m) = 1_{(m,P(z))=1} prod_{q<=z}(1-1/q)^{-1}`. Then
#{odd k-bad n <= X} ~ sum_n exp(-L_k(n)), `L_k(n) = sum_{s' in S_k(H)} S_z(n-2s')/log n = |U_z(n)| prod(1-1/q)^{-1} / log n`.
Odd 2-bad: generic n has `L ~ H`, giving `X^{1-c}` (DSZ realize `X^{1-o(1)}` by making `L = O(1)` on a class of density `X^{-o(1)}`).
Odd 3-bad: if `|U_z(n)| >> |S_3(H)|/log z` uniformly in n (what 6a-6c and Thm 1-2 indicate), `L >> H^2` and the sum converges: finitely many.
The prime 2 converts even (k+1)-bad into odd k-bad (`n - 1 - 2s'`), so the dividing line is odd budget 2 / even budget 3, matching the known
constructions (any working k is >= 4) and the Granville–Soundararajan prediction (4 works).

## 7d. Pivot: the budget-2 constant (strongest construction my angle still reaches)
Ding–Sun–Zhao: `N(x) >> x exp(-(4+eta) (log log log x / log log x) log x)` for odd n not `p + 2^a + 2^b` (hence even n needing 4 powers).
Anatomy (PROVED by re-derivation): the 4 is 2 x 2. Factor 2 (rounding): Fermat levels come in powers of two, so the slice count `S = H/2^m` can only be
placed in `(S_max/2, S_max]`. Factor 2 (cost): mass `sum_{d<=M} 1/d = log M` costs `log_2 W_1 ~ sum phi(d) ~ M^2` bits, so `log cost = 2 log M`.
Capacity theory (Section 3) shows the slice dedication is forced: a prime serves one slice at rate `1/d`, all others at rate `~1/q`.
Theorem 4 (PROVED modulo cited inputs; full proof in PROOFS.md): `N(x) >>_eta x exp(-(32/9 + eta)(log log log x / log log x) log x)`.
For `d = 4m`, m odd, the Aurifeuillian halves of `Phi_d(2)` are `N(1 - (+-(1+i))^m)` in Z[i]; Hong's Stewart-type theorem for degree-2 algebraic numbers
(arXiv 2204.01858, no norm +-1 hypothesis) gives each half a primitive prime `>= m exp(0.0001 log m/log log m)`. Two primes of order d at total cost
`< d` raise the harmonic mass to `(9/8) log M`; the rest of the DSZ argument is unchanged. CHECKED: halves identity and orders for odd m < 80
(`exp/aurif_gauss.py`); empirical sizes of the second primes for d <= 180 (`exp/aurif_check.py`).

Beyond 32/9 (analysis, PROVED within the DSZ framework; DEAD END unconditionally). (a) Mass is capped: dedicated mass is proportional to
`log(cost)`, and `cost <= x` forces total mass `<= (9/16 + o(1)) log log x` from structured primes, whatever loss one accepts; hence `S <= S_max` slices.
(b) Rounding is forced: covering a full Fermat level s needs a prime of order `2^{s+1}` (a factor of F_s; every odd `t' = 1, p` must be hit), any partial
cover of a level by primes of order `2^{s+1} e` costs `>= 2^s phi(e)` for a `1/(2e)` share; without upper bounds for the least prime factor of `F_s`
the cost is `2^s` and `S = H/2^m` is dyadic. (c) Extra large primitive primes need rational algebraic splittings of `Phi_d(2)`; for base 2 the only one is
Aurifeuillian (`d = 4 mod 8`), already used. What would help: least-prime-factor bounds for Fermat numbers (constant -> 16/9), lower bounds for
`omega(Phi_d(2))` with large primes, or prime distribution in Kummer fields `Q(zeta_k, 2^{1/k})` (GRH sketch: 96/31).

## 7c. Hostile-referee notes
- Lemma 1(c) is quoted from Shparlinski arXiv 1301.2872 Lemma 3 (m = 2), derived there from Shkredov–Vyugin Cor. 1.2; constants not re-derived here.
- Theorem 2 uses complete factorizations of F_5..F_8 and the listed factors of F_9..F_11; their cofactors enter only through a count bound.
- All theorems concern `E_3(H)` (exactly three terms), a lower bound for the uncovered part of `S_3(H)`; the shifted set `{2s'}` is identical with residues beta/2.
- "o(1)" terms depend only on H (tails of convergent series beyond `d = sqrt H`), never on n otherwise; W may have any number of primes subject to `log_2 W <= CH`.
- Nothing here bears on primes: every statement is about covering certificates. A k-bad n need not have small-prime structure at all (all n - s could be
  composites with large factors); the barrier is for constructions, not for existence.

## 8. Constructions outside the class at budget 4 or 5
None found. Every k-bad n is a covering certificate, so "outside congruences" means non-CRT-constructive; the only identity-based mechanisms (cyclotomic,
Aurifeuillian, perfect powers) cover `c_3 = 1/4`, `c_4 = 3/7` at most (Theorem 3) and must be completed by congruences, where Theorems 1-2 and 6a apply.

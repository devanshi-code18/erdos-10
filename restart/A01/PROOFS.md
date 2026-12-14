# A01 proofs (referee version)

Notation: `E_k(H)` = k-subsets of `{0,...,H-1}`; `s(A) = sum_{a in A} 2^a`. q odd prime, `d = ord_q(2)`, `G = <2> <= F_q^*`, `mu` uniform on G,
`M_k(q) = max_r mu^{*k}(r)`. For W odd squarefree and an integer beta, `U = {A : gcd(beta - s(A), W) = 1}`.

## Lemma 1 (capacity)
(a) `M_k(q) <= M_3(q)` for `k >= 3`.
(b) `M_3(q) <= 1/q + sqrt(q)/d^2`.
(c) Put `t = d` (d even) or `t = 2d` (d odd). If `q >= 4t(t^{1/3}+1)`, then `M_3(q) <= (8(t^{1/3}+1)^2 + 1)/d^2`.
(d) Always `M_3(q) <= 1/q + (8(t^{1/3}+1)^2 + 1)/d^2`.

Proof. (a) `mu^{*k}(r) = sum_x mu^{*(k-3)}(x) mu^{*3}(r-x) <= M_3(q)`.
(b) For `u in F_q`, `S(u) = sum_{x in G} e(ux/q)`. Orthogonality: `d^3 mu^{*3}(r) = q^{-1} sum_u S(u)^3 e(-ur/q)`. The `u = 0` term is `d^3/q`.
For `u != 0`, with `m = (q-1)/d`, `S(u) = m^{-1} sum_{y in F_q^*} e(u y^m/q)` and `sum_{y in F_q} e(u y^m / q) = sum_{chi^m = 1, chi != 1} chi-bar(u) tau(chi)`,
so `|S(u)| <= ((m-1) sqrt q + 1)/m < sqrt q`. Parseval: `sum_u |S(u)|^2 = q d`. Hence `|d^3 mu^{*3}(r) - d^3/q| <= q^{-1} max_{u!=0}|S(u)| * q d <= sqrt(q) d`.
(c) Cited input (Shkredov–Vyugin 2012, Cor. 1.2; stated as Lemma 3 with m = 2 in Shparlinski, arXiv 1301.2872): for a subgroup `G'` of order t with
`q >= 4t(t^{1/3}+1)` and distinct `b_1, b_2 in F_q^*`, `#((G'+b_1) cap (G'+b_2)) <= 8(t^{1/3}+1)^2`.
Let `G' = G` if d is even (then `-1 = 2^{d/2} in G`), `G' = G cup (-G)` (order 2d) if d is odd. For `c != 0`:
`#{(x,y) in G^2 : x + y = c} = #{x in G : c - x in G} <= #(G' cap (c - G')) = #(G' cap (G' + c))`, which equals `#((G'+b) cap (G'+b+c))` for any b with
`b, b+c != 0` (exists, q >= 5). So it is `<= 8(t^{1/3}+1)^2`. Also `#{x + y = 0} <= d`. Now `d^3 mu^{*3}(r) = sum_{z in G} #{(x,y) in G^2 : x+y = r - z}`;
at most one z has `r - z = 0`. So `d^3 mu^{*3}(r) <= d * 8(t^{1/3}+1)^2 + d`.
(d) If (c) applies, done. Else `q < 4t(t^{1/3}+1)`, and (b) gives `sqrt q <= 2 sqrt(t (t^{1/3}+1)) <= 8 (t^{1/3}+1)^2` (since `t^{1/2} <= 4 (t^{1/3}+1)^{3/2}`). QED.
CHECKED: `python3 exp/check_lemma1.py` (exact `M_3` <= bound (d) for all primes q < 2e5 with d <= 160; max ratio 0.32; (b) verified).

## Lemma 2 (counting)
For `r in Z`: `cov_q(r) := #{A in E_k(H) : s(A) = r mod q} <= (H + d)^k M_k(q) / k!`; and `cov_q(r) <= H^{k-1}/k!` if `d >= H`.
Proof. Ordered k-tuples of distinct exponents number `k!` per set. Each residue class mod d has `<= ceil(H/d)` members in `[0,H)`, so the ordered tuples
with `sum 2^{a_i} = r` number `<= ceil(H/d)^k * #{(i_1..i_k) in (Z/d)^k : sum 2^{i_j} = r} = ceil(H/d)^k d^k M_k(q) <= (H+d)^k M_k(q)`.
If `d >= H`, the first k-1 entries determine the last mod d, hence in `[0,H)`: `<= H^{k-1}` ordered tuples. QED.

## Theorem 1 (capacity criterion)
For `k >= 3`, `H >= 2k`, W odd squarefree, beta any integer, with `rho_H = H^k/(k! C(H,k))`:
`|U cap E_k(H)| >= C(H,k) [1 - rho_H sum_{q|W, d_q<H} (1 + d_q/H)^k M_3(q) - rho_H omega'/H]`, `omega' = #{q | W : d_q >= H} <= log_2 W / log_2(H+1)`.
Proof. `U cap E_k(H) = E_k(H) minus union_{q|W} {A : s(A) = beta mod q}`; apply Lemma 2 and Lemma 1(a). A prime with `d_q >= H` has `q = 1 mod d_q`, so `q >= H+1`. QED.

## Theorem 2 (Fermat moduli at budget >= 3)
Let `F` = set of primes dividing some Fermat number. Then `sum_{q in F} M_3(q) <= 0.8680` (CHECKED, below). For W a product of distinct primes of F
with `log_2 W <= C H`, any beta, any `k >= 3`:
`|U cap E_k(H)| / C(H,k) >= 1 - rho_H [ (1+H^{-1/2})^k * 0.8680 + 2^k tau(sqrt H) + C/log_2(H+1) ]`, `tau(y) = sum_{q in F, d_q > y} M_3(q) -> 0`.
In particular the left side is `>= 0.1320 - C/log_2(H+1) - o(1)`.
Proof. Split primes with `d_q <= sqrt H` (factor `(1 + H^{-1/2})^k`), `sqrt H < d_q < H` (factor `<= 2^k`, total `<= tau(sqrt H)`), `d_q >= H` (Theorem 1).
Bound for the sum over F: each prime factor of `F_s` has order `2^{s+1}` and is `1 mod 2^{s+2}` (s >= 2).
s <= 6 (complete factorizations): exact `M_3`. s = 7, 8: listed prime factors, Lemma 1(d). s = 9, 10, 11: listed prime factors by Lemma 1(d); the cofactor
(primality not assumed) has at most `bits/(s+2)` prime factors, each bounded by `max(Lemma 1(d) structured part, sqrt(4t(t^{1/3}+1))/d^2) + 2^{-(s+2)}`.
`s >= 12`: at most `m_s = (2^s+1)/(s+2)` prime factors (product `<= F_s`, each `> 2^{s+2}`); `sum_{q|F_s} 1/q <= sum_{j<=m_s} 1/(j 2^{s+2}) <= (1+ln m_s)/2^{s+2}`;
structured part per prime as above. Total `<= 0.8680` (0.7467 if the large cofactors of F_9, F_10, F_11 are prime, as published). `tau(y) -> 0` as the series converges. QED.
CHECKED: `python3 exp/fermat_capacity.py` (prints every term).

## Theorem 2' (adding Erdős's covering primes)
`P_E = {3,5,7,13,17,241}`. If W's primes lie in `P_E cup F`: `|U cap E_3(H)| / C(H,3) >= 0.2928 - 0.2254 - o(1) = 0.0674 - o(1)` (with `log_2 W <= CH`, `C = o(log H)`).
Proof. For `A` uniform in `E_3(H)` the vector of residues mod 24 of its ordered elements (random order) is uniform on `(Z/24)^3` up to total variation
`O(1/H)` (each residue triple has `(H/24)^3 + O(H^2)` ordered distinct preimages). Coverage by `q in P_E` depends only on that vector (orders divide 24).
Exhaustive search over all `3*5*7*13*17*241` residue choices: the uncovered share of `(Z/24)^3` is always `>= 4048/13824 = 0.29282` (CHECKED:
`exp/head_min.py`, `exp/head_bb.py`). Remaining primes: `F` minus `{3,5,17}`, capacity `<= 0.8680 - 0.375 - 0.203125 - 0.064453 = 0.2254`, Theorem 1 tail as before. QED.

## Corollary 2
Theorem 2' persists if W may also contain primes with `d_q >= D`, `q >= d_q^2`, at most one per order, with `D = 2e8` (or `9e6` assuming the cofactor
primality): their capacity is `<= sum_{d >= D} [d^{-2} + (8((2d)^{1/3}+1)^2 + 1) d^{-2}] <= 0.0653` (resp. `0.1837`).

## Theorem 3 (cyclotomic coverage)
A k-set A with minimum `a_0` is algebraically covered if `Phi_d(x) | f_A(x) := sum_{a in A} x^{a - a_0}` for some `d >= 1`. Densities in `E_k(H)` as `H -> oo`:
`c_2 = 1`, `c_3 = 1/4`, `c_4 = 3/7`.
Proof. `f_A in Z[x]`, so `Phi_d | f_A` iff `f_A(zeta_d) = 0`.
k=2: gap t: `Phi_{2^{v+1}}(x) | 1 + x^t` for `v = v_2(t)`.
k=3: gaps `0 < u < v`. If `1 + a + b = 0` with `|a| = |b| = 1` then `|1 + a| = 1`, so `a = w^{+-1}` (w = e^{2 pi i/3}) and `b = w^{-+1}`.
So `zeta_d^u, zeta_d^v` are the two primitive cube roots: `3 | d`, `e := d/3` divides u and v, `u/e = -v/e != 0 mod 3`. With `g = gcd(u,v)`, `u = g u'`, `v = g v'`:
e | g; if `3 | g/e` then `3 | u/e`, impossible; so `u/e + v/e = (g/e)(u'+v')` forces `3 | u'+v'`. Conversely `3 | u'+v'` (then `3 nmid u'`) and `e = g` work.
Density: for each g, pairs `(u', v')` coprime in a box are equidistributed over the 8 classes `!= (0,0)` mod 3 (the coprimality sieve at p = 3 removes
exactly (0,0); conditions at `p != 3` are independent of the class mod 3), and 2 of the 8 satisfy `u'+v' = 0`; summing over g gives 1/4 for pairs `0<u<v<H`,
and the gaps of a uniform 3-set have density proportional to `(H - v)` on `0<u<v<H`; equidistribution over the 8 classes holds in every box,
hence for any continuous weight, so the density is still 1/4 (Monte Carlo in `exp/cyclo_density.py` uses uniform pairs).
k=4: four unit vectors with zero sum split into two antipodal pairs (if `a + b != 0`, the pair `{c, d}` with `c + d = -(a+b)` is unique up to order,
namely `{-a,-b}`). `zeta_d^x = -zeta_d^y` iff `d` even and `x - y = d/2 mod d`, i.e. `(x-y)/(d/2)` an odd integer. Both differences of a matching work for one
d iff they have equal 2-adic valuation (take `d = 2^{v+1}`). Density: the residues mod `2^j` of the 4 elements are asymptotically iid uniform; classify by parity:
2+2 split (prob 6/16) always works (cross matching, both differences odd); 3+1 (8/16) never (the singleton's difference is odd, the other even);
4+0 (2/16) reduces to the same problem after removing the last bit. `c_4 = 6/16 + c_4/8`, so `c_4 = 3/7`. QED.
CHECKED: `python3 exp/cyclo_density.py`.

## Theorem 4 (improved count of odd n not of the form p + 2^a + 2^b)
For every `eta > 0`: `N(x) := #{n <= x odd : n != p + 2^a + 2^b} >>_eta x exp(-(32/9 + eta) (log log log x / log log x) log x)`.
(Ding–Sun–Zhao, arXiv 2607.05357, have `4 + eta`.)

Inputs. (I1) DSZ's framework (their Lemmas 2.1–2.4 and Section 3). (I2) Hong, arXiv 2204.01858: not the statement of Thm 1.2 (which only gives a
prime ideal dividing `gamma^n - 1`) but inequality (3.1) established in its proof: for `gamma` of degree 2, not a root of 1, and `n >= n_0(D_K)`, the largest
rational prime P lying under a prime ideal dividing `Phi_n(gamma)` satisfies `P > n exp(0.0001 log n / log log n)`. (I3) Schinzel's lemma (Hong, Prop. 2.4(2)):
a prime ideal dividing `Phi_n(gamma)` that is not a primitive divisor of `gamma^n - 1` lies over a prime dividing n. Since `P > n`, the prime in (I2) is primitive.

Lemma 4.1 (Aurifeuillian halves as cyclotomic norms). Let `g = 1 + i`, m odd, `L_m = 2^m - 2^{(m+1)/2} + 1`, `M_m = 2^m + 2^{(m+1)/2} + 1`
(so `L_m M_m = 2^{2m} + 1`). Then `{N(1 - g^m), N(1 - (-g)^m)} = {L_m, M_m}`. If a prime ideal `P` of Z[i] is a primitive divisor of `Phi_m(eps g)`
(`eps = +-1`), its norm p satisfies `ord_p(2) = 4m`, p splits in Z[i], and p divides the half `N(1 - (eps g)^m)`.
Proof. `Re(g^m) = 2^{m/2} cos(m pi/4) = +-2^{(m-1)/2}`, so `N(1 -+ g^m) = 1 + 2^m -+ 2 Re(g^m)` gives both halves. In `Z[i]/P`, `eps g` has order m,
so `g^2 = 2i` has order m (m odd), and `2 = -i g^2` has order `lcm(4, m) = 4m` because `-i` has order 4 and p is odd. As `2 in F_p`, `4m | p - 1`,
so `p = 1 mod 4` splits (residue degree 1). P divides `(eps g)^m - 1`, hence p divides its norm. The two halves are coprime (both odd, difference `2^{(m+3)/2}`). QED.
CHECKED for all odd `m < 80`: `python3 exp/aurif_gauss.py`.

Proof of Theorem 4. Follow DSZ verbatim with one change in the supply of primes. For `d in D*` keep `q_d = P^+(Phi_d(2))` (Stewart; `ord = d`).
For `d = 4m in D*` with m odd and `m >= n_0 = exp exp(10^10)` (Hong's `n_0` for `K = Q(i)`), add one more prime `q'_d`: apply (I2) to `gamma = eps g` with
`eps` chosen so that `N(1 - (eps g)^m)` is the half not containing `q_d`; by (I3) the large prime ideal is primitive, and by Lemma 4.1 its norm `q'_d` is a prime of
that half with `ord(2) = d` and `q'_d >= m exp(0.0001 log m / log log m)`.
All primes are distinct (distinct orders, or coprime halves) and distinct from the Fermat factors (orders not powers of 2).
(a) Mass: items are primes with weight `1/ord`; total weight on `D*` is `sum_{d<=M} 1/d + sum_{d<=M, d = 4 (8), d >= 4 n_0} 1/d = (9/8) log M - O_{n_0}(1)`.
The greedy split into `2K+1` disjoint families each of weight `>= L = log(AK)` works once `(9/8) log M >= (2K+1) L + O(1)`; take `log M = (16/9)(1+delta) K log K`.
Uncovered-pair count (DSZ (3)) is unchanged: for fixed `(a,t)` the residues of distinct primes are independent, so `P(U_{a,t}) = prod (1 - 1/ord) <= 1/(AK)`
even when two primes share an order.
(b) Cost: `log q_d + log q'_d <= log Phi_d(2) < d`, so `log W_1 <= M^2` as in DSZ, and `2 log M = (32/9)(1+delta) K log K`. With
`K = floor(log log x / ((32/9 + eta/2) log log log x))` and `delta` small, `M^2 <= (log x)^{1 - c_eta}`, so `log W_1 = o(log x / K)`.
(c) `W/phi(W) << 1`: `sum_{q|W} 1/q` is DSZ's bounded sum plus `sum_{d = 4m} 1/q'_d <= sum_m 1/(m exp(0.0001 log m / log log m)) < oo`;
this uses Hong's size bound (I2) for every added prime, so W/phi(W) stays bounded and DSZ's Brun–Titchmarsh step (their (9)-(11)) is unchanged.
(d) DSZ's covering argument applies to every added prime (residue `beta = 2^{r}(1 + 2^{t 2^m}) mod q'_d`). Hence `N(x) >> x/W` with
`log W <= log x / K + o(log x / K) <= (32/9 + eta)(log log log x / log log x) log x`. QED.
Remark. Anatomy of the constant: `32/9 = 2 * 2 * 8/9`: rounding of Fermat levels (2K+1 slices for `S in [K,2K)`), cost `M^2` for harmonic mass `log M`,
and the Aurifeuillian mass gain `9/8`. The same improvement transfers to even n needing four powers via the parity lift (prior report).
Remark (limsup form, same proof). The factor 2 from rounding is lost only when `S = H/2^m` sits near the bottom of `[K, 2K)`. Running the argument with
`2^m` chosen so that `S = H/2^m in [(1-eps) S_max, S_max]`, `S_max = (9/16 - o(1)) log H / log log H`, gives `N(x) >> x exp(-(16/9 + eta)(lll x / ll x) log x)`
for an unbounded set of x (DSZ's method gives 2 there).
Remark (GRH sketch, HEURISTIC until written out). Masses from disjoint prime families add, because each family's mass is proportional to the log of its own
cost and every cost budget may be `(log x)^{1-eps}`. Under GRH for the Kummer fields `Q(zeta_k, 2^{1/k})` (effective Chebotarev for `k <= p^{1/4-eps}`),
primes `p in [Y^{alpha}, Y]` with index `k <= p^{1/4}` carry mass `((1-alpha)/4 - o(1)) log Y` at cost `<= Y`, with `sum 1/p = log(1/alpha)` bounded.
Their orders are `>= p^{3/4} >= Y^{3 alpha/4}`, disjoint from the structured orders `d <= M = Y^{1/2}` iff `alpha > 2/3`; with `Y = (log x)^{1-eps}` this
adds `(1/12) log log x` to `(9/16) log log x`, giving constant `96/31 ~ 3.10` under GRH. (An earlier note here claimed 32/13; it ignored the overlap
between the two families and the `W/phi(W)` growth; withdrawn.)
Referee note (coordinator, Dec 13): Theorem 4 judged SOUND with constant 32/9; the citation was corrected to (3.1) + Schinzel's lemma as above.
(Lemma 4.1 also shows every primitive prime of `Phi_m(+-g)` splits, so only Hong's case (3.9) can occur; not needed once (3.1) is cited.)
Status: PROVED modulo (I1)-(I3); coordinator's referee: SOUND (Dec 13). Hong's paper is an arXiv preprint (2022).

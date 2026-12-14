# A03 results (all rounds; labels per claim)

Notation: L = floor(log_2 n); S_k = {s >= 0 : s_2(s) <= k}; A = A(n,k) = {n-s : s in S_k, 1 < n-s}; X = |A|.
Sieve data: A_d = #{a in A : d | a}, r_d = A_d - g(d) X.

## B1. Sparsity. PROVED
X <= sum_{j<=k} C(L+1,j) <= (L+1)^k.

## B2. Integrality ceiling on the level. PROVED
Lemma. Let g(d) = h(d)/d with 1/2 <= h(d) <= 2 for squarefree d | P(z), and z >= X^{1/u} (u >= 1 fixed). Then
  sum_{d | P(z), d <= 4X} |r_d| >= c(u) X  for X >= X_0(u), with c(u) > 0 depending only on u.
Proof. For d in [8X/3, 4X]: X/d in [1/4, 3/8], so g(d)X in [1/8, 3/4], at distance >= 1/8 from every integer.
A_d is an integer, so |r_d| >= 1/8. The squarefree z-smooth d in [8X/3, 4X] number >= (4/3) X rho_sf(u)(1+o(1)),
rho_sf(u) > 0 the density of squarefree X^{1/u}-smooth integers near X (positive for fixed u). QED
Consequence. Every sieve whose input is "sum_{d<D, d|P(z)} |r_d| = o(X V(z))" (Brun, beta/Rosser, Selberg,
Richert, DHR; V(z) >> 1/log z) needs D < 4X <= 4(L+1)^k once z >= X^{1/u}; with z < X^{1/u} the output is
weaker anyway. So every such sieve works at level D <= (log n)^{k+o(1)}.

## B3. What level-D information can certify. PROVED
Lemma. Let w be any function of the set Div_D(a) = {d | a : d <= D}. If "w(a) > 0 implies Omega(a) <= r" holds for
every integer 2 <= a <= n, and w(a_0) > 0 for some a_0 <= n, then r >= log n / log(2D) - 1.
Proof. Write a_0 = m b, m the D-smooth part. Let a' = m p_1...p_j with distinct primes p_i in (D, 2D] (Bertrand,
D large), j = floor(log(n/m)/log(2D)); a' <= n. Div_D(a') = Div_D(m) = Div_D(a_0), so w(a') > 0 and
Omega(a') <= r. But Omega(a') = Omega(m) + j >= log m/log D + log(n/m)/log(2D) - 1 >= log n/log(2D) - 1. QED
With D <= 4(L+1)^k (B2): r >= (1 - o(1)) log n / (k log log n).
DEAD END: fixed (k, r) is out of reach of every sieve of this type (sieve limit, independent of parity).
The best a sieve can give at fixed k is roughness at scale (log n)^{O(k)}, i.e. Omega(n-s) <~ log n/(k log log n).

## B4. Parity map for r = 1. PROVED (standard Selberg example adapted) / HEURISTIC parts labelled
- Type I data at level D <= 4X cannot separate A from A^- = {a in A : lambda(a) = -1} if lambda has no
  correlation with the A_d (HYPOTHESIS for this A, expected); A^- has no primes. So r = 1 needs Type II input.
- Type II for A: sums sum_{m ~ M} sum_l alpha_m beta_l 1[ml in A], M in [n^d, n^{1/2}]. A has X = (log n)^{O(1)}
  elements, so the bilinear form has <= sum_{a in A} tau(a) nonzero terms and any nontrivial bound is a statement
  about factorisations of specific n - s. This is the original problem in disguise.
- Precise requirement for r = 1 (any method): a lower bound sum_{s in S_k} Lambda(n-s) > 0 for every large n;
  equivalently (prior Lean result) a polylog exceptional-set bound. A sieve route would need, beyond level 4X
  (impossible by B2), a Type II estimate for A with saving — no sieve-only route exists.

## F. Toward the sieve limit at fixed k. SUPERSEDED / DEAD END: roughness (log n)^c via a sieve with D <= (log n)^{1/2}
## is weaker in Omega terms than plain averaging (T1 below). Lemmas F1-F4 remain PROVED and are reused in T3.
Key lemmas (PROVED):
F1 (Gauss bound for any odd q). H = <2> in (Z/q)^*, (b,q)=1, Phi(b/q) = (1/|H|) sum_{x in H} e(bx/q). Then
   |Phi(b/q)| <= sqrt(q)/ord_q(2).
   Proof: |H| |S|^2 = sum_{y in H} |sum_{x in H} e(bxy/q)|^2 <= sum_{y mod q} ... = q |H|.
F2 (Parseval). sum_{b mod q} |Phi(b/q)|^2 = q/ord_q(2); so (1/q) sum_b |Phi(b/q)|^k <= max|Phi|^{k-2}/ord_q(2).
F3 (private-order bound). q = p_1...p_m squarefree, t_i = ord_{p_i}(2), g_i = gcd(t_i, lcm_{j != i} t_j). Then
   |Phi(b/q)| <= sqrt(p_i g_i)/t_i for each i, and <= max over cosets of <2^{g_i}> mod p_i of the normalised sum.
F4 (complete model). For d with ord_d(2) <= E^{1/2}, E = number of admissible exponents,
   Pr(d | n - s) = mu_d(n) + O(k ord_d(2)/E), mu_d = complete-model probability (exponents Haar on Z-hat).
   Requires only D <= (log n)^{1/2-delta} for all sieve moduli d <= D.
Open step: bound the mixed-frequency (dependence) terms over bad q (all orders mostly shared) and the
tiny-order primes (ord_p(2) < p^delta). Needed inputs: Bourgain–Glibichuk–Konyagin (prime q), Bourgain 2005
(composite q), additive-energy bounds for tiny subgroups. Target: z = (log n)^c, matching B3 up to constants.
Prior report reached z = exp(c sqrt(log log n)).

## T. Averaging beats the sieve at fixed k (round 2)
Notation: E = floor(log_2 n) - 1, a uniform in [1,E], m_a = n - 2^a in [n/2, n]. n odd (even n: apply to n-1 and add 2^0).
t_p = ord_p(2) >= log_2 p for odd p.

### T1. PROVED. For every large odd n some a in [1,E] has Omega(n - 2^a) <= (1 + O(1/log log n)) log n / log log n.
Every large n is P_r + at most 2 powers of 2 with r = (1+o(1)) log n/log log n (one power if n odd).
Proof. Omega(m) <= sum_{p<=z} v_p(m) + log m/log z. Take z = E. m_a is odd. For odd p <= z and j >= 1,
#{a <= E : p^j | m_a} <= E/ord_{p^j}(2) + 1 (residues of 2^a mod p^j are periodic with that period).
Also, once ord_{p^j}(2) > E, all larger j together hit at most one a (2^a distinct mod p^j), with total
multiplicity <= log_p n. With v = v_p(2^{t_p}-1) <= t_p log 2/log p and ord_{p^{v+i}}(2) = t_p p^i:
  E_a v_p(m_a) <= sum_{j} 1/ord_{p^j}(2) + log_p n / E <= 1/log_2 p + 1/(2(p-1)) + log_p n/E <= 2/log_2 p + 2 log_p n/E
(the j with ord_{p^j}(2) <= E number <= log_p n, each adding 1/E; the rest add <= log_p n/E).
Sum over p <= E: <= C E/(log E)^2 + (ln n/E) sum_{p<=E} 1/ln p = O(E/(log E)^2) = O(ln n/(ln ln n)^2).
Some a has sum_{p<=E} v_p(m_a) <= that average; add log n/log E. QED

### T2. PROVED. For every large odd n some a has omega(n - 2^a) <= (1/2 + eps) log n / log log n.
Proof. omega(m) <= omega_{<=z}(m) + log m/log z, z = E^{2-eps}. Pr_a(p | m_a) <= 1/t_p + 1/E.
#{p : t_p = t} <= t/log_2 t (all divide 2^t - 1, each > t). For y >= 2:
  sum_{p<=z} 1/t_p <= sum_{t<=y} 1/log_2 t + pi(z)/y <= 3y/log y + pi(z)/y; y = sqrt z gives O(sqrt z/log z).
So E_a omega_{<=z}(m_a) <= O(E^{1-eps/2}) + pi(z)/E = O(E^{1-eps/2}) = o(ln n/ln ln n), and ln n/ln z = ln n/((2-eps) ln E). QED

### What this means
- Fixed k, sieve ceiling (B3): r >= (1/k - o(1)) ln n/ln ln n. Trivial averaging (T1): r <= (1+o(1)) ln n/ln ln n
  already at k <= 2. So for fixed k the whole question is the constant C_k in r = C_k ln n/ln ln n; any sieve can at
  best give C_k = 1/k. T2 gives C = 1/2 for omega.
- Prior report's roughness z = exp(c sqrt(log log n)) is far weaker than T1 in Omega terms.
- Barrier for the averaging method at z = E^2: the term pi(z)/E (primes with t_p > E, where the E residues 2^a are
  distinct and an adversarial n can be hit once per prime). Going past z = E^2 needs equidistribution of the short
  orbit {2^a mod p : a <= E} for most p up to E^{2+}, i.e. nontrivial bounds for sum_{a<=E} e(b 2^a/p) with
  E = p^{1/2-}, on average over p. Same input any sieve at level > E^2 would need.

### T3. PROVED (one cited theorem). For every C >= 2 there is k_0(C) such that for k >= k_0 and every large n
there is s with s_2(s) <= k+1 and
  omega(n-s) <= (1/C + o(1)) log n/log log n.
(An earlier version also claimed Omega <= ((1+1/C)/2) log n/log log n. RETRACTED: it used (v-1) <= v/2, false for v >= 3.
For Omega the best proved constant is 1 (T1).)
Cited input (Bourgain; stated and proved as Theorem 5.1 in P. Kurlberg, "Bounds on exponential sums over small
multiplicative subgroups", arXiv:0705.4573): for every alpha > 0 there is beta(alpha) > 0 such that if g in F_p^*
has order >= T, T > p^alpha, psi a nontrivial additive character, then |sum_{0<=t<T} psi(g^t)| << p^{-beta} T.
(T = ord_p(g) is Bourgain–Glibichuk–Konyagin.)
Setup. n odd (even n: use n-1 and add 2^0). E = floor(log_2(n/(2k))), a_1..a_k iid uniform on [1,E],
s = sum 2^{a_i} (even, <= n/2), tau(x) = (1/E) sum_{a=1}^E e(2^a x).
L1 (Fourier). Pr(p | n-s) <= 1/p + M_p^{k-2} (1/t_p + 1/E), M_p = max_{xi != 0 mod p} |tau(xi/p)|.
  Proof: Pr = (1/p) sum_xi e(-n xi/p) tau(xi/p)^k; bound xi != 0 by M^{k-2} (1/p) sum_xi |tau|^2 and
  (1/p) sum_xi |tau(xi/p)|^2 = Pr(2^a = 2^{a'} mod p) <= 1/t_p + 1/E.
L2 (orbit bound). alpha = 1/(2C). For p in (E^{3/2}, E^C] with t_p > p^alpha: M_p <= c E^{-gamma},
  gamma = min(3 beta/2, 1/2). Proof: if t_p >= E apply the cited theorem with T = E > p^alpha. If t_p < E write
  E = q t_p + r: the q full periods give <= c p^{-beta} by the cited theorem with T = t_p; the tail of length r < t_p
  gives <= c p^{-beta} r if r > p^alpha, else <= p^alpha <= E^{1/2}. Divide by E.
Proof of T3. Sum L1 over p <= z = E^C:
  p <= E^{3/2}: M <= 1, T2 bound: sum (1/t_p + 1/E) = O(E^{3/4}).
  t_p <= p^alpha (so t_p <= E^{1/2}): sum_{t <= E^{1/2}} (t/log_2 t)(1/t + 1/E) = O(E^{1/2}).
  remaining p: <= 1/p + 2 c^{k-2} E^{-gamma(k-2)}; summed: log log z + O(1) + o(1) once gamma (k-2) > C.
So E_s omega_{<=z}(n-s) = O(E^{3/4}); Markov gives s with omega_{<=z}(n-s) = o(log n/log log n), and
omega(n-s) <= omega_{<=z} + log n/log z. QED
Bottleneck for Omega < 1: prime powers p^j | n-s with E < p <= E^C and j >= 2 (e.g. n - s = p^j, p just above E,
has Omega = log n/log p). Averaging controls each (p, j) only by 1/E (distinct orbit mod p^j), and pi(z)/E is large.
What is needed (HYPOTHESIS-level input): sum_{E < p <= E^C} sum_{j>=2} Pr(p^j | n - s) = o(log n/log log n) uniformly in n,
e.g. from short-orbit equidistribution of k-fold sums of {2^a : a <= E} modulo p^j. Worst-case bounds on the number of
large prime-power divisors of sparse numbers N = sum +-2^{a_i} recur with a factor >= 2 and do not close.
k_0(C) is ineffective-in-practice (beta(alpha) is tiny), but finite.

### Summary of the fixed-k picture
| method | omega constant | Omega constant | k |
|---|---|---|---|
| trivial averaging T1/T2 | 1/2 | 1 | 1 (odd n), 2 |
| + Bourgain short orbits T3 | 1/C | 1 | k_0(C) |
| + prime-power control (hyp.) | 1/C | 1/C | k_0(C) |
| any sieve (B2, B3) | - | >= 1/k | k |
| fixed r (target) | 0 | 0 | open; implies P_r with <= k zero bits at n = 2^m - 1 |
All constants multiply log n/log log n.

## C. Covering obstructions for almost primes at k = 1, and data (round 3)

### C1. PROVED (explicit, machine-verified covering). One power of 2 is not enough for P_2:
there is an arithmetic progression n = n0 (mod Q), log10 Q = 88.3, all of whose large members n satisfy
Omega(n - 2^a) >= 3 for every a >= 0 with n - 2^a >= 2 (outside a negligible set of n, see below).
Certificate: cover_M1440_R2.json: 34 pairs (p, t_p = ord_p(2), c_p) with p <= 414721 such that every a mod 1440
satisfies a = c_p (mod t_p) for at least two of the p (verified exhaustively, orders verified).
Take n = 2^{c_p} (mod p) for all 34 p and n = 1 (mod 8) (CRT, n0 and Q in cover_M1440_R2_crt.json).
Then for a >= 1 two distinct covering primes divide n - 2^a, so Omega(n - 2^a) >= 3 unless n - 2^a is the product of
those two primes (< 1.8e11); for a = 0, 8 | n - 1. Excluding n within 1.8e11 above a power of 2 (density -> 0 in the
progression) gives infinitely many n, a positive lower density of them, with min_a Omega(n - 2^a) >= 3.
Reproduce: python3 cover.py 1440 2 3000000 30 (seed search, verifies), then the CRT block in the log.
Consequence: with k = 1 the best possible fixed r is >= 3 (>= 4 by C1'). R-fold coverings give r >= R+1; whether R-fold coverings by
classes mod ord_p(2) exist for every R decides whether k = 1 admits any fixed r (HYPOTHESIS: they do; abstract
Zsigmondy primes reduce this to a distinct-moduli R-fold covering of Z/M by moduli d | M, d not in {1, 6}).

### C1'. PROVED (machine-verified covering, existence via Zsigmondy). One power of 2 is not enough for P_3:
cover_M1441440_R3.json: 363 classes c mod d (d | 1441440, d not in {1, 6}) covering every a mod 1441440 at least 3 times
(verified exhaustively by cert3.py). 239 classes carry an explicit prime of order d (<= 2,702,701, orders verified); the other
124 use, for each such d, a primitive prime divisor of 2^d - 1 (exists by Bang–Zsigmondy for d >= 2, d != 6; distinct d give
distinct primes, and these d have no prime of order d below 3e6, so no clash with the explicit ones).
CRT (n = 2^c mod p_d for every class, n = 1 mod 16) gives an arithmetic progression of odd n with three distinct primes
dividing n - 2^a for every a >= 1 and 16 | n - 1. Omega(n - 2^a) >= 4 except when n - 2^a is a product of three covering
primes: a finite set F, excluded n = f + 2^a number O(|F| log X) up to X. Hence infinitely many n with
min_a Omega(n - 2^a) >= 4. So k = 1 needs r >= 4 (exhaustive data below: r = 3 suffices for odd n < 2^30).
Search: rcov.c (randomized greedy + coordinate descent) on mods1441440.txt; seed 24 succeeded.

### C2. CHECKED (exhaustive, prk.c). For 4 <= n < 2^30:
- [CORRECTED; an earlier line misread the histogram] min over s_2(s) <= 2 of Omega(n-s) is <= 3 for all n < 2^30, and
  equals 3 for 415 n (first 9,477,072; largest 1,071,355,584). So P_2 + at most 2 powers FAILS for 415 n < 2^30.
- odd n, one power: min_a Omega(n - 2^a) <= 3; = 3 for 29,338 odd n (largest 1,073,720,069); the count in [2^j, 2^{j+1})
  roughly doubles per block (j = 18..29: 3, 7, 7, 33, 56, 137, 324, 727, 1629, 3408, 7311, 15696).
Reproduce: python3 -m ziglang cc -O2 -o prk prk.c -lpthread && ./prk 30 128

### C2 extended. CHECKED to 2^32 (prk.c, 62 s on 150 threads; cross-checked at 2^26, 2^30 by the independent bitmap
program p2seg.c): min over s_2(s) <= 2 of Omega(n - s) <= 3 for all 4 <= n < 2^32, and = 3 for 2,172 n (first 9,477,072,
largest 4,294,533,780); counts 17 (< 2^26), 415 (< 2^30), 2,172 (< 2^32). Odd n with one power: Omega <= 3, = 3 for
132,822 odd n < 2^32.

## D. Almost-all versions (response to A02's relayed claim, round 3)
D1. PROVED (block amplification for any remainder property). Let P be any set of integers, E_h^P(X) = #{n <= X :
no s with s_2(s) <= h, n - s in P}. If n is exceptional at budget h + d then every n - s', s_2(s') = d, s' <= n/2, is
exceptional at budget h (s_2 is subadditive). Hence "every large n in P + S_{h'}" for some h' iff E_h^P(X) = O((log X)^C)
for some fixed h, C. For P = P_2: an almost-all bound X/(log X)^A at fixed budget is far from the every-n statement,
which needs a polylog exceptional set.
D2. Consistency. A pooled multiset over the exceptional targets E has N ~ |E| L^h elements, so B2 does not apply to it
unless |E| < D_0/L^h; an every-n sieve sees N = L^h. B2 applied to the pooled set gives a floor: a sieve at level
D_0 = Y^{0.512} certifies nothing once |E| < Y^{0.512}/(4 L^h).
D3. HEURISTIC floor for variance-over-targets (Chebyshev) arguments: the diagonal s = s' gives
Var_n R(n) >~ L^h Y Var(w), so |E| <~ Y Var(w)/(L^h E(w)^2) >~ Y (log Y)^{1-h} for sieve weights w of density 1/log Y.
Fixed budget h therefore yields at best X/(log X)^{h-O(1)}; X^{1-delta} needs h >~ delta log X/log log X, or moments of
growing order m, whose weights (level Y^{O(1/m)}) only certify P_{O(m)}. Short-orbit (Bourgain) inputs save powers of
E = log Y only, so they cannot change this.

### C3. PROVED (machine-verified joint covering). Two powers of 2 are not enough for P_2: infinitely many n (a positive
proportion of an arithmetic progression, log10 Q = 153.4) have Omega(n - s) >= 3 for every s with s_2(s) <= 2.
Reduction (exact, explains all 2,172 exceptions below 2^32, which are all = 0 mod 4). Let n = 0 (mod 4), N = n - 1,
m = n/2 - 1 (odd). For s_2(s) <= 2, s <= n - 2:
  s = 0 mod 4: 4 | n - s, so Omega >= 3 unless n - s = 4;
  s = 2 mod 4 (s = 2 or 2 + 2^b, b >= 2): n - s = 2(m - 2^c) with c = b - 1 >= 1, or 2m; Omega >= 3 iff the odd part is composite;
  s odd (s = 1 or 1 + 2^b, b >= 1): n - s = N or N - 2^b.
So n fails iff (A) Omega(N) >= 3 and Omega(N - 2^b) >= 3 for all b >= 1, and (B) m and all m - 2^c (c >= 1) are composite.
Certificate jointcov_M5040.json: 47 primes p (ord_p(2) | 5040, p <= 664,441) with residues N_p such that every b mod 5040
lies in >= 2 classes {b : 2^b = N_p mod p} and every c mod 5040 in >= 1 class {c : 2^{c+1} = N_p - 1 mod p} (one residue per
prime can serve both conditions; verified exhaustively). CRT: n = 0 (4), n = 1 + N_p (p), N = 0 (q^2), m = 0 (q') with
q = 1,000,003, q' = 1,000,033 (jointcov_M5040_crt.json). Then each n - s has a certified factorisation with Omega >= 3
unless n - s <= 664441^2: excluded n lie within 4.5e11 above an integer of binary weight <= 2 (density 0 in the progression).
Spot check: for three random n ~ 2^530 in the progression, all ~1.4e5 shifts s_2(s) <= 2 have certified Omega(n-s) >= 3.
Reproduce: python3 jointcov.py 5040 3000000 20 && python3 jointcrt.py
Data: every n < 2^32 is P_2 + at most 3 powers of 2 (all 2,172 budget-2 failures are fixed with 3 powers; p2seg.c).

### Minimal budget for each r (summary)
| r | k needed infinitely often (proved) | enough for all n < 2^32 (checked) |
|---|---|---|
| 1 (primes) | >= 3 (Crocker: infinitely many n not p + <= 2 powers) | 4 (prior, to 2^35) |
| 2 | >= 3 (C3) | 3 |
| 3 | >= 2 (C6 trivially for even n; C1' for odd n) | 2 (k = 2 gives Omega <= 3 for all n < 2^32) |
| any r | >= 2 (C6); >= 3 if HYPOTHESIS of C4 holds | |
Fixed (k, r) for every large n: open for all r; sieve methods cannot reach any fixed r (B3).

### C4. PROVED (reduction) + pattern. Budget k = 2, target P_R, n = 0 (mod 2^{R+1}), T_j := n/2^j - 1 (j = 0..R-1).
For s_2(s) <= 2: if v_2(s) >= R+1 or s = 0 then 2^{R+1} | n - s; if v_2(s) = j <= R then n - s = 2^j (T_j - 2^e) with
e = b - j >= 1 (s = 2^j + 2^b) or n - s = 2^j T_j (s = 2^j). Hence n is NOT P_R + (<= 2 powers) iff for every j < R:
Omega(T_j) >= R+1-j and Omega(T_j - 2^e) >= R+1-j for all e >= 1 (j = R imposes nothing), up to the finitely many
coincidences n - s small. Since T_j = (N - (2^j - 1))/2^j with N = n - 1, one residue N_p mod p serves every copy j at
the class e with 2^{e+j} = N_p - (2^j - 1). So joint coverings with demands R, R-1, ..., 1 (copies j = 0..R-1), plus
fresh prime powers q_j^{R+1-j} | T_j, give an arithmetic progression of failures. R = 2 is C3. k = 1 is the one-copy case
(C1, C1': demand R on N). Search code: jcov.c (multi-copy greedy), plist.py.
Pattern: at k <= 2 every obstruction is one-dimensional (one free exponent per copy), so it reduces to coverings of Z by
classes mod ord_p(2), which exist once the available density sum 1/ord_p(2) is large; we verified R <= 3 (k = 1) and
R = 2 (k = 2). At k >= 3 the odd part involves two free exponents (pairs), i.e. two-dimensional coverings, and the prior
report's uniform congruence avoidance kills pure covering obstructions at some fixed budget. HYPOTHESIS: for every R
there are infinitely many n not P_R + (<= 2 powers); i.e. any fixed-r statement needs k >= 3.

### C5. PROVED (reduction) for k = 3, target P_2, n = 0 (mod 4); N = n - 1, m = n/2 - 1.
For s_2(s) <= 3: v_2(s) >= 2 or s = 0 gives 4 | n - s (Omega >= 3 unless n - s = 4); v_2(s) = 1 gives
n - s = 2(m - u) with u in {0, 2^c, 2^c + 2^d : 1 <= c < d}; v_2(s) = 0 gives n - s = N - u with the same u (exponents >= 1).
So n fails iff (A3) Omega(N - u) >= 3 for all those u (a two-fold condition on singles AND pairs) and (B3) every m - u is
composite (Crocker type, one-fold on pairs). Crocker/Ding–Sun–Zhao handle conditions like (B3) with the Fermat device
(target = 0 mod 2^D - 1, so F_{v_2(h)} | target - 2^c(1 + 2^h)); here it can serve only one of N, m, because N = 2m + 1
and both would need divisibility by every F_r, r < log_2 D. The other side needs a genuine covering of pairs
(two free exponents). No such obstruction is known; data: no failure below 2^32. OPEN.

### C6. PROVED (trivial, 2-adic). With one power of 2, no fixed r works: for any R take n = 2^m u, m >= R, u odd with
u = 2^{a-m} (mod q_{a,1} ... q_{a,R}) for a < R (fresh primes). For a >= R, v_2(n - 2^a) >= min(a, m) >= R; for a < R,
n - 2^a = 2^a (2^{m-a} u - 1) and the cofactor is divisible by R fresh primes. So Omega(n - 2^a) >= R for every a.
The meaningful one-power question is for odd n (C1, C1'). For two powers the same 2-adic step leaves the odd part
(copy j = 0 in C4) with an R-fold covering requirement, so k = 2 is genuinely covering-limited (C3 for R = 2).
Attempted: joint covering for k = 2, R = 3 (demands 3, 2, 1) by jcov.c with M = 1441440 and 4324320: best deficits
59,636 and 98,657 (not found). OPEN.

### T1-explicit. PROVED (explicit constants). For odd n with E = floor(log_2 n) - 1 >= 100 some a in [1, E] has
  Omega(n - 2^a) <= ln n/ln E + 6 ln n/(ln E)^2 + (ln ln E + 1)/2;
for even n the same holds for n - 1 - 2^a (two powers). So every n >= 2^102 is P_r + at most 2 powers of 2 with
r = floor of that bound (~ ln n/ln ln n).
Proof: T1 with the per-prime bound E_a v_p <= 1/log_2 p + 1/(2(p-1)) + 2 log_p n/E, and
sum_{3<=p<=x} 1/ln p <= 2x/(ln x)^2 for x >= 100 (CHECKED for 100 <= x <= 1e8 by sumcheck.c, max ratio 0.884 at x = 113;
for x > 1e8 from pi(t) < 1.25506 t/ln t (Rosser–Schoenfeld) by partial summation:
sum <= 1.25506 (x/ln^2 x)(1 + 2/ln x) + 1520 <= 2x/ln^2 x), and sum_{3<=p<=E} 1/(p-1) <= ln ln E + 1.
(Annealing variant of jcov.c for k = 2, R = 3 timed out at 3000 s without completing a seed; not pursued.)

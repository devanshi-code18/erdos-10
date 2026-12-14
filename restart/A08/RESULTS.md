# A08 results: function-field analogue of Erdős #10

Notation. q = p^r. For monic f in F_q[t], deg f = n:
d_q(f) = min{ wt(f - P) : P monic irreducible, deg P = n }, wt = number of nonzero coefficients.
FF(q,k): d_q(f) <= k for every monic f of large degree.
For q = 2 this is the Hamming distance from f to the set of irreducibles, i.e. "f = P + at most k monomials t^a".
Dictionary: N ~ 2^L <-> deg f = n; s_2(N - p) <-> wt(f - P); base 2 <-> base t; digits {0,1} <-> F_q.

## Summary table

| # | Statement | Label |
|---|---|---|
| A | n fixed, p > n, q >= n^2 4^n: every f is P + c1 t + c0 | PROVED (mod cited uniform Chebotarev); known (BBSR 2015, m=1) |
| A2 | characteristic 2, n = 4, q = 4^s: t^4 is not P + (<= 2 monomials); so Thm A fails without p > n (wild obstruction); d(t^4) = 3 for q = 4, 16, 64 | PROVED (lower bound); CHECKED (=3) |
| B | n fixed, q >= q_0(n) (explicit C(n n!)^2 if p > n; any p ∤ n via Castelnuovo; p | n trivially): every f is P + c (one constant) iff K(n,q); if K(n,q) fails, t^n is not P + c t^a. So k_min(n,q) = 1 if K(n,q), 2 otherwise | PROVED (mod cited uniform Chebotarev + Hull-Dobell) |
| C | q = 2, 8 | n: d_2(t^n) >= 4 | PROVED (Swan 1962 + parity) |
| D | q = 2: explicit class mod a degree-268 modulus; every f in it has d_2(f) >= 4; positive proportion 2^-268 in every degree n >= 268 | CHECKED covering + PROVED implication |
| E | FF(q,k) => every large n has an irreducible of degree n with <= k+1 terms; FF(2,4) => von zur Gathen-Nöcker sigma_2(n) <= 5 (open) | PROVED (trivial); barrier |
| F | fixed q: d_q(f) <= ceil(n/2 + log_q(n+4)) for all f | PROVED (Weil RH) |
| D' | q = 3: explicit class mod a degree-23 modulus (t, t+1, t+2, t^2+1, t^2+t+2, t^2+2t+2, t^4+2t^2+2, t^4+t^2+2 and two cubics); every f in it has d_3(f) >= 3. So FF(3,2) fails on a positive proportion; FF(3,3) holds for n <= 20 | CHECKED covering + PROVED implication |
| J | q = 5: covering (108 primes | t^624 - 1, total degree 400) gives d_5(f) >= 3 on a positive proportion in every large degree. With C, D, D': for q in {2,3,5}, the budget that works in the large-q limit (Thm A: 2) fails on a positive proportion at fixed q | CHECKED covering (independent verifier) + PROVED implication |
| AA | fixed odd q > 10^200: upper density of {f : f(0) ≠ 0, d_q(f) > 2} and of {f : d_q(f) > 3} is O(q^{-1/3}) (superseded by G) | PROVED modulo Gou-Wang-Xu (arXiv 2611.18825, Thm 1.6, preprint) |
| G | fixed odd q > 10^200: upper density of {f : d_q(f) > r+1} <= C(1+r)^4 q^{-r} (budget-r adjacent block t^a w); r = 2: all but O(q^{-2}) of f(0)≠0 are P + c t^a + c' t^{a+1} | PROVED modulo GWX preprint |
| I | barrier: estimates with error >= q^{n/2} for any family of test sets cannot prove budget k when #{wt <= k} <= q^{n/2} (k ~ 0.110n for q=2, 0.16n for q=3, n/2(1-O(1/log q)) for large q) | PROVED |
| T | covering radii max_f d_q(f): q=2: 4 for n=8,10..35, 3 for n=6,7,9; q=3: 3 for 7..20; q=5: 2 for 3..12; q=7: 2 for 4..10 | CHECKED |
| H | F_2[t]: d_2 >= 4 has density ~0.43% (n=32), forced by two degree-1 primes t, t+1; Z has no analogue of t+1 (2-1 = 1 is a unit) | CHECKED + PROVED mechanism |

K(n,q) ("Kummer condition"): q ≡ 1 mod every prime dividing n, and q ≡ 1 mod 4 if 4 | n.

## Cited black box (Chebotarev, one variable)
[Fried-Jarden, Field Arithmetic, Prop. 6.4.8; restated as Thm 2.3 in Troupe, arXiv:1503.06634]: K = F_q(u), L/K finite Galois, F_{q^c} the constant field of L, m = [L : K F_{q^c}] (= order of the geometric group G), C a conjugacy class of Gal(L/K) whose elements restrict to Frob_q on F_{q^c}. Then
#{u_0 in F_q : u_0 unramified in L, Frob_{u_0} in C} = |C| q/m + O(|C| q^{1/2} (m + g_L)/m), absolute O-constant.
For L the splitting field of a monic separable F(t,u) in F_q[u][t] of t-degree n, an unramified u_0 has F(t,u_0) irreducible iff Frob_{u_0} is an n-cycle. If L/K is tamely ramified with at most n branch points, Riemann-Hurwitz gives g_L <= 1 + m(n-2)/2, so the error is O(|C| n q^{1/2}).

## Theorem A (k = 2, large q)
Let n >= 2, p > n, q >= C_0 (n * n!)^2 (C_0 absolute). Every monic f of degree n over F_q is P + c_1 t + c_0 with P irreducible.

Proof. g = f - f_1 t - f_0, phi_u(t) = g(t) + u t, H(t) = g(t) - t g'(t) (so phi_u(xi) = H(xi) when phi_u'(xi) = 0).
Step 1 (generic u is Morse). Over E = \bar F_q(u): g' + u has degree n-1 (n ≠ 0 in F_p), is irreducible in \bar F_q[u,t] (linear in u) and separable in t (degree < p), so its roots xi_1..xi_{n-1} are distinct and E-conjugate; g''(xi_i) ≠ 0 (a common root of g'' and g' + u would put u in \bar F_q). deg H = n (leading coefficient 1 - n ≠ 0). Lüroth: K(g'(xi_1), H(xi_1)) = K(theta), K = \bar F_q, with [K(xi_1):K(theta)] dividing deg g' = n-1 and deg H = n, hence 1. So H(xi_1) generates the separable degree-(n-1) extension K(xi_1)/E and its conjugates H(xi_i) are pairwise distinct.
Step 2 (few bad specializations). Let M(u,w) = Res_t(g'(t) + u, w - H(t)) = n^n prod_i (w - H(xi_i)); deg_u M <= n (u enters n rows of the Sylvester matrix). Delta(u) = disc_w M(u,w) is nonzero by Step 1 and has degree <= 2n(n-2). u_0 in \bar F_q fails to give a Morse phi_{u_0} only if g'(t) + u_0 has a repeated root (u_0 in -g'(roots of g''), <= n-2 values) or Delta(u_0) = 0. So fewer than 2n^2 values of u_0 are bad; fix a good u_0 in F_q (q > 2n^2).
Step 3 (S_n). phi = phi_{u_0} is Morse over \bar F_q: n-1 simple critical points with distinct critical values. The cover t -> v = -phi(t) of P^1 has one simple ramification point over each critical value (inertia: a transposition, tame as p > 2) and total tame ramification over infinity (p ∤ n). G (geometric monodromy) is generated by its inertia groups (P^1 has no nontrivial étale covers). Let H be the normal subgroup generated by the finite inertia groups (all conjugates of the transpositions). G/H is the group of a cover ramified only over infinity, tamely; by Riemann-Hurwitz 2g - 2 = -2d + (d - d/e) < 0 forces d = 1, so G = H. A transitive group generated by transpositions is S_n (phi(t) + v is irreducible over \bar F_q(v), being linear in v). So G = A = S_n, constant field F_q.
Step 4 (count). Black box with C = n-cycles (|C|/m = 1/n), at most n branch points: #{v in F_q : phi(t) + v irreducible} >= q/n - O((n-1)! n q^{1/2}) - n > 0 for q >= C_0 (n * n!)^2. Then P = phi + v = f + (u_0 - f_1) t + (v - f_0). QED.
Remark (exponential instead of factorial q_0 in Theorem A; PROVED modulo standard étale cohomology). Count n-cycles via characters: #{v : Frob_v ∈ C} = (1/n) sum_lambda chi_lambda(C) sum_v chi_lambda(Frob_v), and chi_lambda(n-cycle) ≠ 0 only for hooks lambda, where it is ±1. For lambda ≠ (n), the lisse sheaf F_lambda on U = P^1 minus the s <= n branch points is tame with geometric monodromy irreducible and nontrivial, so H^0_c = H^2_c = 0 and dim H^1_c = chi_lambda(1)(s - 2) (Grothendieck-Ogg-Shafarevich, Swan = 0); Deligne (weights <= 1) gives |sum_v chi_lambda(Frob_v)| <= chi_lambda(1)(n-2) q^{1/2}. Summing over hooks (sum of dimensions 2^{n-1}): #{v : phi + v irreducible} >= q/n - 2^{n-1} q^{1/2} - n, positive for q >= n^2 4^n. So Theorem A holds for q >= n^2 4^n (p > n).

Remark. Known: BBSR (Duke 2015) Thm 1.1 with m = 1, for p ∤ n(n-1), with an O_n(q^{3/2}) error for the full count. Steps 1-2 (Lüroth) are a short self-contained route.

## Proposition A2 (wild obstruction in characteristic 2)
Let q = 4^s. Then t^4 + h is reducible over F_q for every h with deg h < 4, wt h <= 2.
Proof. If h(0) = 0, t | t^4 + h. So h = v + u t^a with v ≠ 0, u ∈ F_q, a ∈ {1,2,3}. u = 0: t^4 + v = (t + v^{1/4})^4. a = 2: t^4 + u t^2 + v = (t^2 + u^{1/2} t + v^{1/2})^2. a = 1: L(t) = t^4 + u t is F_2-linear; its root set V = {0} ∪ {w : w^3 = u} = F_4 w is an F_4-line; the roots of L(t) = v form a coset x_0 + V and Frobenius phi(x) = x^q permutes it as an affine map with linear part phi|_V. Since 3 | q - 1, phi(w) = w u^{(q-1)/3} = lambda w with lambda ∈ F_4^*, and phi(cw) = c lambda w for c ∈ F_4 (c^q = c). If lambda ≠ 1, phi - 1 is invertible on V, so the affine map has a fixed point: a root in F_q. If lambda = 1, phi is a translation of order <= 2 on the coset. Either way no 4-cycle, so t^4 + ut + v is reducible. a = 3: reversal t^4 P(1/t)/v = t^4 + (u/v) t + 1/v, the case a = 1. QED.
CHECKED (code/gfscan.c mode 3): over F_4, F_16, F_64, t^4 is the only monic quartic not within budget 2 of an irreducible; t^4 + t^3 + t + c is irreducible for suitable c (budget 3). Over F_8 and F_32 (s not integral) every quartic is within budget 2.
Mechanism: for n = p^e, e >= 2, e | r (q = p^r), t^n + u t + v is never irreducible (Frobenius acts on the kernel of t^n + ut by a root of unity in F_{p^e}, so the affine action has a fixed point or is a translation of order p). For n = 4 every other position is a p-th power or the reversal of position 1. For n = 9, q = 9 and n = 8, q = 8 other positions rescue most f (q = 9: no exceptions; q = 8: exceptions t^8 + c t^4, q < n so Chebotarev is not in force). Integer counterpart: none (characteristic 0). BBSR's excluded cases (gcd(q, n(n-1)) > 1) are therefore genuine for existence, not only for the asymptotic.

## Theorem B (k = 1, large q: exact threshold)
Let n >= 2, p > n, q >= C_0 (n * n!)^2 (C_0 absolute). Then:
(i) if K(n,q) holds, every monic f of degree n has f + c irreducible for some c in F_q (count >= q/n! - O_n(q^{1/2}));
(ii) if K(n,q) fails, t^n + c t^a is reducible for every 0 <= a < n and every c in F_q.
Hence the minimal uniform budget in the large-q limit is 1 under K(n,q) and exactly 2 otherwise (Theorem A).

Proof (i). F = f(t) - u over F_q(u); A, G, S as above. Local analysis at u = ∞: put w = 1/u, t = 1/s, h(s) = s^n f(1/s) in 1 + sF_q[s]. f(t) = u becomes s^n/h(s) = w. As p ∤ n, h^{-1/n} in F_q[[s]]; pi := s h(s)^{-1/n} = s + O(s^2) satisfies pi^n = w; invert: s = psi(pi), psi in pi + pi^2 F_q[[pi]]. Roots: s_j = psi(zeta^j pi_0), j in Z/n (zeta primitive n-th root of 1, pi_0^n = w). The completion of the splitting field at a place over w = 0 is F_q(zeta)((pi_0)); its Galois group (= decomposition group D ⊂ A) contains gamma: pi_0 -> zeta pi_0 and phi: zeta -> zeta^q, pi_0 -> pi_0. On indices: gamma(j) = j+1, phi(j) = qj, so phi gamma^b acts as j -> qj + qb; qb runs over all residues (gcd(q,n) = 1). phi gamma^b acts as x -> x^q on the residue field F_q(zeta), which contains the constant field of the splitting field, so phi gamma^b ∈ S. By the Hull-Dobell theorem, x -> qx + c on Z/n is an n-cycle iff gcd(c,n) = 1, q ≡ 1 mod every prime ℓ | n, and q ≡ 1 mod 4 when 4 | n. Under K(n,q) take c = 1: S contains an n-cycle. Black box (|C| >= 1, m <= n!, at most n branch points, tame): #{c : f - c irreducible} >= q/n! - O(n q^{1/2}) - n > 0 for q >= C_0 (n * n!)^2. The constant depends on nothing but n. 
(ii). For a >= 1, t | t^n + c t^a, degree n >= 2: reducible. For a = 0: t^n + c is reducible for every c [Lidl-Niederreiter, Thm 3.75: t^n - b irreducible iff every prime ℓ | n divides ord(b) but not (q-1)/ord(b), and q ≡ 1 mod 4 if 4 | n]: if ℓ | n, ℓ ∤ q-1 then ℓ ∤ ord(b); if 4 | n and q ≡ 3 mod 4 the last condition fails; b = 0 gives t^n. QED.
Checked: exceptions to "f = P + c t^a" vanish exactly when K(n,q) holds, for (n,q) in {3}x{13,19,31,37,43,61}, {4}x{17,29,37,41}, {5}x{31,41} (line a = 0 alone suffices there); for K false (n=3: q=11,17,23,29,41; n=4: q=7,11,19,23,31; n=5: q=19,23) there are exceptions, all with f(0) = 0. Small q (n=4: q=5,13; n=5: q=7,11; n=6: q<=19) show transient exceptions (Chebotarev error not yet small). Code: code/e1scan.c, code/e1scan_j.c.

Extension of Theorem B to all characteristics (PROVED). (i) holds whenever p ∤ n, for q >= q_0(n) depending only on n: the local analysis at u = ∞ only uses p ∤ n (tame there, h^{-1/n} exists, gcd(q,n) = 1); f(t) - u is separable since f' ≠ 0; and the genus of the splitting field Omega is bounded in terms of n alone, by Castelnuovo's inequality applied to the compositum of the n rational fields K(t_i) (Stichtenoth, Algebraic Function Fields and Codes, Thm 3.11.3), which keeps the Chebotarev error O_n(q^{1/2}) even with wild ramification at finite branch points. If p | n then K(n,q) fails (q ≡ 0 mod p) and t^n is a witness: t^n + c = (t^{n/p} + c^{1/p})^p, and t | t^n + c t^a for a >= 1. So for all q >= q_0(n): every f of degree n is P + c iff K(n,q).

Conjecture B3 (HEURISTIC + CHECKED). For p > n and q >= q_0(n), every f with f(0) ≠ 0 is P + c t^a for some 0 <= a < n, c in F_q; so when K(n,q) fails the budget-1 exceptions all lie in t F_q[t] (as N even in Z). Checked: no f(0) ≠ 0 exceptions for n = 3 (q <= 43), n = 4 (q <= 37), n = 5 (q = 11, 13, 19, 23, 31, 41); transient f(0) ≠ 0 exceptions at (n,q) = (5,7), (6,7), (6,11) form single scaling orbits f(t) -> lambda^{-n} f(lambda t), with counts of the order of the independence model q^n (1 - 1/n)^{qn} (6 vs 7 at (5,7); 10 vs 11 at (6,11); 18 vs 55 at (6,7)). A proof needs, for special f, one line a with an n-cycle in the Frobenius coset of the monodromy of t -> -g_a(t)/t^a; the decomposition group at u = ∞ preserves the two root clusters (sizes a and n - a), so Theorem B's local argument does not apply.

Proposition B3' (PROVED for n = 2, 3, 5; p > n, q >= C_0 (n n!)^2). Every f with f(0) ≠ 0 is P + c t for some c.
Proof. F = g(t) + u t, g = f - f_1 t, g(0) = d ≠ 0; F is irreducible over \bar F_q(u) (linear in u, coefficients t and g coprime). Its geometric group G contains the inertia at u = ∞: an (n-1)-cycle fixing the root near t = 0 (tame, p > n), so G is 2-transitive. disc_t F = ± n^n prod_{g'(xi)=-u} (g(xi) + u xi) has degree exactly n in u with leading coefficient ± (n-1)^{n-1} ≠ 0 (as u -> ∞ the n-1 critical points satisfy xi^{n-1} ~ -u/n, g(xi) + u xi ~ u xi (n-1)/n, and prod xi ~ ±u/n). For odd n this has odd degree, so it is not a square in \bar F_q(u) and G is not contained in A_n.
n = 2: G = S_2. n = 3: G = S_3. n = 5: 2-transitive groups of degree 5 are AGL(1,5), A_5, S_5; A_5 is excluded, and AGL(1,5), S_5 both contain 5-cycles and are self-normalizing in S_5, so A = G and the Frobenius coset is G itself. Chebotarev as in Theorem B. QED.
For odd prime n = l >= 7 the same argument works if no 2-transitive group of degree l other than S_l, A_l, AGL(1,l) contains an (l-1)-cycle (the remaining candidates by Burnside + CFSG are PSL(2,11), M_11, M_23 and PSL(d,r) <= G <= PGammaL(d,r) with l = (r^d-1)/(r-1); the first three have no element of order l-1): HYPOTHESIS for the PSL(d,r) family. Even n is open: G = A_n with A = A_n on line a = 1 is not excluded. For n = 4 (Groebner, code in RESULTS history): if f is a translate of t^4 (cyclic monodromy), lines 1 and 3 cannot both have square discriminant; for decomposable f (D_4 monodromy) both can (a curve inside the even quartics), and there lines 0 or 2 must be used: not finished.

Integer mirror of B. t | f forces the a = 0 line <-> N even forces 2^0. Kummer reducibility of t^n - c <-> cyclotomic factorization 2^m - 1 = prod Phi_d(2): N = 2^m is p + 2^a only if 2^m - 1 is prime (or m = 2), so every 2^m with m composite is a budget-1 exception, as t^n is under not-K. The positive part (i) has no integer counterpart: it uses a full F_q-line of candidates {f + c}; base 2 has digit set {0,1}.

## Proposition C (q = 2, Swan obstruction)
If 8 | n then d_2(t^n) >= 4, with equality iff an irreducible pentanomial of degree n exists.
Proof. P irreducible of degree n >= 2 over F_2 needs P(0) = 1 and P(1) = 1 (odd weight). For f = t^n, h = P - t^n has h(0) = 1 and wt(h) even. wt(h) = 0: t^n. wt(h) = 2: t^n + t^a + 1, reducible for 8 | n [Swan, Pacific J. Math 12 (1962), Cor. 5]. So wt(h) >= 4. QED.
Checked: d_2(t^n) = 4 for n = 8, 16, 24, 32 (data/f2cover_n*.txt).

## Proposition D (F_2[t] Erdős covering)
Let Q_i (31 irreducibles over F_2) be distinct irreducible factors of Phi_e(t) for the classes (e, r_i) in
(3,1),(5,3),(7,2),(7,3),(9,3),(15,5),(15,14),(21,6),(21,12),(35,7),(35,21),(45,17),(45,41),(63,15),(63,18),(63,29),(63,36),(63,47),(63,60),(105,0),(105,11),(105,62),(105,84),(315,26),(315,32),(315,71),(315,137),(315,146),(315,251),(315,257),(315,302).
M = prod Q_i (deg M = 266). The classes cover Z/315 [CHECKED]; modulus e is used at most phi(e)/ord_e(2) times = number of irreducible factors of Phi_e over F_2 [CHECKED].
Claim: if f ≡ 0 mod t, f ≡ 1 mod (t+1), f + 1 ≡ t^{r_i} mod Q_i for all i, and deg f = n >= 13, then d_2(f) >= 4. Such f form one class mod t(t+1)M (degree 268): 2^{n-268} of the 2^n monic f of degree n, for n >= 268.
Proof. ord(t mod Q_i) = e_i, so for every a >= 0 some i has a ≡ r_i mod e_i, and g + t^a ≡ t^{r_i}(1 + t^{a-r_i}) ≡ 0 mod Q_i, where g = f + 1; deg(g + t^a) >= n > 12 >= deg Q_i, so g + t^a is reducible. Weight of h = f - P: wt 0: t | f. wt 1: f + t^a (a >= 1) divisible by t; f + 1 = g divisible by t+1 (g(1) = 0). wt 2: f + t^a + t^b with 0 not in {a,b} divisible by t; f + 1 + t^a = g + t^a reducible. wt 3: (f+h)(1) = 1 + 3 = 0, divisible by t+1. QED.
Code: code/cover_greedy.py (search), code/verify_cover.py (cover, multiplicities, CRT, 3 random f of degree 306: every g + t^a has a factor Q_i). Data: data/f2_covering_modulus.txt.
Note: t has odd order mod every Q ≠ t, t+1, so F_2[t] coverings must use odd moduli; repeated moduli (phi(e)/ord_e(2) copies) make this possible, unlike the distinct-moduli odd covering problem.

## Proposition D' (F_3[t] covering: budget 2 fails on a positive proportion)
Primes and residues rho = f mod Q (rho as base-3 integer, digit i = coefficient of t^i):
t+1 (rho 0), t+2 = t-1 (rho 0), t^2+1 (0), t^2+t+2 (0), t^2+2t+2 (1), t^4+2t^2+2 (0), t^4+t^2+2 (2); plus f ≡ 0 mod t, f ≡ -1 mod C1, f ≡ -2 mod C2 for two further irreducible cubics C1, C2. Modulus degree 23.
Claim: every monic f of degree n >= 23 in this class has d_3(f) >= 3.
Proof. t | f, so any h with h(0) = 0 gives t | f + h. f + 1, f + 2 are divisible by C1, C2. For each pair (c0, c) in F_3^* x F_3^* and a >= 1, f + c0 + c t^a ≡ rho + c0 + c t^a ≡ 0 mod Q exactly when t^a ≡ -(rho + c0)/c in F_3[t]/Q, i.e. a in a fixed class mod e_Q = ord(t mod Q) (or never). The classes (e_Q in {2,1,4,8,8,16,16}) cover every a, for each of the 4 pairs [CHECKED: code/f3cover_search.py, L = 3^4 - 1 = 80]. Degrees exceed deg Q, so all such f + h are reducible: no h of weight <= 2 works. QED.
Independent check: code/verify_f3cover.py rebuilds f by CRT and tests every weight <= 2 shift of 4 random lifts (n = 24..28) with a direct irreducibility test: none irreducible.
Mechanism: t - 1 (order 1) with rho = 0 kills the pairs c = -c0 for all a (an F_3 analogue of the F_2 parity prime); t + 1 (order 2) kills odd a for the other pairs. Integer mirror: Erdős covering applied to N - 1 for even N (budget 2 fails on a positive proportion of even N).

## Proposition J (q = 5) and the fixed-q / large-q contrast
data/fq_covering_q5_m4.txt lists 108 primes Q | t^624 - 1 over F_5 with residues rho_Q; code/verify_fqcover.py checks with plain polynomial arithmetic that for each of the 16 pairs (c0, c) in F_5^* x F_5^* and each a mod 624 some Q has rho_Q + c0 + c t^a ≡ 0 mod Q. Adding f ≡ 0 mod t and f ≡ -c0 mod four further irreducible cubics (c0 = 1..4), the proof of D' gives d_5(f) >= 3 for every f in one class mod a modulus of degree 413.
Contrast (PROVED for q = 2, 3, 5): for n fixed and q large, budget 2 always suffices (Thm A) and budget 1 suffices iff K(n,q) (Thm B); for q fixed and n large, budget 2 fails on a positive proportion (q = 3, 5) and budget 3 fails on a positive proportion (q = 2). The covering moduli have fixed degree (16-400), so they only act once n exceeds that degree: this is where the large-q picture stops describing the fixed-q problem.
Search: code/fqcover_fast.py (greedy over primes Q | t^{q^m - 1} - 1 and residues rho; q = 5 fails for m = 2, 3, succeeds for m = 4).

## Why Z can need budget 4 by a different route (HEURISTIC)
In Z, budget 4 is forced (density zero) by Crocker-type constructions: for odd N the two-power shifts are 2^b(2^h + 1), and 2^{2^r} + 1 | 2^h + 1 when 2^r || h, so N ≡ 0 mod prod_{r<j}(2^{2^r}+1) kills all h with v_2(h) < j; parity then moves the failure to N+1 with budget 4. F_q[t] analogues:
- q = 2: t^h + 1 = t^h - 1 (characteristic 2); the only universal factor is t + 1, already a parity prime. No Crocker step.
- q odd: after the forced constant c0 (f(0) = 0), the two-term shifts are c t^b (t^h ± 1) and there are q - 1 >= 2 targets g = f + c0. The factors t - 1 (for t^h - 1, h odd), t + 1 and t^2 + 1 (for t^h + 1 with v_2(h) <= 1) are single primes, and one prime cannot divide two targets differing by a unit. So the Crocker step conflicts. Two-parameter congruence coverings are blocked heuristically: each prime Q kills a set of density about 1/|Q| in (b,h), and a finite product of (1 - 1/|Q|) stays positive (the F_q[t] form of the uniform congruence avoidance in the prior report).
Prediction: limsup max_f d_q(f) = 4 for q = 2 and 3 for q >= 3; for Z the corresponding constant is >= 4. Data agree (q = 2: n <= 35; q = 3: n <= 20).

## Theorem AA (fixed q: all but a tiny proportion within budget 2 / 3)
Input [Gou-Wang-Xu, arXiv:2611.18825, Thm 1.6, unrefereed]: for fixed odd q > 10^200, uniformly in 0 ≠ g, deg g < n: sum_{F in M_n} Lambda(F) Lambda(F+g) = q^n S_q(g) + O_q(q^{23n/24}), S_q(g) = prod_{P|g}(1-1/|P|)^{-1} prod_{P∤g}(1-(|P|-1)^{-2}).
Statement. For such q, limsup_n (1/q^n) #{f in M_n : f(0) ≠ 0, no irreducible P with wt(f-P) <= 2} <= C rho_q, with rho_q = O(q^{-1/3} log^2 q) (C absolute). Applying it to f + c0 (c0 ≠ 0) gives the same bound for {f : d_q(f) > 3}.
Proof. M = n-1, S = {c t^a + c' t^b : 1 <= a < b <= M, c,c' in F_q^*} (distinct elements, |S| ~ M^2 q^2/2), A = {f in M_n : f(0) ≠ 0}, R(f) = sum_{s in S} Lambda(f+s). Since s(0) = 0, F = f + s ranges over {F : F(0) ≠ 0} and sum_{F in M_n} Lambda(F) = q^n gives sum_A R = |S|(q^n - 1); mu := |S| q (1 - q^{-n})/(q-1).
Second moment: diagonal <= |S| n q^n; for s ≠ s', g = s' - s ≠ 0, t | g, deg g < n, and the F with F(0) = 0 contribute <= n (only F = t^n). So
Var := sum_A (R - mu)^2 <= q^n |S|^2 (E[S_q(g)] - q/(q-1)) + O(|S| n q^n + |S|^2 q^{23n/24}), E over independent uniform s, s' (s ≠ s' terms; dropping g ≠ 0 only enlarges the bound).
Singular series average. With z = 2 log_q n, S_q(g) <= (1 + o(1)) S_{<=z}(g) uniformly (g has <= n/z prime factors of degree > z), and S_{<=z}(g) = C_{<=z} sum_{D | W_z, D | g} kappa(D), kappa(P) = 1/(|P|-2), W_z = prod_{deg P <= z} P, C_{<=z} = prod_{deg P <= z}(1-(|P|-1)^{-2}). Since t | g, the D = tD' and D' terms pair up with factor 1 + kappa(t). Write Pr[D' | g] = 1/|D'| + E(D'). The 1/|D'| terms give exactly C_{<=z}(1 + kappa(t)) prod_{P ≠ t}(1 + kappa(P)/|P|) = q/(q-1) (per prime: |P|(|P|-2)/(|P|-1)^2 (1 + 1/(|P|(|P|-2))) = 1; at t: q(q-2)/(q-1)^2 (q-1)/(q-2) = q/(q-1)).
Lemma (Parseval). For t ∤ D', e = ord(t mod D'): E(D') <= 1/e + 3/M. Proof: E(D') = |D'|^{-1} sum_{lambda ≠ 0} |pi^(lambda)|^2 with pi^(lambda) = E psi_lambda(s) = E_{a<b} phi(a)phi(b), phi(a) = E_c psi_lambda(c t^a); |pi^| <= (|sum_a phi|^2 + M)/(M(M-1)) and |pi^| <= 1, so E(D') <= |D'|^{-1} sum_{lambda≠0} |pi^(lambda)|. Cauchy-Schwarz over c and Parseval for the multiset {t^a : a <= M} (multiplicities <= ceil(M/e)) give sum_{lambda ≠ 0} |sum_a phi_lambda(a)|^2 <= |D'| M ceil(M/e). Hence E(D') <= (ceil(M/e) + 1)/(M-1).
So E[S_q(g)] - q/(q-1) <= o(1) + C (sum_{D' | W_z, D' ≠ 1} kappa(D')/e_{D'} + (3/M) prod_{deg P <= z}(1 + kappa(P))) <= C rho_q + O(log n / n), rho_q := sum_{D' ≠ 1 squarefree, t ∤ D'} kappa(D')/e_{D'}.
rho_q bound (Romanoff analogue). T(y) := sum_{D' ≠ 1, e_{D'} <= y} kappa(D') <= prod_{P | A_y}(1 + kappa(P)) - 1, A_y = prod_{e <= y}(t^e - 1) of degree <= y^2. Counting prime factors by degree, T(y) << (1 + log_q y)^2 for all y, and for y <= q^{1/2}, A_y has <= y^2 prime factors, each with kappa <= 2/q, so T(y) <= exp(2y^2/q) - 1 <= 4y^2/q. Then rho_q = int_1^infty T(y) y^{-2} dy <= T(q^{1/3}) + O(int_{q^{1/3}}^infty (1 + log_q y)^2 y^{-2} dy) = O(q^{-1/3} log^2 q).
Conclusion. #{f in A : R(f) <= mu/2} <= 4 Var/mu^2 <= q^n (C rho_q + o(1)) + O(n q^n/|S|) + O(q^{23n/24}) = q^n (C rho_q + o(1)). Prime powers P^j (j >= 2) contribute sum_A <= 2|S| n q^{n/2} to sum R, so #{f : R(f) > mu/2 but no irreducible f + s} <= (2/mu) 2 |S| n q^{n/2} = o(q^n). QED.
Hostile notes. (1) Rests on GWX Thm 1.6 (uniform in deg g < n); not refereed. (2) The bound is a small constant, not o(1): an o(1) version needs the GWX asymptotic for F in fixed residue classes mod W_{z0} (then the small-prime local factors cancel exactly because s, s' are independent). (3) Budget is sharp in kind: for f(0) = 0 one constant is forced, and Prop D'/J show budget 2 fails on a positive proportion for q = 3, 5. (4) One-monomial version (S = {c t^a}): same proof with |S| = M(q-1) gives upper density <= C(rho_q + 1/q) for {f : f(0) ≠ 0, d_q(f) > 1}. (5) Integer counterpart: the same argument in Z needs a uniform Hardy-Littlewood prime-pair asymptotic for shifts up to N, open; Z analogue of the statement (all but a small proportion of N are p + 3 powers of 2) is not known to us.

## Theorem G (fixed q: exponential Gallagher bound; PROVED modulo GWX)
Statement. Fix odd q > 10^200 (so GWX Thm 1.6 applies). For every r >= 1, with C absolute,
limsup_n q^{-n} #{f in M_n : f(0) ≠ 0, no a in [1, n-r] and w with deg w < r such that f + t^a w is irreducible} <= C (1+r)^4 q^{-r}.
Hence the upper density of {f : f(0) ≠ 0, d_q(f) > r} and of {f : d_q(f) > r+1} is <= C (1+r)^4 q^{-r}. For r = 2: all but O(q^{-2}) of f with f(0) ≠ 0 are irreducible + (c t^a + c' t^{a+1}) (two ADJACENT monomials), which supersedes the O(q^{-1/3}) of Theorem AA.
Proof (same frame as AA). M = n - r, W* = {w : deg w < r, w(0) ≠ 0} (|W*| = (q-1)q^{r-1}), S = {t^a w : 1 <= a <= M, w in W*} (distinct: a = ord_t), |S| = M|W*|; R, mu, Var as in AA; diagonal term gives O(n q^n/|S|) = O(q^{n-r+1}/(q-1)) after normalization.
(i) Exact uniformity: if t ∤ D' and deg D' <= r-1 then t^a w mod D' is uniform (W_r and t W_{r-1} both map onto F_q[t]/D' uniformly, t is a unit), so E(D') = 0.
(ii) deg D' >= r: hat pi(lambda) = E_a (q 1[l_lambda ⊥ t^a W_r] - 1[l_lambda ⊥ t^{a+1} W_{r-1}])/(q-1); summing the indicator counts over lambda ≠ 0 (exactly M(|D'|q^{-r} - 1) and M(|D'|q^{1-r} - 1)) gives sum_{lambda≠0} |hat pi| <= 2|D'| q^{1-r}/(q-1), so E(D') <= 2q^{1-r}/(q-1) <= 3q^{-r}.
(iii) Any D' (t ∤ D'): Cauchy-Schwarz over w and Parseval for {t^a : a <= M}; for w not invertible mod D' the map lambda -> lambda_w has kernel of size |gcd(w,D')|, and E_w |gcd(w, D')| <= 2 * 2^{omega(D')} (a divisor G of degree >= r cannot divide w ≠ 0 of degree < r). So E(D') <= 2^{omega(D')+1}(1/e_{D'} + 2/M).
(iv) Error sum: sum_{D' | W_z, D' ≠ 1} kappa(D') E(D') <= 3q^{-r} T(q^r) + int_{q^r}^infty T'(y) y^{-2} dy + O(z^4/M), where T(y) = sum_{D'≠1, e_{D'} <= y} kappa(D') << (1 + log_q y)^2 and T'(y) = sum_{e_{D'} <= y} kappa(D') 2^{omega(D')} <= prod_{P | A_y}(1 + 2 kappa(P)) << (1 + log_q y)^4. This is << (1+r)^4 q^{-r} + o(1). The singular-series main term is exactly q/(q-1) as in AA. Chebyshev and the prime-power estimate finish as in AA. QED.
Monte Carlo check (CHECKED, sampling): for the block family the average of the truncated singular series S_{<=z}(s' - s) equals q/(q-1) up to relative error 0.0975 (q=5, r=1), 0.0115 (q=5, r=2), -0.0038 (q=7, r=2), 0.0026 (q=11, r=2), 0.0001 (q=13, r=3), 3000 samples each (/tmp script recorded in code/ss_mc.py), consistent with the main term and the q^{-r} error.
Remarks. (0) Taking r = r(n) -> infinity arbitrarily slowly gives: almost all f are within budget r(n) + 1 of an irreducible (the Gallagher form), with the explicit rate above. (0') The density bound is small only because q is huge; the same proof in Z (q = 2 analogue, block s = 2^a w, w odd < 2^r, conditional on uniform 2-point Hardy-Littlewood for shifts up to N with a power saving) would give density <= C r^4 2^{-r}: an exponential-rate Gallagher theorem, conditional. (1) Integer counterpart: Gallagher (1975) proved, unconditionally, density -> 1 as the number of powers of 2 grows, via the large sieve and orders of 2; an explicit exponential rate, or density 1 - O(epsilon) at budget 3, is not known to us in Z. Here the function field gets both from uniform prime pairs (GWX), whose Z analogue (uniform Hardy-Littlewood) is open. (2) As in AA, an o(1) bound at fixed r would need prime pairs in residue classes.

## Almost-all at fixed q: what the function field would need (HEURISTIC outline, not proved)
Target AA(q): for fixed q, the set of monic f of degree n with d_q(f) > 3 has density -> 0 (budget 2 when f(0) ≠ 0). In Z the analogue (almost all N are p + at most 3 powers of 2) is, to our knowledge, not known; Gallagher needs the budget to grow.
Second moment. Fix theta in (0,1), S = {h : wt h = k, supp h ⊂ [1, theta n)} (plus the forced constant when f(0) = 0), R(f) = #{h in S : f + h irreducible}. Condition on f mod W = prod_{deg Q <= D_0} Q. Then
Var(R | class)/E(R | class)^2 = 1/E(R | class) + avg_{h ≠ h'} [S_2(h - h'; class)/S_1(class)^2 - 1] + (error from the pair counts).
- Local factors at Q | W cancel exactly, because h and h' are independent (no covering issue arises for k >= 2 free monomials beyond what conditioning absorbs).
- For deg Q > D_0 the factor's mean is 1 + (P(Q | h - h') - 1/|Q|)/(|Q|(1 - 1/|Q|)^2). Primes with |Q| > |S|: P(Q | h-h') ≈ 1/|S|, total O(log n/|S|) -> 0. Primes with D_0 < deg Q <= log_q |S|: the excess is (1/|Q|) sum_{lambda ≠ 0} |E_{a,c} psi(lambda c t^a)|^{2k}, small when the orbit of t mod Q equidistributes in hyperplanes (|<t mod Q>| >> |Q|^{1/2}); the remaining Q (small order of t) are Romanoff-type and their contribution is a convergent tail as D_0 -> infinity.
- Input needed: UTP(theta): #{P monic irreducible deg n : P + g irreducible} = S_2(g) q^n/n^2 (1 + O(q^{-delta n})) uniformly for 0 < deg g <= theta n, in each residue class mod W.
Status of UTP in F_q[t]: Sawin-Shusterman (Annals 2022, Thm 1.1) prove the asymptotic with a power saving exponent uniform in h for q > 685090 p^2 (p odd), but with an h-dependent implied constant as stated; their Chowla theorem allows shifts up to any fixed power of X (stronger q condition). Extracting uniformity for deg g <= theta n from their proof would make AA(q) for large fixed odd q a theorem (after the outline above is written out). Integer counterpart: UTP is the uniform 2-point Hardy-Littlewood conjecture for shifts up to N^theta, open; so this is a transfer in the direction function field -> conjecture, not -> theorem.
Limit: AA(q) is a density statement. Erdős #10 needs the exceptional set to be polylogarithmic (block amplification: an exception at budget h + d yields C(n,d)(q-1)^d exceptions at budget h in F_q[t], trivially, by the Hamming ball), which a second moment cannot give.

## Proposition I (barrier for distribution-type arguments)
Let V = #{h : deg h < n, wt h <= k} and suppose V <= q^{n/2}. Fix f_0 and put I' = I_n minus (f_0 + {wt h <= k}). For every set T of monic degree-n polynomials, ||I' ∩ T| - |I_n ∩ T|| <= V <= q^{n/2}, while d_{I'}(f_0) > k. Hence any deduction of "d(f) <= k for all f" from estimates |I_n ∩ T| = M(T) + O(E(T)) with E(T) >= q^{n/2} (any test family: progressions, short intervals, Hayes classes, coefficient patterns) also applies to I' (with the constant doubled), and so is invalid. Since V ≈ q^{n H_q(k/n)} (H_q the q-ary entropy), such arguments cannot reach k < H_q^{-1}(1/2) n - O(log n): 0.110n (q=2), 0.16n (q=3), n/2 - O(n/log q) (q large). RH-quality inputs are therefore useless for bounded budgets: the needed error term is below V/n ≈ n^{k-1}(q-1)^k/k!, i.e. polylogarithmic in q^n, for sparse test sets. Integer mirror: deleting the primes in N - {s : s_2(s) <= k} (at most C(log_2 N, k) <= N^{1/2} of them) blocks every argument with error >= N^{1/2}, so such arguments stop at 0.110 log_2 N.

## Proposition E (reduction to sparse irreducibles)
FF(q,k) for degree n applied to f = t^n gives an irreducible t^n + h with wt(h) <= k: sigma_q(n) <= k+1. FF(2,4) gives sigma_2(n) <= 5 for all large n, the von zur Gathen-Nöcker conjecture (2005, Conj. 2.5), open. So the fixed-q analogue at budget 4 is at least as hard as an open problem; no current function-field technique gives bounded budget at fixed q.
Integer counterpart (shared fact): N = 2^L - 1 requires an L-bit prime with <= k zero bits. In F_2[t] the all-ones f gives the "few zeros" condition and f = t^n gives the "few ones" condition separately (no carries).

## Proposition F (fixed q, budget n/2 + O(log n))
For every q, n >= 2 and monic f of degree n, d_q(f) <= m := ceil(n/2 + log_q(n+4)).
Proof. I(f,m) = {f + h : deg h < m}. Put l = n - m and g* = t^n g(1/t). For monic g of degree n with g(0) ≠ 0, g -> g* is a bijection onto degree-n polynomials with constant term 1, preserving irreducibility; g in I(f,m) iff g* ≡ f* mod t^{l+1}. With chi over characters mod t^{l+1} trivial on F_q^* (q^l of them),
pi(I(f,m)) = q^{-l} sum_chi chi-bar(f*) pi_n(chi), pi_n(chi) = sum_{P monic irreducible, deg n, P ≠ t} chi(P).
Principal chi: pi_n(chi_0) >= (q^n - 2q^{n/2})/n. Nonprincipal chi: L(u,chi) is a polynomial of degree <= l with inverse roots of absolute value 1 or q^{1/2} (Weil; Rosen, Number Theory in Function Fields, Prop. 4.3, Thm 5.10), so |sum_{deg g = n} Lambda(g) chi(g)| <= l q^{n/2}; prime powers of degree n contribute <= 2q^{n/2}; so |pi_n(chi)| <= (l+2) q^{n/2}/n. Hence pi(I(f,m)) >= (q^m - 2q^{n/2-l} - (l+2)q^{n/2})/n > 0 when q^{m - n/2} > n + 4. Any P in I(f,m) has wt(f - P) <= m. QED.
Integer counterpart: RH gives s_2 budget (1/2 + o(1)) log_2 N; the shared unconditional 0.258 log_2 N beats this, so F is not a frontier result.

## Table T (CHECKED, exact)
max_f d_q(f) over all monic f of degree n (deg P = n):
- q=2: n=6,7,9 -> 3; n=8 and 10..35 -> 4 (n = 33..35 with code/f2cover40.c, 128-bit carry-less arithmetic; irreducible counts match the necklace formula; d=4 counts 37,871,597 / 76,758,666 / 155,983,228 of 2^33 / 2^34 / 2^35, all in class f(0)=0, f(1)=1). n = 36 exceeded node memory. Count of f with d=4 at n=32: 18,615,362 of 2^32 (0.43%). d(t^n) = 4 exactly for n in {8,13,16,19,24,26,27,32} (the degrees <= 32 without irreducible trinomials) and 2 otherwise; d(t^n + 1) = d(t^n) - 1; d(all-ones) <= 3 for n <= 32 (= 0 for n = 10,12,18,28). code/f2cover.c (Rabin test via carry-less multiply, bitset BFS); irreducible counts match the necklace formula.
- q=3: n=4..6 -> 2; n=7..20 -> 3. d(t^n) = 2 for 4 <= n <= 20. n=20: 6,593,851 of 3^20 f have d=3 (0.19%).
- q=5: n=3..12 -> 2.  q=7: n=3 -> 1, n=4..10 -> 2.
code/fpcover.c (sieve of products + BFS); cross-checked against f2cover at q=2, n=16. Independent brute force (code/crosscheck.py, galois irreducibility, exhaustive Hamming search) reproduces the full distance histograms for (q,n) = (2,8), (2,10), (2,12), (3,6), (3,7), (5,4).
Reproduce: `python3 -m ziglang cc -O3 -march=native -pthread code/f2cover.c -o f2cover && ./f2cover 32 128` (7 s on 128 threads).

## H: why d_2 >= 4 is common in F_2[t] but budget 4 is rare in Z
For f with f(0) = 0, f(1) = 1: h(0) = 1 and wt(h) even, so d_2(f) in {2} or >= 4, and d_2(f) >= 4 iff f + 1 + t^a is reducible for all 1 <= a < n (n-1 candidates, ~4 expected irreducibles): a positive proportion fails (Prop D gives a provable positive proportion). The two constraints come from the two degree-1 primes t (base) and t+1 (base - 1). In Z base 2, base - 1 = 1 is a unit, so after the parity cost (2^0) the budget-3 fallback has ~(log N)^2 candidates: failures are rare (first N needing 4 is 1,117,175,146). Any F_q[t] model with base t has t - 1 prime; with coefficient-free digits (q > 2, V2) the constraint disappears (c t^a ≡ c mod t-1), and the covering radius drops (Table T).

## Phase diagram in (q, n) (dictionary: q <-> base b, n <-> number of base-b digits)
| regime | budget | label |
|---|---|---|
| p > n, q >= n^2 4^n | <= 2 (Thm A) | PROVED |
| p > n, q >= C (n n!)^2 | 1 iff K(n,q), else 2 (Thm B) | PROVED |
| p = 2, n = 4, q = 4^s | >= 3 (A2) | PROVED |
| q >= n^C, p large | <= about 4 n log_q(n+2) (Sawin, Duke 2021, square-root cancellation in short intervals) | cited, not re-derived |
| every q | <= n/2 + log_q(n+4) (Prop F) | PROVED |
| q odd > 10^200 fixed, n -> infinity | budget <= r+1 for all but O(r^4 q^{-r}) of f (Thm G; AA is the weaker r = 2 sparse version) | PROVED mod GWX preprint |
| q = 2 fixed | >= 4 on a positive proportion (C, D) | PROVED |
| q = 3, 5 fixed | >= 3 on a positive proportion (D', J) | PROVED |
| counting-only arguments, error >= q^{n/2} | cannot go below H_q^{-1}(1/2) n (Prop I) | PROVED |
| q fixed, budget 4 (q=2) / 3 (q>=3) sufficient | implies von zur Gathen-Nöcker-type statements | open; CHECKED to n=35 (q=2), 20 (q=3) |
Integer reading: q >= n^C <-> b >= (log_b N)^C; the proved bounded-budget regimes all need b >= exp(c (log N)^{1/2}) or more, i.e. primes in intervals of length exp(O((log N)^{1/2})), far beyond RH. Erdős #10 is the corner q = 2 fixed, n -> infinity.

## Transfer analysis
| Step | Integer counterpart |
|---|---|
| parity t | f forces position 0 | exact: N even forces 2^0 |
| Kummer obstruction t^n - c | exact: 2^m - 1 = prod Phi_d(2) |
| covering congruences (Prop D) | exact: Erdős covering; F_2[t] needs odd moduli with multiplicity |
| Swan / Stickelberger parity of #factors | none: mu(N) has no discriminant-character formula in Z |
| extra prime t+1 = base - 1 | none for base 2 (2-1 = 1); present for base 3 (3^a ≡ 1 mod 2) |
| large q: Chebotarev on an F_q-line/plane of candidates (A, B(i)) | none for base 2. With base b = N^{1/n} the analogue is primes in [N - N^{2/n}, N]: beyond RH |
| RH budget n/2 (F) | GRH budget (1/2) log_2 N; beaten in Z unconditionally (0.258) |
| reduction to sparse irreducibles (E) | Mersenne target: primes with <= k zero bits |
| uniform prime pairs for all shifts deg g < n (GWX/Sawin, input to AA) | uniform Hardy-Littlewood prime pairs for shifts up to N: open; AA's Z analogue unknown |
| Romanoff-type sum rho_q (order of t mod D) | exact: Romanoff's sum over ord_d(2) |
Conclusion. The only regime where bounded budget is provable in F_q[t] is q -> infinity, and the step that makes it work (a free F_q-coefficient giving an algebraic family with large monodromy) has no counterpart for base 2. In the faithful regime (q fixed), the analogue is at least as hard as the open sparse-irreducible conjecture, and F_2[t] carries strictly more obstructions than Z (Swan parity, the prime t+1). The obstructions that do transfer (parity, cyclotomic/Kummer, coverings) are exactly those already known in Z.

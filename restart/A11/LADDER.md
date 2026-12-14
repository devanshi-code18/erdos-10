# A11 ladder: neighbours of Erdős #10

Notation. L = floor(log2 n). s_2 = binary weight. S_k(n) = {m <= n : s_2(m) <= k}, |S_k(n)| ~ L^k/k!.
Original: every large n has p prime with s_2(n-p) <= k (fixed k). Prior run (unrefereed, used not re-derived):
uniform congruence avoidance (absolute K for any finite set of odd primes); rough remainders up to
exp(c sqrt(loglog n)); f(n) <= 0.258 L (Järviniemi windows).

Labels: PROVED / CHECKED / HEURISTIC / HYPOTHESIS / DEAD END.

## Summary (closest proved variants, and where each ladder breaks)
A-axis (replace the prime), fixed budget:
  coprime to fixed Q [prior] -> rough to exp(c sqrt(loglog n)) [prior] -> prime factor > (log n)^C [T8] ||
  rough to (log n)^c [M1: joint mixing mod composite d + small-order primes] ||| P^+ > n^theta, P_2, squarefree,
  two squares, primes [M2: pointwise control of prime / prime-square divisors > (log n)^C of n - m on the polylog set].
  Squarefree has no finite local obstruction at budget K+2 [T6]: M2 is its only missing input.
k-axis (budget k = k(n)): rough to 2^{(1-eta)k}, so P_r at budget ~ L/r [T9]; squarefree at (1/10) log2 n [T4'] (eps log2 n under ABC); primes at
  0.258 log2 n [prior]. First failing: n^c-rough with k = o(L) [M4].
N-axis (restrict n): progressions/syndetic sets equivalent [T1]; Gallagher 1-eps; density one with k -> infinity [cor.];
  density one at fixed k = (e) + (f) of T7 [(e): power-saving PNT mod biased q <= X^delta, GRH-strength; (f): local].
B-axis (replace powers of 2): base 2^j equivalent [T1]; one n^{0.4767}-smooth shift [T3'', MPZ]; EH gives n^eps-smooth
  (still a dense shift set); {2^a 3^b} with k = 1 fails on density 1/6; squares: Linnik's k = 2 has no analogue.
The A-axis boundary in one line: we can TARGET a prime p <= (log n)^C of our choice to divide n - m (T8; any fixed
budget), but we cannot target p >> |S_k| ~ (log n)^k (S_k mod p misses most classes), and we cannot EXCLUDE all
primes (or prime squares) above (log n)^C (M1 for composite sieving, M2 for the large range). Every closer rung
(P^+ > n^theta, P_2, squarefree, rough to n^theta, primes) needs one of these.
Number fields with rational shifts: harder (prime values of a norm form on a sparse set) [DEAD END].

## Ladder (status at a glance)

| axis | rung | status |
|---|---|---|
| N | n restricted to a progression, or any N with N + S_j(.) covering all large n | PROVED equivalent to original (T1) |
| B | base 2 vs base 2^j | PROVED equivalent (T1) |
| B | one y-smooth shift, y = sqrt(n)(log n)^C | PROVED (T3, Bombieri-Vinogradov) |
| B | one y-smooth shift, y = n^{0.4767+eps} | PROVED (T3'', Polymath8a MPZ, uniform in residue) |
| B | y = n^eps | conditional on EH uniform in residue; still a dense B |
| B | y = n^theta, theta < 0.4767 | open; missing input = level > 1/2 + 7/300 to residue n |
| B | {2^a 3^b}, k = 1 | FAILS on positive density (6 | n) |
| A | integers coprime to fixed finite Q, fixed K | PROVED (prior run) |
| A | z-rough, z = exp(c sqrt(loglog n)) | PROVED (prior run) |
| A | z-rough, z = (log n)^c, fixed k | open; missing input M1 |
| A x k | z-rough with budget k(n): z = 2^{(1-eta)k} (k = eps L: n^{eps}-rough, P_{1/eps}) | PROVED (T9, linear sieve in a short interval) |
| A x k | n^c-rough with k = o(L) | open; input M4 (sieve level n^c for spread-out sparse sums) |
| N x k | density one with k(n) -> infinity | PROVED (Gallagher corollary) |
| N | density one at fixed k | open; input M3 |
| A | P^+(n - 2^a) >= c log n for some a | PROVED (T2), weak |
| A | P^+(n - m) >= (log n)^C, s_2(m) <= K(C) | PROVED (T8, Bourgain multilinear sums) |
| A | P^+(x) > n^theta, P_2, squarefree, sums of two squares, primes (fixed k) | open; all break at M2 |
| A | prime elements of a number field (rational shifts) | harder than original: DEAD END |
| A | squarefree with k = k(n): k <= (1/6+eps) L | PROVED (T4, elementary) |
| A | squarefree, k <= (1/10+eps) L | PROVED (T4', Filaseta-Trifonov / Tolev count) |
| A | squarefree, k <= eps L for every eps | conditional on ABC (Granville) |
| A | squarefree, k = 1 | Erdős #11, open (Granville-Soundararajan: tied to Wieferich primes) |
| A | squarefree, budget K+2: no finite local obstruction | PROVED (T6, from prior's avoidance) |
| A | primes, k = k(n) <= 0.258 L | prior run; k = o(L) open |

## T1 (PROVED). Equivalences
(a) Fix q >= 1, residue c. Original at budget k  =>  every large n ≡ c (q) is p + <= k powers (trivial).
Conversely if every large n ≡ c (mod q) is p + <= k powers, then every large n is p + <= k + ceil(log2 q) powers:
pick r in [0,q) with n - r ≡ c (q); s_2(r) <= ceil(log2 q); s_2(n-r-p) <= k and s_2(x+y) <= s_2(x)+s_2(y)
(carries only lower weight). Same proof for any N with: every large n has r, s_2(r) <= j, n - r in N.
So any restriction of n to a set that is "j-weight syndetic" is equivalent; only non-syndetic restrictions
(e.g. Gallagher-type density sets) can be strictly weaker.
(b) Base 4: 2^a = 4^{a/2} or 2·4^{(a-1)/2}, so <= k powers of 2 gives <= 2k powers of 4 (a power of 4 used twice is
allowed: repeats permitted); converse trivial. Same for 2^j with factor 2^{j-1}. Hence base 2^j is the same problem.
(c) Budget k(n) -> O(1) is the original; any proof must make the budget function bounded (no weaker form).

## T2 (PROVED). A large prime factor, weakly
Claim: for large n there is a in [0, L/2] with P^+(n - 2^a) >= c log n (absolute c > 0).
Proof. Let v = v_2(n), A = {a in [0, L/2] : a != v}. For a in A, v_2(n-2^a) = min(a,v) <= a, so the odd part
M_a of n - 2^a satisfies M_a >= (n/2)/2^{L/2} >= 2^{L/2-1}. Hence sum_{a in A} log M_a >= (L/2)(L/2-1) log 2.
Suppose every M_a is g-smooth. For odd p and j >= 1, p^j | M_a forces 2^a ≡ n (mod p^j), so a lies in one class
mod t = ord_{p^j}(2) and t > log2(p^j) >= j log2 p; also p^j <= n. So #{a in A : p^j | M_a} <= (L/2)/(j log2 p) + 1.
Summing over j <= log n / log p and multiplying by log p: <= (L ln2 /2)(1 + ln L) + log n = O(L log L).
Summing over odd p <= g: O(pi(g) L log L) >= L^2 log2 /4 - O(L), so pi(g) >> L / log L, i.e. g >> L. QED.
Hostile check: uniform in n (v handled); no hidden n-dependence. Weak: the "+1" term per prime power
(one exponent can always hit) is exactly the obstruction M2 below.

## T3 (PROVED). One smooth shift
Claim: there is B > 0 such that every large n is p + s with p prime and P^+(s) <= sqrt(n) (log n)^B.
Proof. x = n/2, Q = x^{1/2}(log x)^{-B0} with B0 from Bombieri-Vinogradov for exponent A0 = 3:
sum_{q<=Q} max_{(c,q)=1} |pi(x;q,c) - li(x)/phi(q)| << x (log x)^{-3}. Let A = Q/2 and
T = sum_{A<q<=2A, (q,n)=1} pi(x; q, n). BV (max over residues, so uniform in the residue n) gives
T >= li(x) sum' 1/phi(q) - O(x (log x)^{-3}). The number of q in (A,2A] coprime to n is >= A phi(n)/n - 2^{omega(n)}
>> A / loglog n (2^{omega(n)} = n^{o(1)}), so sum' 1/phi(q) >= sum' 1/(2A) >> 1/loglog n and
T >> x/(log x loglog x) > 0. Take q, p counted: p <= n/2, q | n - p. Then s = n - p = q b with q <= 2A and
b = s/q <= n/A. All prime factors of s are <= max(2A, n/A) = n/A << sqrt(n)(log n)^{B0}. QED.
Remark (where it breaks). The cofactor b = (n-p)/q is uncontrolled, so P^+(s) <= n/Q with Q the level of
distribution to the single residue n. Every improvement of the exponent 1/2 needs level > 1/2 for primes
≡ n (mod q) on average over q, uniformly in the residue n ~ x. Reaching the polylog set S_k is far beyond
any level: S_k is not a product set q·b with q in a long range.
T3' (HYPOTHESIS, superseded by T3''). BFI Thm 10 is stated for a fixed residue; not used.

## T3'' (PROVED, cited input). Smoother shifts beyond level 1/2
Claim: for every eps > 0, every large n is p + s with p prime and P^+(s) <= n^{143/300 + eps} (143/300 = 0.4767).
(Theorem 2.17(ii), without Deligne, would give 41/84 = 1/2 - 1/84 by the same proof; implication MPZ^{(2)} => MPZ not re-checked.)
Input (Polymath, "New equidistribution estimates of Zhang type", Algebra Number Theory 8 (2014)):
Claim 2.8 MPZ[w,d]: for I a bounded set in [1, x^d], Q <= x^{1/2+2w}, any primitive class a mod P_I
(may depend on x): sum_{q<=Q, q in S_I} |Delta(Lambda 1_{[x,2x]}; a mod q)| << x (log x)^{-A}, implied constant
independent of a. Remark 2.19: Theorem 2.17(i) gives MPZ[w,d] for 600w + 180d < 7 (2.17(ii), no Deligne:
MPZ^{(2)}, 168w + 48d < 1, which implies MPZ since smooth squarefree moduli are densely divisible).
Proof. x = n/4. Fix d small, w = 7/600 - d. I = {primes p <= x^d : p nmid n}; a = n mod P_I is primitive.
Q = x^{1/2+2w}, theta = 1/2+2w. Let r = floor(1.5 theta/d), so r d/2 < theta < r d. Let T be the set of
q = p_1 < ... < p_r in (Q/2, Q] with all p_i in J = I cap (x^{d/2}, x^d]. Count: choose p_1..p_{r-1} in J with
u = p_1...p_{r-1} in [Q x^{-d}, Q x^{-d/2}/4]; by Mertens the sum of 1/u over such tuples is >>_{r,d} 1 (J loses
only the O(1/d) primes dividing n); then p_r ranges over primes in (Q/(2u), Q/u], a subinterval of (2x^{d/2}, x^d],
>> Q/(u log x) of them (PNT). So #T >>_d Q/log x and sum_{q in T} 1/phi(q) >= #T/Q >>_d 1/log x. MPZ (applied with weights 1_T <= 1_{S_I}, which only drops terms) gives
sum_{q in T} sum_{x<p<=2x, p ≡ n (q)} log p >= x sum_{q in T} 1/phi(q) - O(x (log x)^{-2}) - (prime powers)
>> x/log x > 0 (prime powers: <= sum_{m <= 2x, m=p^j, j>=2} tau(n-m) log x = x^{1/2+o(1)}).
Take such p, q: s = n - p in [n/2, 3n/4], q | s, s = q b with b <= 2n/Q. P^+(q) <= x^d < 2n/Q.
So P^+(s) <= 2n/Q << n^{1/2 - 2w} = n^{1/2 - 7/300 + 2d}. QED.
Hostile check: uniformity in the residue n is exactly what Claim 2.8 provides ("may depend on x",
"not on a"); coprimality handled by deleting primes dividing n from I; T restricted inside S_I.
Breaking point (B-axis): P^+(s) <= n/Q, Q = level for primes to the single residue n with smooth moduli.
Under EH (uniform in residue, smooth moduli, level 1 - eps) the same proof gives P^+(s) <= n^{eps}: the shift set
becomes n^{eps}-smooth numbers, still of positive density rho(1/eps). No level of distribution reaches a shift set
of size n^{o(1)} such as S_k: the method needs B to contain q·[1, n/Q] for many q.

## B-axis notes
- B = {2^a 3^b}, k = 1 FAILS on a positive-density set (PROVED): if 6 | n then n - 2^a 3^b is even (a >= 1) or
  divisible by 3 (a = 0, b >= 1); only n - 1 remains. So every n ≡ 0 mod 6 with n - 1 composite, n not of the form
  2 + 4^c or 3 + 3^b (the cases n - 2^a3^b = 2 or 3), is not p + 2^a 3^b (density 1/6). Enriching B with a second generator does not remove local
  obstructions at k = 1; for k >= 3 the rung is open with the same barrier M2.
- B = squares: k = 2 PROVED (Linnik: every large n = p + x^2 + y^2); k = 1 is Hardy-Littlewood (open). The
  squares-ladder breaks between k = 1 (|B| = n^{1/2}) and k = 2 (B + B of density 1/sqrt(log n)); for powers of 2 the
  shift set S_k stays polylog for every fixed k, so no k is analogous to Linnik's k = 2.
- B = interval [0, n^{0.525}] PROVED (Baker-Harman-Pintz), |B| = n^{0.525}; T3'' uses dense smooth B. Every
  every-n result known to me uses a B of size >= n^{1/2-o(1)} with interval or product structure.

## T4 (PROVED). Squarefree with a growing budget
Claim: for every eps > 0 and large n there is a squarefree x <= n with s_2(n - x) <= (1/6 + eps) log2 n.
Proof. h = n^{1/3+eps}, I = (n-h, n]. P = (1/4) log h. Count x in I with p^2 | x for some prime p:
(i) p <= P: by inclusion-exclusion over d | prod_{p<=P} p, #{x in I : p^2 nmid x for all p <= P}
    = h prod_{p<=P}(1-p^{-2}) + O(2^{pi(P)}) >= 0.607 h - h^{1/2} (2^{pi(P)} <= h^{1/4}).
(ii) P < p <= h: at most sum (h/p^2 + 1) <= h/P + pi(h) = o(h).
(iii) p > h: each p^2 has at most one multiple p^2 r in I, with r <= n/h^2. For fixed r, p lies in
    (sqrt((n-h)/r), sqrt(n/r)], an interval of length <= h/sqrt(n r) < 1 (h < sqrt n), so <= 1 + h/sqrt(nr) values.
    Total <= sum_{r <= n/h^2} (1 + h/sqrt(n r)) <= n/h^2 + 2 = n^{1/3-2eps} + 2 = o(h).
So I contains >= 0.6 h squarefree x. With b = n - x in [0,h), J = ceil(log2 h): the number of b < 2^J with
s_2(b) > (1/2+delta)J is <= 2^J exp(-2 delta^2 J) = o(h) (Hoeffding). Hence some squarefree x in I has
s_2(n - x) <= (1/2+delta) J <= (1/2+delta)(1/3+eps) L + 1. Take delta, eps small. QED.
Hostile check: all bounds uniform in n; (iii) uses only h < sqrt(n); no dependence on n's digits.
T4' (PROVED, cited input): Filaseta-Trifonov give Q(x,h) >= c_1 h squarefree numbers in (x, x+h] for
h = c x^{1/5} log x (positive proportion, as their proof shows; stated by Tolev, IJNT 2006, who also proves
Q(x,h) ~ 6h/pi^2 when h/(x^{1/5} log x) -> infinity). The T4 argument with h = n^{1/5+eps} then gives budget
(1/10 + eps) log2 n. Conditional: ABC implies a positive proportion of squarefree numbers in every (x, x + x^eps]
(Granville), hence budget eps log2 n for every eps > 0.
Comparison: primes 0.258 L (prior). Squarefree k = o(L) open: needs squarefree numbers in n - S with S digit-sparse
of size n^{o(1)} ... the large-square divisors p > n^{o(1)} on a sparse set (M2 again).

## T9 (PROVED, classical sieve). Rough / almost-prime remainders with budget k: z = 2^{(1-eta)k}
Claim: for every eta > 0 there is k_0 such that for k >= k_0 and n >= 2^{2k} there is m with s_2(m) <= k and n - m
free of prime factors < 2^{(1-eta)k}. With k = eps log2 n: n - m is n^{(1-eta)eps}-rough, hence a P_r with
r = floor(1/((1-eta) eps)). (Supersedes T5 as a rung: T5 only reached exp(k/(700 ln k)).)
Proof. J = ceil(2k/(1+2 delta)), y = 2^J, I = (n - y, n]. Linear (Rosser/Iwaniec or Selberg) lower-bound sieve on the
interval I, sifting primes p < z = D^{1/s}, D = y/J^3, s = 2 + eta/2: the remainders satisfy |r_d| <= 1, so
#{x in I : (x, P(z)) = 1} >= y V(z)(f(s) - o(1)) - D >> y/log y, with f(s) > 0 for s > 2 (Friedlander-Iwaniec,
Opera de Cribro, Thm 11.13 / linear sieve). Write b = n - x in [0, 2^J): at most 2^J exp(-2 delta^2 J) of them have
s_2(b) > (1/2 + delta)J (Hoeffding), which is o(y/log y) for delta = J^{-1/3}. So some sifted x has
s_2(n - x) <= (1/2+delta) J <= k + 1 (adjust J by one). Its prime factors are >= z = (y/J^3)^{1/(2+eta/2)} >= 2^{(1-eta)k}
for large k. QED.
Remarks. Squarefree analogue is T4 (budget L/6 from intervals of length n^{1/3+eps}); primes: 0.2625 L from
Baker-Harman-Pintz intervals, 0.258 L from Järviniemi windows (prior). Sharper P_2-in-short-interval theorems would
give P_2 at about (theta_2/2) L with theta_2 the best P_2 interval exponent (not used here).
Large prime factor, same budget (PROVED, elementary): for y = n^theta, theta < 1/2, all but (theta + o(1)) y of the x in
(n - y, n] have P^+(x) > y (the product of the y-smooth ones divides prod_{p<=y} p^{e_p}, e_p = sum_{x in I} v_p(x)
<= y/(p-1) + log n/log p, of log-size <= y log y + O(y) + pi(y) log n, while each such x is >= n/2). With y = 2^J and the
same Hoeffding step: s_2(n - x) <= k and P^+(x) > 2^{(2-eta)k}, for k <= (1/4 - eta) log2 n.
CHECKED (checks/mixing_scan.py, outputs checks/scan_*.txt): Dev(d) = sum_{u≢0} |mu(u/d)|^k for A = 60, k = 8, odd d <= 6001:
the 15 worst moduli all have ord_d(2) <= 30 (4095, 5461, 2047, 4097 = 2^12+1, ...); max Dev over d with ord_d(2) > A is 1.11
versus 4.33 overall. Supports: bad moduli for sparse sums are those with small multiplicative order of 2.
Where it breaks (k-axis for almost-primes): intervals cap z at 2^{O(k)}; an n^c-rough remainder with k = o(L) needs the
sparse set S_k(n) (positions spread over [0, L)), whose size L^k/k! allows level n^c once k >> L/log L. Missing input M4:
sieve level n^c for sums of k ~ C L/log L powers of 2, i.e. equidistribution modulo d <= n^c on average over d; the
bad moduli are d with small ord_d(2) (periodic binary expansions of u/d), the rest is a digital-Fourier estimate of
Mauduit-Rivat type. With fixed k only the sparse-exponent methods (prior run, T8) give anything.

## T5 (PROVED; superseded as a rung by T9, kept as a mixing lemma). Sparse sums: z = exp(k/(700 ln k))
Claim: there is k_0 such that for large n and every integer k in [k_0, log2 n] there is m <= n with s_2(m) <= k + 1
and n - m free of prime factors < z := exp(k/(700 ln k)). Examples: k = C lnln n · lnlnln n gives z = (ln n)^c;
k = eps log2 n gives z = n^{c eps/lnln n}. (Prior run: fixed K reaches z = exp(c sqrt(loglog n)); this rung trades a
slowly growing budget for a much larger sifting range.) Information limit of any equidistribution argument:
|S_k| ~ L^k must exceed the level D = z^{O(1)}, i.e. k >> ln z/ln L; T5 is within a factor ln L · lnln z of it.

Notation: A >= 2B, mu(t) = A^{-1} sum_{a=1}^{A} e(2^a t). For phi real, G_B(phi) = #{0 <= j < B : ||2^j phi|| >= 1/4}.
Lemma F1. d > 1 odd, B >= log2 d, u not ≡ 0 (d): G_B(u/d) >= 1; and #{u in [1,d) : G_B(u/d) = i} <= 2 C(B,i).
Proof. ||u/d|| >= 1/d; if ||x|| < 1/4 then ||2x|| = 2||x||; if all j < B fail then ||2^{B-1}u/d|| >= 2^{B-1}/d >= 1/2,
contradiction. For the count: ||2^j phi|| >= 1/4 iff binary digits j+1, j+2 of frac(phi) differ (no boundary cases:
d odd). Distinct u in [0,d) differ in the first B+1 digits (they are >= 1/d > 2^{-B-1} apart), and a string of B+1
digits with i changes among its B adjacent pairs is fixed by its first digit and the change positions. QED.
Lemma F2. |mu(t)| <= 1 - 0.29 (N(t) - 1)/A, N(t) = #{a in [1,A] : ||2^a t|| >= 1/4}.
Proof. Take a subset G' of the good a (a <= A-1) with gaps >= 2, |G'| >= (N-1)/2. For a in G',
|e(2^a t) + e(2^{a+1} t)| = |1 + e(2^a t)| = 2 cos(pi ||2^a t||) <= sqrt 2. So |sum| <= A - (2 - sqrt 2)|G'|. QED.
Lemma F3 (mixing). d odd, d < D, B = ceil(log2 D), A >= 2B, x = exp(-0.145 k/B), Bx <= 1:
d^{-1} sum_{u ≢ 0 (d)} |mu(u/d)|^k <= 5.4 B x / d.
Proof. Blocks [1+(b-1)B, bB], b = 1..M, M = floor(A/B) >= A/(2B). N(u/d) >= sum_b G_B(sigma_b(u)/d), sigma_b(u) = 2^{1+(b-1)B} u mod d,
a bijection of the nonzero classes. By F2, |mu|^k <= e^{0.29k/A} prod_b f(sigma_b u), f(v) = exp(-0.29 k G_B(v/d)/A).
Hoelder: sum_u prod_b f(sigma_b u) <= prod_b (sum_u f(sigma_b u)^M)^{1/M} = sum_u f(u)^M <= sum_{u≢0} exp(-0.145 (k/B) G_B(u/d)).
By F1 this is <= sum_{i>=1} 2 C(B,i) x^i = 2((1+x)^B - 1) <= 4 B x (Bx <= 1); e^{0.29 k/A} <= e^{0.29}. QED.
CHECKED numerically: d in {255,257,341,511,999,1001,1023}, A = 120, k in {20,60,120}: true left side <= bound in every
case (bound is lossy by many orders of magnitude).
Proof of claim. N = n or n - 1 (odd), a_i uniform in [1,A], A = L - ceil(log2 k) - 2, m = sum_{i<=k} 2^{a_i} <= N/2,
N - m odd. For odd d < D: |#{tuples : d | N-m}/A^k - 1/d| <= d^{-1} sum_{u≢0} |mu(u/d)|^k <= 5.4 B x/d (Fourier + F3):
the local density is exactly g(d) = 1/d. Fundamental lemma (Friedlander-Iwaniec, Opera de Cribro, Lemma 6.3,
kappa = 1, D = z^20, K = 2: error e^{-10} 2^{10} < 0.05): #{tuples : (N-m, P(z)) = 1}/A^k >= 0.95 V(z) - sum_{d<D} 5.4 B x/d
>= 0.95 V(z) - 5.4 B (ln D + 1) x. With l = ln z = k/(700 ln k): B <= 28.86 l + 1, 0.145 k/B >= 3.5 ln k, so the error is
<= 3200 l^2 k^{-3.5} < 0.25/l <= V(z)/4 for k >= k_0; Bx <= 1 and A >= 2B also hold. QED.
Hostile check: g(d) exactly 1/d for every odd d (no small-order correction), constants absolute, uniform in n;
parity via N; the only cited input is the fundamental lemma.
Where it breaks: for fixed k the walk on Z/d with steps 2^a cannot mix once d is large: for d = 2^t - 1 the k-fold
sums take <= C(t+k, k) values, so mixing needs k >> t/ln t, and T5 gives only bounded z. Reaching z = n^theta needs
k >> theta L/ln L by the information limit, and T5 needs k >> theta L ln L > L: no almost-primes with budget o(L)
from this method. Fixed k beyond the prior run's exp(c sqrt(loglog n)) needs M1.

## T8 (PROVED, cited input). A prime factor > (log n)^C with a fixed budget
Claim: for every C >= 1 there is K = K(C) such that every large n has m <= n, s_2(m) <= K, and a prime p in
[L^C, 2L^C] with p | n - m. In particular P^+(n - m) >= (log2 n)^C. (T2: k = 1 gives only >> log n.)
Input (Bourgain, GAFA 18 (2009), "Multilinear exponential sums in prime fields under optimal entropy condition on the
sources"; restated as Theorem A in Bourgain, "On exponential sums in finite fields" (2010)): for 0 < d < 1 and r >= 2
there is d' = d'(d, r) > 0 such that for p large and A_1..A_r in F_p with |A_i| > p^d and prod |A_i| > p^{1+d},
|sum_{x_i in A_i} e_p(x_1...x_r)| < p^{-d'} |A_1|...|A_r|.
Proof. d = 1/(2C+1), r = ceil(2/d), A = L - ceil(log2 K) - 2, l = floor(A/r). Primes p in [L^C, 2L^C] with
ord_p(2) < l divide prod_{t<l}(2^t - 1), so there are <= l^2 of them; pick p in the range with ord_p(2) >= l.
G = {2^b mod p : 0 <= b < l} has l distinct elements; l > p^d and l^r > p^{1+d} for large L.
Let a = b_1 + ... + b_r with b_j i.i.d. uniform on [0,l). For h ≢ 0 (p):
E e_p(h 2^a) = l^{-r} sum_{x_j in G} e_p(h x_1...x_r), so |E e_p(h 2^a)| < p^{-d'} (Theorem A with A_1 = hG).
Take m = 2^{a^{(1)}} + ... + 2^{a^{(K)}} with K i.i.d. copies, K = floor(1/d') + 1. Then
P(m ≡ n (p)) = 1/p + O(max_h |E e_p(h 2^a)|^K) = 1/p + O(p^{-d'K}) > 0. Each exponent <= r(l-1) <= A, so m <= K 2^A <= n/2
and n - m >= n/2 > p. QED.
Hostile check: d' depends only on (d, r), hence only on C; the choice of p depends on n only through L; no sieve
needed (one prime). Uniform in n.
Where it breaks: P^+ > n^theta needs p ~ n^theta >> |S_K| ~ L^K, so S_K mod p cannot cover residues; one needs
n in S_K + pZ for SOME prime p ~ n^theta, i.e. a prime factor of one of the polylog many numbers n - m: M2.
Consequence for M1 (rough rung at z = (log n)^c, fixed K): single-prime equidistribution of K-sums with weighted
exponents holds for every prime p <= L^C with ord_p(2) >= L/r (this theorem's argument). What is still missing:
(i) joint mixing modulo composite d (products of such primes) at sieve level D = z^s, with non-multiplicative
corrections from (ii) primes with ord_p(2) < p^d, where K-sums take <= ord^K values and cannot mix.

## T6 (PROVED, corollary). Squarefree rung has no finite local obstruction at an absolute budget
Let K be the absolute budget of the prior run's uniform congruence avoidance (odd primes, one forbidden class each).
For any finite set P of odd primes and any n, there is m with s_2(m) <= K + 2 and p^2 nmid n - m for all p in P,
and 4 nmid n - m. Proof: avoiding n mod p already avoids n mod p^2; fix the two lowest bits with <= 2 extra powers
placed below the K exponents (choose the K exponents >= 2, then add r in {0,1,2,3}, s_2(r) <= 2, with n - r - m ≡ 1 (4);
adding r changes residues mod p, so apply the avoidance theorem to the forbidden classes n - r mod p for the chosen r).
So for budget >= K + 2 the squarefree problem has no covering-type obstruction at all (k = 1 does: Granville-Soundararajan
link to Wieferich primes); the only missing input is M2 (prime-square divisors p^2, p > (log n)^C, of n - m on the polylog
set). The same holds for every rung defined by excluding divisibility by a set of moduli.

## N-axis notes
- Density one with k(n) -> infinity (any rate) is PROVED from Gallagher: lower density of P + S_{k(eps)} >= 1 - eps gives
  E_{k(eps)}(X) <= 2 eps X for X >= X_0(eps); for n >= N_1(eps), k(n) >= k(eps), so E(X) <= N_1(eps) + 2 eps X.
- Density one at a FIXED k: open (HEURISTIC isolation, M3 below). Positive-density failures exist at k = 1 (Erdos covering);
  at k = 2 Ding-Sun-Zhao give X^{1-o(1)} failures (density zero).
- Exceptional set polylog at some fixed k is equivalent to the original (prior run, block amplification).
So along N: Romanoff (positive density, k = 1) -> Gallagher (1 - eps, k(eps)) -> [density 1, fixed k: open, M3]
-> [E_k(X) <= X^{1-delta}: open] -> [E_k(X) polylog <=> original].

## A-axis: number fields and other sets
- Prime elements of O_K with rational shifts (powers of 2): pi = alpha - m prime means N(alpha - m), a quadratic (or
  degree [K:Q]) polynomial in m, is prime (up to units): prime values of a polynomial along the polylog set S_k.
  Strictly harder than the original (which is the degree-1 case). With shifts from a 2-dim set (powers of 2 and of
  2·omega) the candidate set is still polylog. DEAD END as a ladder step toward easier ground.
- Sums of two squares: membership depends on every prime ≡ 3 (4) dividing to an odd power, including primes > (log n)^C:
  open, same input M2 (plus dimension-1/2 sieve; no parity barrier issue at the level of upper bounds).
- P_2: sieve on a polylog set cannot reach level n^{1/2}; open (A03's angle), M2.

## Missing inputs (the single ingredient where each first failing rung breaks)
M1 (z-rough, z = (log n)^c, fixed k). Single primes are fine (T8: weighted exponents + Bourgain's multilinear bound give
equidistribution of K-sums mod every prime p <= L^C with ord_p(2) >= L/r). Missing: (i) joint equidistribution modulo
composite d = p_1...p_j <= z^s (a multilinear bound in Z/d with every prime factor of d in range), and (ii) a way to merge
the primes with ord_p(2) < p^d (K-sums take <= ord^K values, no mixing; handled by the prior run only up to
exp(c sqrt(log L))) into a sieve with non-multiplicative local densities. Note: plain short sums
sum_{a<N} e_p(h 2^a) with N < p^{1/2} are not known to be small for individual p; T8 avoids them by weighting exponents.
M2 (every rung needing a prime factor > (log n)^C: P^+ > n^theta, P_2, squarefree, two squares, primes; fixed k):
for an individual n, a bound on #{m in S_k(n) : n - m has a prime (or prime-square) divisor in (Y, sqrt n]} better
than |S_k|·(log n/log Y). Counting gives each prime power one free exponent ("+1" term), so only Y ~ L is reachable.
Averaged over n the bound is trivial (sum_n #{(m,p)} ~ X|S|/Y), so this is the pointwise-vs-average barrier.
Squarefree k = 1 additionally needs Wieferich-type input (Granville-Soundararajan Thm 1); for k >= 2 no covering
obstruction remains and M2 is the only missing input (HEURISTIC: by the uniform congruence avoidance analogue mod p^2).
M3 (density one at fixed k). Refined by T7 below to one region of the circle.

## T7. Density one at fixed k: what is proved and what is missing
Setup: X large, A = log2 X - O(log k), m(a) = 2^{a_1}+...+2^{a_k}, a in [1,A]^k, R(n) = sum_a Lambda(n - m(a)) for odd
n in (X,2X]. Lam~ any model of Lambda (major-arc model of level Q0 = (log X)^B, or W-trick model). E(alpha) =
sum_{x<=2X} (Lambda - Lam~)(x) e(x alpha), F(alpha) = sum_{a=1}^{A} e(2^a alpha).
(a) PROVED (exact, Parseval): sum_n |R(n) - R~(n)|^2 = int_0^1 |E(alpha)|^2 |F(alpha)|^{2k} d alpha, R~ from Lam~. Hence
    #{n odd : R(n) = 0} <= #{n odd : R~(n) < 2 delta A^k} + (delta A^k)^{-2} int |E|^2 |F|^{2k}.
(b) PROVED: int_0^1 |S_Lambda|^2 |F|^4 << X A^4 (S_Lambda = sum Lambda(x)e(x alpha)). Proof: expand as sum_h c(h) sum_x
    Lambda(x)Lambda(x+h), c(h) = #{2^{a1}+2^{a2}-2^{a3}-2^{a4} = h}; c(0) <= 2A^2; Selberg's upper bound
    sum Lambda(x)Lambda(x+h) <= C S(h) X; S(h) <= C sum_{d | h, d odd sqfree} 1/phi_2(d); #{tuples : d | h} <= A^3(A/ord_d(2)+1);
    sum_d mu^2(d)/(phi_2(d) ord_d(2)) < infinity (Romanoff's lemma with the extra (loglog d)^2 from phi_2 absorbed:
    sum_{ord_d(2) <= x} (loglog d)^2/d << (log x)^3) and sum_{d<=4X} mu^2(d)/(phi_2(d) A) = O(1). Same for Lam~.
    Consequence: the region |F| <= eta A contributes <= C eta^{2k-4} X A^{2k}: negligible once k >= k(eta).
(c) PROVED: meas{alpha : |F(alpha)| >= eta A} <= 2^{-(1 - H(g))A}, g = 3.45(1-eta) + 1/A (H = binary entropy).
    Proof: Lemma F2 gives N(alpha) <= g A, N = #{a <= A : binary digits a+1, a+2 of alpha differ}; for uniform alpha these
    digit-change indicators are i.i.d. Bernoulli(1/2) (the digits are), so P(N <= gA) <= 2^{-(1-H(g))A}.
(d) PROVED: let I = 1 - H(g) and delta > 1 - I. On E_eta = {|F| >= eta A}, the part where alpha has Dirichlet
    denominator q in [X^delta, X^{1-delta}] (approximation level X^{1-delta}) contributes
    <= meas(E_eta) sup |E|^2 << X^{-I} (X^{2-delta} log^8 X + Q0^2 X^{2-2delta}) = o(X) (Vinogradov's bound
    |S_Lambda| << (X q^{-1/2} + X^{4/5} + (Xq)^{1/2}) log^4 X; the model sum is << Q0 X^{1-delta} there).
(e) MISSING (the single analytic input, M3'): int over E_eta intersected with the arcs |alpha - c/q| <= 1/(q X^{1-delta}),
    Q0 < q <= X^delta, of |E|^2 is o(X). Only "biased" c/q matter (binary expansion of c/q with few digit changes per
    period, forcing small ord_q(2), e.g. q | 2^s - 1). Needed: primes equidistributed (mean square over intervals of
    length q X^{1-delta}) modulo such q <= X^delta with relative error o(1). Gallagher's prime number theorem for
    q <= x^delta saves only e^{-c/delta} (plus a possible Siegel term): exactly one notch short. HEURISTIC: GRH supplies
    (e) with delta < 1/4 (window error q sqrt(X) log^2, at most X^{delta(1+H')} biased fractions), so GRH + (f) would give
    density one at every fixed k >= k0 (choose eta with I(eta) > 3/4). Not verified in detail.
(f) MISSING (local): for most n the model count R~(n) >= delta A^k, uniformly as delta -> 0 (no atom at 0 of the
    limiting local density). For k = 1 this FAILS (Erdos coverings: atom at 0); for k >= 2 plausible; the second moment
    only gives the Gallagher-type bound 1 - eps(k) because the local density genuinely fluctuates at fixed k.
    Reformulation (PROVED): with exponents profinite-uniform (a in Zhat^K) and n uniform in Zhat (odd part),
    rho_w(n) := P_a(p nmid n - m(a) for all odd p < w)/V(w) is a nonnegative martingale in w (for fixed a, n mod a new
    prime p is uniform and independent, giving the factor 1 - 1/p exactly), bounded in L^2: E rho_w^2 = Gamma_w <=
    sum_{d odd sqfree} mu^2(d) P(d | m(a) - m(a'))/phi_2(d) <= sum_d mu^2(d)/(phi_2(d) ord_d(2)) < infinity (Romanoff).
    So rho_w -> rho_inf in L^2, E rho_inf = 1, and (f) at budget K is exactly: P(rho_inf = 0) = 0. At K = 1 this fails
    (Erdos coverings put positive mass at 0); Paley-Zygmund gives P(rho_inf > 1/2) >= 1/(4 Gamma_inf), and
    Gamma_inf -> 1 as K -> infinity (T5 mixing), recovering Gallagher's 1 - eps(K).
    Pointer: (f) follows from a uniform-in-n QUANTITATIVE form of the prior run's congruence avoidance,
    P_a((n - m(a), W_w) = 1) >= c_K V(w) for all n and w (HYPOTHESIS). The prior run's atom bound (2) (sum of K uniform
    elements of cosets of a subgroup of order d in F_p has atoms <= 1/p + C_A d^{-A}) makes the excess over independent
    local factors summable (sum_d d · d^{-A} < infinity), which is the main input such a bound needs; the remaining
    issue is dependence through shared exponents (covering-system distortion method). For K = 2 a uniform bound is
    presumably false (the prior run's Fermat-number construction kills all short shifts on X^{1-1/b} inputs), but those
    inputs have density 0, so (f) itself may still hold at K = 2.
So the density-one rung at fixed k reduces to (e) + (f); with k -> infinity both become easy (T5 mixing kills the
fluctuation in (f), and eta -> 1 shrinks (e)), which is Gallagher's theorem.


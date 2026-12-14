# A06: conditional theory for Erdos #10. Results (v3)

Labels: PROVED / CHECKED / HEURISTIC / CITED / OPEN.

## 0. Notation
- P_37 = 2*3*5*...*37, V_37 = prod_{p<=37}(1-1/p) = 0.148721..., M = lcm{ord_q(2): q odd prime <= 37} = 27720
  (orders 2,4,3,10,12,8,18,11,28,5,36 for q = 3,5,7,11,13,17,19,23,29,31,37).
- f(n) = min_{p <= n prime} s_2(n - p). YES(K): f(n) <= K for all large n.
- Odd n, three powers (the main family). L = L_3(n) = floor(log2(n/6)),
  T(n) = { 2^{a_1}+2^{a_2}+2^{a_3} : 1 <= a_i < L }  (set; m <= 3 2^{L-1} <= n/4, so n - m in [3n/4, n], n - m odd),
  R(n) = #{ m in T(n) : gcd(n-m, P_37) = 1 },  Pred(n) = R(n)/(V_37 ln n),  s(n) = #{ m in T(n) : n - m prime }.
- All n, K powers: L_K(n) = floor(log2(n/(2K))), S_K(n) = { sum_{i<=K} 2^{a_i} : 0 <= a_i < L_K(n) },
  R_K, Pred_K, s_K defined in the same way.
- "Free exponents": odd n with K powers has K free exponents (all >= 1); even n with K powers has K-1 (one exponent
  is forced to be 0 by parity). The family size is ~ L^{#free}, the prediction ~ L^{#free - 1}.

## 1. Hypotheses (threshold function T_0: N -> R_{>0})
- H_odd(T_0): there is n_0 such that every odd n >= n_0 with Pred(n) >= T_0(n) has s(n) >= 1.
- H_K(T_0): the same for all n >= n_0 and the family S_K(n).
- Stronger forms, each implying the threshold form with T_0 = O(log n):
  LIL form s >= Pred - sqrt(c Pred ln n); ratio form s >= theta Pred when Pred >= T_0;
  asymptotic form s = Pred (1 + O((log n)^{-eta})).
- Calibration: if the members n - m were prime independently with probability ~1/(V_37 ln n), then
  P(s(n) = 0) <= exp(-Pred(n)), and Borel-Cantelli is sum_n exp(-T_0(n)) < infinity: T_0(n) = (1+eps) ln n.

## 2. Lemma A2 (2-avoidance through 37) — CHECKED
For every choice of residues r_q mod q at the odd primes q <= 37 there are exponents 1 <= t_1 < t_2 <= 60 with
2^{t_1} + 2^{t_2} != r_q (mod q) for every such q. Certificate avoid37_pairs_cert.json: 62 bundles of 8 pairs; for each
of the 1155 residue choices at 3,5,7,11 a whole bundle avoids them; inside a bundle the 8 sums are pairwise distinct
mod each of 13,17,19,23,29,31,37, so these 7 primes exclude at most 7 of the 8 pairs.
Verify: python3 verify_avoid37_pairs.py (0.1 s). Lemma A3 (triples, avoid37_cert.json) is also CHECKED and follows from A2.

## 3. Lemma R (rough members) — PROVED (uses A2)
For odd n with L = L_3(n) >= 2:  R(n) >= (L-1) (floor((L-1)/M) - 1)^2 / 6.
Proof. Fix a_3 in [1, L-1]. Apply A2 to r_q = (n - 2^{a_3}) mod q: get t_1 < t_2 in [1,60]. Choose a_i in [1, L-1],
a_i = t_i (mod M), a_i != a_3 (i = 1,2). Each class has >= floor((L-1)/M) members, a_3 lies in at most one of the two
classes, and t_1 != t_2 (mod M), so there are >= (floor((L-1)/M) - 1)^2 such (a_1,a_2), all with a_1,a_2,a_3 distinct.
Since ord_q(2) | M, 2^{a_i} = 2^{t_i} (mod q), so n - m != 0 (mod q) for all odd q <= 37; n - m is odd and > 37.
m has the three binary digits a_1,a_2,a_3, so each m comes from at most 3! ordered triples. QED
Corollary. If log2 n >= 4M + 10 then L - 1 >= (log2 n)/2 and floor((L-1)/M) - 1 >= (log2 n)/(2M), hence
  Pred(n) >= kappa (log2 n)^2,  kappa = 1/(48 ln2 M^2 V_37) = 2.6e-10.
(The same proof with A3 gives, for all n, R_4(n) >= floor((L_4 - 2)/M)^3 and Pred_4(n) >= 5.7e-14 (log2 n)^2.)

## 4. Theorem A* (main) — PROVED
If H_odd(T_0) holds with T_0(n) <= kappa (log2 n)^2 for large n (in particular T_0 = o(log^2 n), e.g. the calibrated
T_0 = (1+eps) ln n), then every sufficiently large odd n is a prime plus three powers of 2 and every sufficiently large
even n is a prime plus four powers of 2. So YES with budget K = 4, which is optimal (f(n) >= 4 infinitely often).
Proof. Odd n >= max(n_0, 2^{4M+10}): Pred(n) >= T_0(n) by the Corollary, so some n - m = p is prime with m in T(n).
Even n: apply this to n - 1 and add 2^0. QED
Corollaries (PROVED): the LIL form (any c), the ratio form (T_0 = o(log^2)), the asymptotic form (any eta > 0) each imply
YES(4). Theorem A (all n, four powers): H_4(T_0) with T_0 <= 5.7e-14 (log2 n)^2 implies YES(4) (same proof with A3).

## 5. Theorem A' (exceptional set) — PROVED
If the implication in H_odd(T_0) (T_0 = o(log^2)) holds for all odd n outside E with #(E cap [1,X]) <= C (log X)^B,
then YES holds with budget 5 + floor(B).
Proof. f(n) <= 4 for large n outside E cup (E+1), so #{n <= X : f(n) > 4} = O((log X)^B). Let d = floor(B) + 1. If f(n) > 4 + d
for a large n, then n - sum_{j<=d} 2^{e_j} > n/2 has f > 4 for each of the >= binom(floor(log2(n/2)), d) >> (log n)^d choices
of distinct e_j < floor(log2(n/2)) (else n would be p plus 4+d powers), and these integers are distinct. Contradiction. QED

## 6. Theorem B (two free exponents: the threshold hypothesis is false) — PROVED (self-contained); CITED variant
Distinct-exponent families: T^{!=}(n) = { 2^{a_1}+2^{a_2}+2^{a_3} : 1 <= a_1 < a_2 < a_3 < L } (odd n); Lemma R only uses members
of T^{!=}(n), so Theorem A* holds verbatim for the hypothesis H_odd^{!=} built on T^{!=}(n) as well as for H_odd.
Two-exponent family for odd n: F^{!=}(n) = { n - 2^b - 2^c : 1 <= b < c < L }, L = L_2(n) = floor(log2(n/4)).
Theorem B (PROVED). For n_m = 2^{2^m} - 1 (m >= 3): F^{!=}(n_m) contains no prime, and
  #{ x in F^{!=}(n_m) : gcd(x, P_37) = 1 } >= (1/2)((1-sigma)(L-1) - 8)(floor((L-1)/M) - 1),  sigma = 1427/1540,
so its 37-sieved prediction is >= c_2 log n_m (c_2 > 0 absolute). Hence the threshold hypothesis for odd n and two distinct
powers is false for every T_0 with T_0(n) <= c_2 log n (in particular T_0 = o(log n)). With N_m = n_m + 1 = 2^{2^m}: the even
three-distinct-power family { N_m - 1 - 2^b - 2^c } is the same set, so H_3^{!=} at even n is false for the same T_0.
Proof. n_m = prod_{j<m} F_j, F_j = 2^{2^j}+1. For 1 <= b < c < L < 2^m let j = v_2(c-b) < m. Since 2^{2^j} = -1 (mod F_j) and
(c-b)/2^j is odd, 2^{c-b} = -1, so F_j | 2^b + 2^c, hence F_j | n_m - 2^b - 2^c. As 2^c <= 2^{2^m - 4},
n_m - 2^b - 2^c > 2^{2^m - 1} > F_{m-1} >= F_j, so the member is a proper multiple of F_j: composite.
Rough members: take b < c with c = b (mod M). For q in {3,5,17} (orders 2,4,8 | M; q | F_0 F_1 F_2 | n_m),
n_m - 2^b - 2^c = -2^{b+1} != 0 (mod q). For q in Q' = {7,11,13,19,23,29,31,37}, n_m - 2^b - 2^c = n_m - 2^{b+1} (mod q), which
vanishes for b in at most one class mod ord_q(2): at most (L-1)/ord_q(2) + 1 bad b in [1, L). So >= (1-sigma)(L-1) - 8 good b,
each with >= floor((L-1)/M) - 1 partners c != b, c = b (mod M); unordered pairs give distinct members, all odd. QED
CHECKED (crocker_check.py): m = 3..7: 0 primes among the members; 37-rough members 0, 2, 12, 120, 460 and predictions
0, 1.2, 3.6, 18.2, 34.9. The single-power members n_m - 2^{b+1} (repeated exponent) do contain primes, so for repeat-allowed
families use the CITED input instead: infinitely many odd n (x^{1-o(1)} of them, Ding-Sun-Zhao arXiv 2607.05357; explicit
construction with 2^D - 1 | n, D = 2^j >= 8, in the prior report) with no representation p + (at most two powers of 2);
the same rough-member count applies since 255 | n.
Calibration gap (CHECKED m = 6, 7; HEURISTIC asymptotics): at Crocker numbers the two-exponent prediction is ~0.4 ln n
(18.2 vs ln n = 44.4; 34.9 vs 88.7), BELOW the Borel-Cantelli threshold (1+eps) ln n. So the calibrated two-exponent hypothesis is
not refuted by these n, but it cannot give budget 3 either: predictions can fall below the threshold. With three free exponents the
prediction is >> (log n)^2 for every n (Lemma R), far above it. This is the precise sense of the 2-versus-3 dichotomy.
Remark. The killing moduli are the prime factors of F_j, j < m: primes of order 2^{j+1} <= L, invisible to any fixed-level sieve.
Prop F (Section 13) puts those above exp((log n)^{2/3+o(1)}) into the model, but the ones of moderate size (F_j with 3 <= j <= (2/3)log2 L) still kill members with v_2(c-b) = j; HEURISTIC: the
two-exponent hypothesis stays false with the hybrid sieve (not proved: Prop F needs three free exponents).

Dichotomy (PROVED by A*, B; calibration remark HEURISTIC): 2 free exponents -> prediction O(log n), can be ~0.4 ln n (Crocker),
hypothesis false for T_0 = o(log n) and useless at the calibrated T_0 = (1+eps) ln n; 3 free exponents -> prediction >> (log n)^2
for every n, hypothesis calibrated, implies YES(4).

## 7. Theorem C (model consistency) — PROVED
Let P* contain each 37-rough integer N > 37 independently with probability min(1, 1/(V_37 ln N)). Almost surely H_odd(2 ln n)
holds for P* and every large n is p + at most 4 powers with p in P*.
Proof. For odd n with Pred(n) >= 2 ln n the members are distinct integers <= n, so P(s(n) = 0) <= exp(-Pred(n)) <= n^{-2};
Borel-Cantelli, then Theorem A* (which uses only H_odd and Lemma R). QED

## 8. Heuristic for K = 3 failures (HEURISTIC)
For even n the 3-power family has 2 free exponents, Pred_3(n) ~ 2.08 lambda(n) ln n with lambda(n) the local factor; the model gives
P(s_3(n) = 0) ~ n^{-2.08 lambda(n)}, divergent over n with lambda < 0.48. Such n exist (n - 1 aligned with Fermat factors), so
budget-3 failures are expected infinitely often. For odd n and 3 powers (3 free exponents) P(s = 0) ~ exp(-c (log n)^2): finitely many.

## 9. Numerics — CHECKED counts, HEURISTIC reading (family_stats.py, odd_k3*.py, scan*.py, crocker_check.py)
actual/predicted (37-sieve), tuple- or set-weighted:
- odd n, three exponents >= 1 (repeats allowed): adversarial n (2^61-1, 2^64-1, 2^32-1, 2^48-1, lcm(2^j+1), lcm(2^d-1),
  1117175145, 208730613375, DSZ-shaped n = 31 mod 32, 0 mod 2^16-1): [0.93, 1.05]; random odd n: 1000 near 2^40 min 0.874;
  3000 near 2^48 min 0.870 (p1 0.922); 1000 near 2^62 min 0.922; minimum prediction 2356, 3581, 6626 respectively.
- odd n, three DISTINCT exponents: adversarial [0.975, 1.066]; 400 random near 2^60: min 0.902, median 0.999.
- all n, four powers: [0.87, 1.10] (adversarial; 300 random near 2^40; 60 near 2^56).
- two distinct exponents at Crocker numbers 2^{2^m}-1: 0 primes against predictions 18.2 (m=6), 34.9 (m=7).
- even n, three powers: 1117175146, 208730613376: tuple-weighted predictions 51, 60, no prime.
- Every odd n <= 2^35 has f <= 3 (prior report's exhaustive run): consistent with H_odd.
- Mersenne targets n = 2^L - 1, 3 <= L <= 1200 (mersenne_zeros.py, Miller-Rabin probable primes, 12 bases): least number of zero
  digits of an L-bit prime is 0 for 13 L, 1 for 1022 L, 2 for 163 L, never 3 (H_odd needs <= 3).

## 10. Barrier and Proposition E — PROVED: BARRIER.md

## 11. OPEN: structured local lemma
Replace P_37 by 2 prod{q : ord_q(2) <= L} (all primes seen periodically by the exponents). The resulting hypothesis is the most
refined natural one; it implies YES(4) once R^Q(n) >= (log n)^{1+eps} V_Q is proved for odd n. Numerics: R^Q/R in [0.75, 0.87]
for odd n (structured and random), [0.38, 0.87] for the even 3-power family.

## 12. Structured primes at a fixed level — CHECKED + PROVED
Lemma A3_S (CHECKED, avoid_k3_D16.json, verify_avoidS.py): 3-avoidance holds for
S = {odd q <= 37} cup {q : ord_q(2) <= 16} = {3,5,7,11,13,17,19,23,29,31,37,43,73,89,127,151,257,8191}
(698 bundles of 14 triples, S0 = {3,5,7,11,13}; exponents <= 60). M_S = lcm of the orders = 720720.
Theorem A*_S (PROVED). Let P_S = 2 prod_{q in S} q, V_S = prod_{p | P_S}(1-1/p), R_S(n), Pred_S(n) as in Section 0 with
P_S, V_S in place of P_37, V_37, and H_odd^S(T_0) the corresponding threshold hypothesis. If H_odd^S(T_0) holds with
T_0 = o(log^2 n), then YES with budget 4.
Proof. As Lemma R with all three exponents fixed by A3_S: for odd n and residues r_q = n mod q, take the avoiding triple
t_1<t_2<t_3 and a_i in [1, L-1], a_i = t_i (mod M_S): R_S(n) >= floor((L-1)/M_S)^3 (distinct classes, so m is injective in
(a_1,a_2,a_3)), Pred_S(n) >> (log n)^2 / M_S^3. Then as Theorem A*. QED
Lemma A3_rule (CHECKED, exact deterministic rule, avoid_rule.py): 3-avoidance holds for
S_101 = {odd q <= 101} cup {q : ord_q(2) <= 16} (29 primes; run: python3 avoid_rule.py 101 16 4 60 1600 1, 8 s, min slack 79) and for
S_200 = {odd q <= 200} cup {q : ord_q(2) <= 20} (49 primes, incl. 257, 8191, 131071, 524287;
run: python3 avoid_rule.py 200 20 5 110 7000 3, 12 min, min slack 463). Rule: triples in [1,E]^3 in a fixed seeded order; for each
residue choice c at S0, B(c) = first BS triples avoiding c on S0; checked sum_{q in S\S0} (largest residue class of B(c) mod q) < BS.
Hence Theorem A*_S holds with S = S_200 (M_S = lcm of orders = 2498236128143832017541600, 25 digits): the 37 in H_odd can be replaced by this
49-prime local model.
So the sieve in the hypothesis can include large structured primes (257, 8191, 131071, 524287) at no cost in the budget.
The obstruction to letting the level grow with n is exactly the open structured local lemma (Section 11).

## 13. Large structured primes can be put into the sieve — PROVED (uses a CITED Stepanov-method bound)
CITED (Heath-Brown-Konyagin, Quart. J. Math. 51 (2000); as Theorem 2.2 in Schoen-Shkredov arXiv 1008.0723): for a subgroup
R of F_p^* and an R-invariant Q subset F_p^* with |Q| << p^3/|R|^3, sum_{xi in Q} (R o R)(xi) << |R| |Q|^{2/3}, where
(R o R)(xi) = #{(x,y) in R^2 : x - y = xi}. With Q = xi R (|R|^4 << p^3) and R-invariance of R o R:
  (R o R)(xi) <= C_0 |R|^{2/3}  for xi != 0, |R| <= c p^{3/4}.
Setting. Odd n, L = L_3(n); S a fixed set of odd primes containing the odd primes <= 37 for which 3-avoidance is CHECKED
(S_37, S_16, S_101 or S_200 of Sections 2 and 12), M_S = lcm of orders; (t_1,t_2,t_3) an avoiding triple for the residues n mod q (q in S);
F0(n) = { (a_1,a_2,a_3) : a_i in [1, L-1], a_i = t_i (mod M_S) }, N_i = #class i, N = floor((L-1)/M_S) <= N_i.
For omega(L) -> infinity let Q0 = 2^{L^{2/3} omega(L)} and B(n) = { q prime, q not in S : ord_q(2) <= L, q > Q0 }.
Proposition F. sum_{q in B(n)} #{a in F0(n) : q | n - m(a)} = O(|F0(n)| / omega(L)).
Proof. Fix q in B(n), d = ord_q(2), g = 2^{M_S}, G = <g> mod q, d' = |G| = d/gcd(d, M_S) >= d/M_S, c_i = 2^{t_i}.
Write a_i = t_i + M_S s_i (s_i in an interval I_i of N_i integers); 2^{a_i} = c_i g^{s_i} (mod q), d'-periodic in s_i.
For y in F_q let r(y) = #{(u_1,u_2) in G^2 : c_1 u_1 + c_2 u_2 = y}; then #{(s_1,s_2) in I_1 x I_2 : c_1 g^{s_1} + c_2 g^{s_2} = y}
<= ceil(N_1/d') ceil(N_2/d') r(y). r(0) <= d'. For y != 0, with Htilde = <-1, 2> (order <= 2d): c_1u_1 and -c_2u_2 lie in Htilde,
so r(y) <= (Htilde o Htilde)(y) <= C_0 (2d)^{2/3}, valid because |Htilde|^4 <= 16 L^4 << q^3 (q > Q0 = 2^{L^{2/3} omega(L)}).
y = n - c_3 g^{s_3} vanishes for s_3 in at most one class mod d', i.e. for <= ceil(N_3/d') values of s_3. Hence
  rho_q := #{a in F0 : q | n - m(a)}/|F0| <= (1/d' + 1/N)^2 ( ceil(N_3/d') d'/N_3 + C_0 (2d)^{2/3} )
        <= (3 M_S/d)^2 ( 2 + 2 M_S + 2 C_0 d^{2/3} ) <= C_1 d^{-4/3}
(using d' >= d/M_S, N >= L/(2M_S) >= d/(2M_S), ceil(N_3/d') d'/N_3 <= 1 + d'/N <= 1 + 2M_S). The primes in B(n) of order d
divide 2^d - 1 and exceed Q0, so there are at most d/log2 Q0 of them. Therefore
  sum_{q in B(n)} rho_q <= sum_{d <= L} (d/log2 Q0) C_1 d^{-4/3} <= (3/2) C_1 L^{2/3}/log2 Q0 = (3/2) C_1/omega(L). QED
Theorem A*_hyb (PROVED). Let the sieve in H_odd be P_hyb(n) = 2 prod_{q in S} q prod_{q in B(n)} q with
V_hyb = prod_{p | P_hyb}(1 - 1/p). If this hypothesis holds with T_0 = o(log^2 n), then YES with budget 4.
Proof. By Prop F at least (1 - o(1)) |F0| >= N^3/2 members m(a), a in F0, have n - m(a) coprime to P_hyb (they are already
coprime to 2 prod_S q, and m is injective on F0). V_hyb <= V_S, so Pred_hyb(n) >= N^3/(2 V_S ln n) >> (log n)^2. QED
Meaning: every Crocker-type modulus above exp((log n)^{2/3+o(1)}) (e.g. prime factors of F_j = 2^{2^j}+1 with
2^j >= (log n)^{2/3+o(1)}), and every prime of order <= 16, is now inside the hypothesis' local model at no cost in the budget.
Still OPEN: primes of order in (16, L] below exp((log n)^{2/3+o(1)}), and the generic primes in (37, L^{O(1)}].

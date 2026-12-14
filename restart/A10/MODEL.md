# A10: random model for f(n) = min_p s_2(n-p)

## Reduction to odd n. PROVED
For even n: f(n) = 1 + f(n-1) unless p = 2 gives less (s_2(n-2) <= f). Proof: an odd prime p has n - p odd,
n - p = 1 + m' with m' even, and n - 1 - p = m', s_2(n-p) = 1 + s_2(m'). Conversely add the unit power.
So the eventual budget is 1 + (eventual budget for odd n), and the problem lives on odd n.

## Model M(y)
Odd t >= 2^22 is "prime" independently with probability p_y(t) = 2 C_y / ln t if t has no prime factor in
[3, y], else 0; C_y = prod_{3<=q<=y} (1-1/q)^{-1}. (t < 2^22: true primality.) Optional: add every prime
factor > y of 2^d - 1, d <= 64 (52 primes; extra_primes.txt). For odd n, budget k:
  Pfail(n,k) = prod_{m even, s_2(m) <= k, m <= n-3} (1 - p_y(n-m))   (0 if s_2(n-2) <= k),
  E_k(block L) = sum over odd n in [2^L, 2^{L+1}) of Pfail(n,k).
Code: code/model.c (exact over a full block), code/model3.c (stratified sampling), code/rcount.c and
code/rfull.c (observed counts r_k(n) of representations versus counts simulated from the model on the same n).

## Tests against exact data (data/fodd36.txt, CHECKED by code/fodd.c)
Exact: odd n < 2^36 with f(n) = 3 (budget-2 failures), per block L: 30:1, 31:6, 32:6, 33:4, 34:6, 35:10
(33 total; first 1,117,175,145). None with f >= 4. All 33 are ≡ 0 mod 255 = 3·5·17; 30 are ≡ 0 mod 65535.
Hence every n in [2, 2^36) has f(n) <= 4 (even n via the reduction; p = 2 only lowers f).

T1 budget-2 failure counts per block, model M(Q) (Q = primes <= 1000, primes <= 10^6 with ord_q(2) <= 200, three
large Fermat factors; code/model4.c, virtual-n stratified by Fermat level) versus exact (fodd.c to 2^36,
fclass.c to 2^41 on n ≡ 0 mod 255, A07 to 2^46):
  L      30   31   32   33   34   35   36   37   38   39   40    41    42    43    44    45
  model  1.1  2.1  3.6  5.2  8.1  12.0 19.6 32.8 51.7 89.2 149.3 251.4 427.8 722.3 1256  2197
  exact  1    6    6    4    6    10   17   43   47   83   148   258   414   691   1206  2127
  Cumulative 30..45: model 5229, exact 5067 (ratio 1.03). For L >= 38 every block within 7%. Block 46..50
  predictions: 3866, 7067, 12300, 19660, 32450 (data/model4_30_46.txt).
  Model share of level 4 (n ≡ 0 mod 65535) at L = 43: 88.5%; exact share to 2^46: 90.1%.
T2 location: model puts >99.99% of the failure mass on odd multiples of 255 (exact: all 5,067 to 2^46);
  the level-4 share rises from ~70% (L = 32) to ~89% (L = 43), matching the exact 90.1% overall.
T3 distribution of representation counts (observed vs simulated, same n):
  r_2 histogram, 2·10^6 random odd n at L = 28 and 2·10^6 n ≡ 0 mod 255: matches bin by bin within a few %.
  r_3 lower tail, all 2^25 odd n at L = 26: min r_3 = 180 observed, 184 simulated; #{r_3 <= 200}: 183 vs 110;
  #{r_3 <= 220}: 12352 vs 9348. Observed lower tail slightly heavier (factor 1.3-1.7), same scale.

## Predictions (HEURISTIC: consequences of M(y))
P1 Eventual budget is 4: odd n need 3, even n need 4. (This is the Granville–Soundararajan conjecture, Ramanujan J.
  1998, as recorded on erdosproblems.com/10; the model supplies calibrated counts, M2 and the local-density minima.)
  Budget 2 fails for infinitely many odd n (also a theorem: Ding–Sun–Zhao give X^{1-o(1)} odd failures),
  so even n fail budget 3 infinitely often (parity lift); budget 4 is necessary (PROVED via DSZ).
  Budget 3 for odd n: model Pfail(n,3) <= 10^{-160} for every residue class found (greedy worst class at
  L = 36: sigma = 0.62, class contribution 5·10^{-165}); sampled n give 10^{-240} per block at L = 36.
  Expected number of odd n > 2^36 with f(n) >= 4: < 10^{-150}. Expected number of n > 2^36 with f(n) >= 5: same.
P2 Budget-2 failure counts (REVISED 2026-12-13 02:00Z; the earlier "x exp(-Theta(sqrt log x))" assumed that killing
  the 2-adic level j costs 2^j bits, i.e. that each Fermat number F_j is prime). Mechanism: n ≡ 0 mod p_j for a prime
  p_j | F_j kills every pair 2^a + 2^b with v_2(b - a) = j (N4), at cost c_j = log_2 p_j bits. For a set S of levels,
  survivors are the pairs with v_2(b-a) not in S (share f(S) = sum_{j not in S} 2^{-j-1}) plus the L singles, and
    log_2 E_S(L) ≈ L - 1 - sum_{j in S} c_j - rho (4.16 L f(S) + 8.3),   rho ≈ 0.8 (Jensen gain, fitted to model4).
  Real smallest factors: c_0..c_14 = 1.58, 2.32, 4.09, 8.01, 16.0, 9.32 (641), 18.1 (274177), 55.7, 50.1, 21.2,
  25.4, 18.3, 16.8, 41.3, 176.3 (F_14's known factor). Since c_j grows like j, not 2^j, the optimum takes all levels
  j < J with 2^J ≈ L/J^2 and log_2(x/N(x)) ≈ sum_{j<J} c_j: under the random-Fermat heuristic (smallest factor of
  F_j ≈ 2^{3j}) this is ≈ 1.5 (log_2 log_2 x)^2, so N(x) = x exp(-Theta((log log x)^2)) (HEURISTIC), with the
  exact constants at any scale fixed by the actual factors of F_j, j <= log_2 log_2 x.
  In the computed range (L <= 50) level 4 (S = {0,1,2,3}) dominates; the 641 class (S = {0,1,2,3,5}) is ~1% at
  L = 46 and grows (data/model5_strategies.txt for L = 60..300).
P3 Minimum witness count at budget 3 over a block grows ~ c L^2 (observed 180 at L = 26; model same).
P4 For the computation agent: model counts of odd n with f(n) = 3 per block are in data/model4_30_46.txt (per-level
  columns); the model says all such n are odd multiples of 255 far beyond 2^46 (first exception near 2^{58-62}).

## Why the model gives 4 (and where a proof must differ)
Local factor: lambda_k(n) ~ (2/ln n) sum_m rho(n-m). For k = 2 a prime q with -1 in <2> and n ≡ 0 mod q kills
the pairs a - b ≡ d/2 (mod d), a fraction 1/d: codimension one (barriers.md N4). For k >= 3 polynomial (cyclotomic)
identities are codimension two (N3(i): at most 3/d^2 of tuples per d; N5), and a single numeric congruence kills at
most O(d^{-4/3}) of the triples (N8). Local densities at budget 3 stay bounded below: exact minima over all classes
0.68-0.82 for every prime set computed, >= 0.60 for realistic classes, while lambda_3 ~ L^2 sigma/(3 ln 2); budget-2
densities reach ~2^{-J} at cost sum_{j<J} log_2 p_j bits (Fermat levels).

## Theorems about the models. PROVED (statements about random sets, not about primes)
M0 (pure Cramér). Let C contain 2 and each odd t >= 3 independently with probability min(1, 2/ln t).
Almost surely f_C(n) <= 2 for all large odd n, hence f_C(n) <= 3 for all large n.
Proof. Odd n in [2^L, 2^{L+1}), L >= 4: the C(L-1,2) values m = 2^a + 2^b (1 <= a < b <= L-1) are even,
distinct, and m <= 0.75·2^L, so t = n - m in [2^{L-2}, 2^{L+1}] is odd with Pr[t in C] >= 2/((L+1) ln 2).
Independence: Pr[no witness] <= exp(-(L-1)(L-2)/((L+1) ln 2)). Summing over the 2^{L-1} odd n of the block
gives exp(L ln 2 - L/ln 2 + O(1)); since 1/ln 2 > ln 2 the series over L converges. Borel–Cantelli. ∎
So the naive model predicts eventual budget 3. The truth is >= 4: Crocker 1971 and Ding–Sun–Zhao (arXiv 2503.22700,
equal exponents allowed, as used in the prior run) give infinitely many odd composite n
with f(n) >= 3 (not p, p + 2^a or p + 2^a + 2^b), and by the reduction f(n+1) = 1 + f(n) >= 4 except when the prime 2
helps (s_2(n-1) <= 3, O((log x)^3) cases). Counts: x^{1-o(1)} such n (Pan 2011; arXiv 2607.05357), all 5,067 below
2^46 are odd multiples of 255. Local (Fermat) structure is what the naive model misses.
M1 (fixed local factors). Let S be a finite set of odd primes, Lambda = lcm ord_q(2), and
sigma_3^min(S) = min over n mod prod S of the complete-residue survival fraction of triples
(a,b,c) in (Z/Lambda)^3 with q ∤ n - 2^a - 2^b - 2^c for all q in S. In M(S) (odd t "prime" independently with
probability min(1, 2 C_S/ln t) if (t, prod S) = 1, else 0): if sigma_3^min(S) > 0 then a.s. f(n) <= 3 for all
large odd n, so f <= 4 for all large n.
Proof. Ordered distinct triples in [1, L-1]^3 with a residue triple rho mod Lambda number at least
((L-1)/Lambda - 1)^3 - 3(L/Lambda + 1)^2; so the number R_3(n) of rough candidates m = 2^a+2^b+2^c is
>= (1/6)[sigma^min prod(1-1/q) Lambda^3 ((L-1)/Lambda - 1)^3 - 3 Lambda (L + Lambda)^2] >= c_S L^3 for
L >= L_0(S). As in M0, Pr[fail] <= exp(-2 R_3/((L+1) ln 2)) <= exp(-c'_S L^2), and sum_L 2^L e^{-c' L^2} < oo. ∎
Positivity of sigma_3^min(S) is a finite check; the prior run proves a triple avoiding arbitrary residues
exists for all primes <= 10000 (so sigma_3^min > 0 there). Exact values below.

## Exact minimum local densities over all classes (CHECKED: code/localmin.c, exhaustive)
  S                        Lambda   k=2 min sigma (class)            k=3 min sigma
  {3,5,17,257}             16       0.1250 (n ≡ 0 mod 65535)         0.8203
  {3,5,7,17,31,73}         360      0.2109                           0.7365
  (more rows in data/localmin.txt)
Reading: at two powers one class (the Fermat class) cuts the local density by 8; at three powers no class
cuts it below ~0.7. The model's eventual budget 4 rests on the three-power minimum staying >> 1/L as S grows
with n (S = primes up to (log n)^{O(1)}): HYPOTHESIS, supported by these minima.

## Budget 1 (Romanoff's constant), model M(Q), code/model4k.c (KB=1)
Per block, odd n with f(n) >= 2, model / exact (data/budget1_model_vs_exact.txt): every block L = 26..35 within 0.6%
(ratios 1.0017, 1.0054, 1.0029, 0.9996, 0.9996, 1.0045, 0.9983, 1.0010, 1.0010, 0.9989).
Share of odd n in [2^L, 2^{L+1}) with f(n) >= 2 (not prime, not p + 2^a):
  L      26      30      34      35      60      130     200     400     1000
  model  —       0.0798  —       0.0850  0.1005  0.1135  0.1172  0.1221  0.1240
  exact  0.0738  0.0797  0.0842  0.0851
Fit delta(L) = delta_oo - c/L on L = 60, 130, 200: delta_oo = 0.1245 (c ≈ 1.4); L = 400, 1000 confirm (0.1221, 0.1240).
Prediction (HEURISTIC): the density of odd n of the form p + 2^a among all integers (Romanoff's constant C_45 in the
optimization-constants list; best proved upper bound 0.48960) is (1 - 0.125)/2 = 0.4375 ± 0.001; at 2^35 the
finite-range value is 0.4574 and it decreases like ~0.7/L.
  Strategy comparison (code/model5.c, single classes n ≡ 0 mod listed primes, data/model5_strategies.txt):
  best log_2 E per block: L=60: 22.5 ({3,5,17,257}); 80: 38.2 (same); 100: 53.8 (same); 150: 94.9 (+65537);
  200: 141.9 (+65537); 300: 236.7 (+641, skipping 65537). Deficit log_2(x/N) per block = L - log_2 E:
  37.5, 41.8, 46.2, 55.1, 58.1, 63.3 bits at L = 60, 80, 100, 150, 200, 300.

## Three-power local density over ALL classes, prime-power orders (CHECKED: code/ppgroups.py, data/ppgroups_64.txt)
Q = all odd primes q with ord_q(2) a prime power <= 64 (42 primes in 18 groups G_p, p <= 61). Exponent residues
modulo different primes p are independent (CRT), and q in G_p only sees residues mod p-powers, so
min_n sigma_3(n; Q) = prod_p min sigma_3(n; G_p). Per group: exhaustive minimum on a base subset plus a union bound
with exact kappa_q for the remaining primes. Result: min over all residue classes n of sigma_3(n; Q) >= 0.6816
(G_2: 0.811, G_3: 0.888, G_5: 0.982, all others >= 0.985). With orders <= 128 (31 groups, factorizations of
2^m - 1 for prime powers m <= 128; data/ppgroups_128.txt): >= 0.6788; groups with p >= 67 contribute factors >= 0.9994. Composite orders couple the groups; the exhaustive
minima for mixed sets (e.g. {3,5,7,11,13,17,31,41}: 0.725) show no further drop, but no uniform bound is proved.
With M1 this gives: in M(Q) every odd n in [2^L, 2^{L+1}) has >= (0.68 prod_{q in Q}(1-1/q) - o(1)) C(L-1,3)
rough three-power candidates.

## Mersenne targets n = 2^L - 1, L = 2^s (CHECKED: code/mersenne_onezero.py; model: code/mersenne_model.py)
By N4 every L-bit prime with exactly two zeros is excluded (L >= 8), so f(n) <= 2 iff 2^L - 2^a - 1 is prime for
some a in [1, L-1]. Number of such a (MR-probable primes): L = 8: 5, 16: 3, 32: 8, 64: 3, 128: 5, 256: 2, 512: 6,
1024: 9, 2048: 3. Model expectation (L >= 16): 3.0, 7.9, 4.2, 7.0, 4.0, 6.1, 4.7, 7.7; total 44.7 vs 39 observed.
Prediction (HEURISTIC): the count is ~Poisson with mean ~5.6, so f(2^{2^s} - 1) = 3 for about 0.4% of s
(infinitely many s), with no 2^L - 2^a - 1 prime; such n are budget-2 exceptions of Crocker type arising without
any extra congruence.

## Theorem M2 (four Fermat primes suffice to make the model answer 4). PROVED (statement about a random set)
Model M(F), F = {3, 5, 17, 257}: 2 is "prime"; odd t >= 3 is "prime" independently with probability
min(1, 2 C_F / ln t) if t is coprime to 65535 = 3·5·17·257, else 0; C_F = 65535/32768. Almost surely the eventual
budget is exactly 4: f(n) <= 4 for all large n, and f(n) = 4 for infinitely many even n.
Proof. Upper bound: M1 with S = F, Lambda = 16 and sigma_3^min(F) = 0.8203 > 0 (exhaustive, localmin.c), so f <= 3
for large odd n, hence f <= 4 for all large n.
Lower bound. Let N_L = odd n in [1.875·2^L, 2^{L+1}) with 65535 | n and s_2(n-2) > 2. Every budget-2 candidate
m (s_2(m) <= 2, m <= n - 3) has m <= n - 2^{L-3}: a larger m would have its top three bits set. So t = n - m >=
2^{L-3} and Pr[t "prime"] <= p_L := 2 C_F/((L-3) ln 2). By N4, t has a factor in F unless m = 2^a or
m = 2^a + 2^b with 16 | b - a; those survivors are coprime to F (t ≡ -2^{a+1} or -2^a mod each F_j). There are at
most L + L^2/32 + L of them, so Pr[n fails budget 2] >= (1 - p_L)^{L^2/32 + 2L} >= 2^{-0.261 L - O(1)}.
Pick N'_L ⊂ N_L greedily with n - n' not in S_2 - S_2 for n != n' (each n excludes <= (L+2)^4 others), so the
candidate sets are disjoint and the failure events independent: |N'_L| >= 2^{L-21}/(L+2)^4. Then
Pr[no failure in N'_L] <= exp(-|N'_L| 2^{-0.261L - O(1)}) = exp(-2^{0.739 L - O(log L)}), summable; by Borel–Cantelli
a.s. every large block has an odd n with f(n) >= 3, and n + 1 (even) has f(n+1) = 1 + f(n) >= 4 unless the prime 2
helps (s_2(n - 1) <= 3), which excludes O(L^3) n per block; choose N_L avoiding them. ∎
Contrast: M0 (no local factors) gives eventual budget 3 a.s.

## Divisibility of the budget-2 failures (odd n with f(n) >= 3)
Exact local minima over classes with 3 ∤ n (code/localmin_nz.c, NZ0=1): sigma_2 >= 0.969 ({3,5,17,257}), 0.844
({3,5,7,17,31,73}), 0.852 ({3,5,7,13,17,241}), 0.754 ({3,5,7,11,13,17,31,41}).
M3 (PROVED about the model, as M1): in M(Q) with Q = {3,5,7,11,13,17,31,41}, every odd n with 3 ∤ n has
lambda_2(n) >= (0.754 - o(1)) L/ln 2, and since 0.754 > (ln 2)^2 = 0.4805 the expected number of such failures per block
is <= 2^{L(1 - 0.754/(ln 2)^2) + o(L)} = 2^{-0.57 L + o(L)}: a.s. only finitely many odd failures with 3 ∤ n.
Predictions (HEURISTIC, model4 level contributions): no odd n with f(n) >= 3 is prime to 3 (expected number of
exceptions, all n: < 1e-12); the first failure ≡ 0 mod 3 but not mod 15 near 2^{110-150} (sampled estimates are noisy there); the first failure ≡ 0 mod 15
but not mod 255 near 2^{58-62}; below 2^46 all failures are odd multiples of 255 (exact: 5,067 of 5,067).

## Full-block minima at three powers (CHECKED: code/rfull2.c; simulated = same n, model coin flips)
  L    min r_3 (obs / sim)   min r_3/lambda_3 (obs / sim)
  26   180 / 184             —
  28   215 / 213             0.810 / 0.812
  30   238 / 238             0.791 / 0.807
  32   275 / 272             0.798 / 0.802
Prediction: min_{odd n in block L} r_3(n)/lambda_3(n) stays near 0.8 and tends to 1 slowly (~1 - c/sqrt(L));
min r_3 grows like L^2.

## Sensitivity to the prime set Q (data/model_sensitivity.txt; model4, budget 2, odd n)
  Q = odd primes <= Y (+ primes <= 10^6 of order <= DX)   L = 40      L = 44     (exact 148, 1206)
  Y = 100,   no extras                                    24.7        113.7
  Y = 1000,  no extras                                    153.3       1264
  Y = 1000,  DX = 200                                     152.9       1308
  Y = 10^4,  DX = 200                                     143.1       1209
Stable (within ~5%) once Q contains the Fermat prime 257; without it (Y = 100) the model loses the level-4 class and
undercounts by a factor ~6-10. The budget-2 failure counts are a direct measurement of the Fermat structure.

## The worst three-power class, exact counts (CHECKED: code/r3class.c, data/r3class.txt)
The exhaustive minimiser for Q = {3,5,7,11,13,17,31,41} (localmin: sigma_3 = 0.725) is n ≡ 241716034 mod 324429105.
Every odd n in that class, blocks L = 40..46 (up to 108,450 n per block), r_3(n) = #{even m, s_2(m) <= 3 : n - m prime}:
  L    worst class: mean / min r_3     control class (≡ 123456789): mean / min
  40   560.6 / 487                     883.9 / 780
  42   612.6 / 525                     985.0 / 875
  44   680.1 / 582                     1075.2 / 947
  46   735.3 / 607                     1167.6 / 1010
Finite-L local densities at L = 46: 0.698 (worst), 1.183 (control), ratio 0.590; observed mean ratio 0.630.
Budget 3 for odd n is far from failing even in the locally worst class (min r_3 = 607 at L = 46).

## Exact minima for all primes with ord_q(2) | Lambda (composite orders included), branch and bound (CHECKED: code/bb.c)
bb.c computes the exact minimum over all residue classes by branch and bound on max coverage (validated against the
exhaustive localmin.c on {3,5,17,257} and {3,5,7,13,17,241}). Primes with too many residue values are deferred to a
union bound with their exact maximal kill.
  primes with ord | Lambda                         two powers sigma_2^min    three powers sigma_3^min
  Lambda = 16: 3,5,17,257                          0.1250                    0.8203
  Lambda = 48: 3,5,7,13,17,97,241,257,673          0.0981                    0.7187
  Lambda = 64: 3,5,17,257,641,65537,6700417        0.0308                    0.8115
  Lambda = 60: 3,5,7,11,13,31,41,61,151,331,1321  —                         0.7410
  Lambda = 80: 3,5,11,17,31,41,257,61681 (+4278255361 deferred)  0.1114     0.7858
  Lambda = 128: 2-power tower 3,...,67280421310721  0.0153                    (>= 0.810 via ppgroups)
  Two powers collapse with each Fermat level (0.125 -> 0.031 -> 0.015 for Lambda = 16, 64, 128); three powers stay >= 0.71.
  (Lambda = 72, 96, 120 at three powers: branch and bound did not finish in 40-60 min; not used.)

## Even n (CHECKED)
f(N) = min(1 + f(N-1), s_2(N-2)) for even N. Every one of the 371 odd n < 2^41 with f(n) = 3 (fodd + fclass lists)
has s_2(n-1) >= 4, so the even N with f(N) = 4 below 2^41 are exactly n + 1 for these n; none has f >= 5.

## A07 relay (2026-12-13 02:46Z) and fits
Exact, below 2^46: failures divisible by 65537: 3 (model 5.1); by 641 per block L = 40..45: 1, 3, 4, 7, 12, 18
(model ~0.7 at L = 40, ~20 at L = 45); by 274177 or 6700417: 0 (model ≈ 0).
Weighted (Poisson) fits of exact block counts L = 34..45: log count = a + bL: chi2 = 9.15; ln density = a + b sqrt(ln x)
(a = -9.43, b = -2.53): chi2 = 8.22; model4, no free parameter: chi2 = 11.4. The range is too short to separate the forms.
Predictions for block 46 / 47: power-law fit 3544 / 6025, sqrt fit 3578 / 6132, model4 3866 / 7067.

## Caveat: complete-residue minima versus actual n (hostile check)
The complete-residue minima (localmin, bb, ppgroups) are the L -> oo limit for a fixed prime set. For an actual n of
size 2^L only classes of modulus <= 2^L contain n. Without that constraint an adversarial residue vector for all
primes <= 1000 reaches sigma_L = 0.365 at L = 64 (code/greedy_min.py), but its modulus is ~e^1000. With the constraint
sum log_2 q <= L (code/greedy_cost.py, greedy by gain per bit): sigma_L = 0.601 (L = 46, 10 primes, 42.5 bits),
0.608 (L = 64, 13 primes), 0.630 (L = 46, budget 30 bits). The worst realistic classes therefore keep >= ~0.6 of the
three-power local density, consistent with the exact class counts above (min r_3 = 607 at L = 46).
Combining groups with coprime order-lcms (independent exponent residues): Q = {all primes with ord_q(2) | 48} ∪
{all primes with ord_q(2) = p^j <= 128, p >= 5} has min over all classes sigma_3 >= 0.7187 × 0.9450 = 0.6792
(includes the composite orders 6, 12, 24, 48: 13, 241, 97, 673). bb2.c (parallel, restricted bounds) reproduces the
Lambda = 48 value in 8 s; Lambda = 60 gives 0.7410 (data/bb2_3_L60.txt); 72, 96, 120 did not finish.

## A07 relay (03:47Z): block 46 and residue tests
Block 46 exact 3,831 (model4 3,866, 64-bit path 3,900; A07 model 4,042; fits 3,544 / 3,578). Total below 2^47: 8,898;
none needs 5. Divisible by 65537: 9 below 2^47 (model 9.4); by 641 in block 46: 44 = 1.15% (model ~1%).
Block 45 residues, exact vs model: 7 | n 1.36% (1.4); 13 | n 2.77% (2.6); 31 | n 2.21% (1.8); mod 31 powers of 2 34.1%
(34.0), 3·powers 22.9% (22.3), other 20 classes 40.8% (41.8); mod 13 top five {11,3,8,12,6} (predicted {3,6,8,11,12}).
Mod 7, blocks 36..40 (own exact lists, stratified model mixture): pooled chi2 = 26.3 on ~25 dof.

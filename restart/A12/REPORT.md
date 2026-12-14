# A12 (wildcard) report: the Fermat engine and budget 3

Route: structured (cyclotomic) targets. Every known infinite family of exceptions (Crocker 1971, Pan 2011, Ding-Sun-Zhao 2026)
is produced by one mechanism, called here the Fermat engine: n = 0 mod F_0 F_1 ... F_{j-1} (F_r = 2^{2^r}+1) makes every 2-shift
n - 2^a - 2^{a+h} with v_2(h) < j a proper multiple of F_{v_2(h)}. Question attacked: can this mechanism, or any mechanism built
from the same primes, reach budget 3? A "no" isolates exactly what a counterexample to the Granville-Soundararajan conjecture
(every odd n is p + at most 3 powers; equivalently lim sup k(n) = 4) would need; a "yes" would push the known lower bound to 5.
Notation: k(n) = min_{p<=n} s_2(n-p); E_h = {n : k(n) > h}; L = bit length; "k-shift" = n - (sum of k distinct powers of 2).

## Results (labels per brief)
R1 PROVED. Mersenne targets L = 2^v, v >= 3: every 2^L-1-2^a-2^b (a<b<L) is a proper multiple of F_{v_2(b-a)}. So no L-bit
   prime has exactly two zero bits, and k(2^L-1) <= 2 iff some 2^L-1-2^c is prime. (Refines the coordinator's Mersenne
   necessary condition: for L = 2^v a YES proof must produce one-zero primes or primes with >= 3 zeros.)
   CHECKED: one-zero PRPs exist for v = 3..14.
R3 CHECKED (exact sieve to 2^36). There are exactly 33 odd n < 2^36 with k(n) >= 3. All 33 are divisible by 255 = F_0F_1F_2;
   30 by 65535 = F_0..F_3; none by F_4. Each has >= 414 representations with exactly three powers (G-S holds with margin).
   So below 2^36 the Fermat engine is the only source of budget-2 exceptions.
R4 HEURISTIC. Engine model: survivors of the engine with D = 2^j are ~L + L^2/(2D) shifts, each odd and coprime to F_0..F_{j-1};
   expected primes lambda ~ (4/ln 2)(1 + L/(2D)); class density 2^{-D}. Optimizing D ~ sqrt(L):
   #{odd n <= X : k(n) >= 3} = X exp(-Theta(sqrt(log X))): density 0 but X^{1-o(1)} (Ding-Sun-Zhao prove
   >= X exp(-(4+eta) log X logloglog X/loglog X)). Sampled lambda matches the model exactly; counts are underdispersed
   (var/mean ~ 0.85), so Poisson overstates P(no prime). With local factors at q < 400 and the exact product over shifts the
   model predicts 30.3 odd exceptions below 2^36 by bit length (1.1, 4.3, 3.4, 4.4, 6.9, 10.3); observed 33 (1, 6, 6, 4, 6, 10).
   Extrapolated: -ln(density at L bits) ~ 3.2 sqrt(L) for 36 <= L <= 256. Conjecture: count = X exp(-(c+o(1)) sqrt(log_2 X)).
R6 PROVED (finite exact computation). For 16 <= L <= 4096, any n and any residues: primes q whose order of 2 is a power of 2 and
   <= L divide n - 2^a - 2^b - 2^c for at most 0.704 L^3 of the triples (a,b,c) in [0,L)^3 (0.664 L^3 + o(L^3) for large L).
   Every L >= 16: bound 0.73 L^3, PROVED modulo the published Garcia-Voloch bound (statement checked against Mattarei 2005).
   Contrast R1: the same primes certify 100% of 2-shifts. Hence the Fermat engine provably stops at budget 2. An odd budget-3
   exception needs another compositeness source for >= 30% of the ~L^3/6 three-shifts, and there is no further engine:
   every other small prime kills its residue class at a rate compensated by the boost of survivors (excess sums below).

## Why this route cannot prove or disprove #10 (DEAD END for the full problem, with the barrier)
- Disproof side: R6 + R3 + R4 say budget-3 odd exceptions require "luck" against lambda_3 ~ c L^2 expected primes
  (c ~ 0.44 measured at L = 36): heuristically finitely many. The route predicts the truth k = 4 (YES), so it cannot disprove.
- Proof side: certifying that n - B_3(n) contains a prime is prime detection in a polylog-size set; every pointwise
  prime-detection method needs sets of size N^c. Nothing in the cyclotomic structure changes that.
- Lower-bound side (improving DSZ toward X exp(-c sqrt(log X))): the CRT + Brun-Titchmarsh method needs <= L/C survivors;
  the engine leaves ~bL; killing them costs what DSZ pay. Reaching the heuristic truth needs a lower bound for the probability
  that ~L^{3/2} shifted numbers are all composite, i.e. Bonferroni with lower bounds for prime pairs: out of reach.

## Twelve routes surveyed (NOTES.md has one-line barriers)
ergodic averages along B_k; dense-model transference; Furstenberg correspondence; additive complements; automata/Mullner PNT;
model theory/overspill; Mahler/transcendence; Birch-type exponential polynomials; Kolmogorov complexity; Hilbert cubes;
expander mixing on Cay(Z_N,B_k); structured targets (chosen).

## Reproduce
code/e2odd2 68719476736 (zig cc -O2 e2odd2.c); code/mersenne_pow2.py 12; code/kappa3.py; code/boxB.py; code/model.py,
sample.py, sample2.py; code/three.py; code/engine_sum.py 200000.

## Pointers for other angles
- Disproof (A01): any budget-3 obstruction must certify >= 27% of the 3-shifts with primes whose order of 2 is not a power of 2
  (R6), and no small-prime class shows super-random killing at k = 3 (R7: excess sum converges, ~0.31 at 2*10^5).
- Computation (A07): searching for odd n needing 4 powers is futile on this model (expected 3-shift primes ~0.44 L^2 even for
  engine-structured n); searching for odd n needing 3 powers can be restricted to multiples of 255 (all 33 below 2^36 are).
- Models (A10): the Fermat engine plus local factors at q < 400 reproduces the exact counts of odd budget-2 exceptions
  below 2^36 (30.3 predicted, 33 observed); predicted law X exp(-(c+o(1)) sqrt(log_2 X)), c ~ 3.2.
- Mersenne condition: for L = 2^v a YES proof needs one-zero primes or primes with >= 3 zeros (two-zero primes do not exist).

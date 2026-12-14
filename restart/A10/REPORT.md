# A10 report: barriers and models for Erdős #10

Files: barriers.md (statements + proofs), MODEL.md (model, tests, predictions), code/ (all programs), data/.
Labels as in the brief. f(n) = min_{p <= n} s_2(n - p).

## Barrier theorems (barriers.md)
YES side (what cannot prove "some fixed budget works"):
- Y1 PROVED. Deletion threshold is exactly polylogarithmic: YES survives deleting (log x)^C primes (budget K -> 2K+C+1)
  and fails after deleting (log x)^{w(x)} primes for any w -> oo; fixed budget K fails after (3 log_2 x)^{K+1}
  deletions; deleting x^{theta+eps} primes forces E_K(x) >= x^theta, and conversely each deleted prime creates at
  most (log_2 x + 2)^K exceptions. Corollaries: every input with error terms >= (log x)^{w(x)} (RH/GRH-strength PNT,
  BV/EH, short intervals, exponential sums, digit-restricted primes, Järviniemi-type counts, any moment bound
  sum_n |r_k(n) - M(n)|^p) is blind; subpolynomial exceptional sets do not imply YES; E_h = O((log x)^C) does.
- Y2 PROVED. Divisibility of the candidates by all d <= sqrt(n)/3, exact and elementwise, is matched by a prime-free
  set; sharp at sqrt(n). Covers every sieve that uses the counts |A_d|.
- Y2(r) PROVED. Divisibility data up to c_r n^{1/(r+1)} cannot certify a P_r; sharp at n^{1/(r+1)} (A03).
- Y3 PROVED. Full residues modulo all primes <= (1-eps) ln n (large sieve, singular series) are matched by a
  prime-free set.
- Y4 PROVED (implication). YES at budget K implies: for every large L a prime of bit length in [L-K, L] with <= K
  binary zeros (a polylogarithmic Mersenne-type family, beyond digit-restriction theorems).
NO side (what cannot prove "no fixed budget works"):
- N1 PROVED (cites Iwaniec). A fixed covering mod M blocks only budgets < log_2 g(M) <= 2 log_2 omega(M) + O(.);
  moduli <= y block only k < 2 log_2 y + O(log log y). (Prior run: absolute K, inexplicit.)
- N4 PROVED. Fermat collapse: 2^{2^r} - 1 | n kills every pair 2^a + 2^b with a ≢ b mod 2^r; killing the pair
  family 2^a F_j needs a prime factor of F_j dividing n or a covering system.
- N5 PROVED + CHECKED. Cyclotomic (Crocker-type) certificates, F(2) = n, Phi_d | F(x) - sum x^{a_i},
  deg F = o(log^2 n): they block budget 2 (Crocker) and no budget k >= 3 (uncertified share >= 5.48% at k = 3,
  >= 15.7% at k = 4, >= 23% for every k >= 5).
- N6 PROVED. Cyclotomic identities plus congruences mod primes <= y cannot block budget k >= k(y).
- N7 PROVED (implication). If E_K(x) <= x^theta, adding x^theta composites without small prime factors makes YES
  true, so no property robust under such additions implies NO.
- N3(iii) DEAD END (vacuous: q <= Phi_d(2) <= 3^{phi(d)}): numeric congruences are not reduced to cyclotomic
  identities by norms.

## What a proof must use (for the other angles)
- YES: a prime-detection statement for sets of polylogarithmic size, for every n, beyond sieve and local data; it
  must survive the Fermat classes, where budget 2 (odd n) collapses and budget 3 holds with local density >= ~0.7.
- NO: an obstruction that is neither a bounded covering nor cyclotomic nor their mix: moduli growing with n and a
  global (non-local) vanishing of primes at local density >= ~0.7, at every budget >= 3 (odd n).
- Lower bound: eventual budget >= 4 (Pan 2011 + parity lift f(even n) = 1 + f(n - 1)).

## Model (MODEL.md)
Cramér with local factors (odd t "prime" w.p. 2C/ln t if coprime to a set Q of small and small-order primes).
- Budget 1: share of odd n with f >= 2 within 0.2% of exact at L = 30, 35. Predicted Romanoff constant 0.4375.
- Budget 2: blocks L = 30..45 within 7% for L >= 38 (cumulative 5229 vs 5067 exact); share divisible by 257:
  89.7% vs 90.1%. Block 46 predicted 3866 before the data, exact 3831 (A07's model 4042, two-parameter fits ~3560).
  Predictions L = 47..50: 7067, 12300, 19660, 32450. Divisible by 65537 below 2^47: 9.4 predicted, 9 exact; by 641:
  ~1% predicted, 1.15% exact (block 46). Block-45 shares mod 7, 13, 31 within noise of the prediction. Growth: deficit log_2(x/N(x)) = 37.5, 46.2, 58.1, 63.3 bits at L = 60, 100, 200, 300; asymptotically set by
  the sizes of prime factors of Fermat numbers, x exp(-Theta((log log x)^2)) under a random-Fermat-factor heuristic.
- Budget 3 (odd n): exact local minima >= 0.68 over all classes for every prime set computed (>= 0.60 for realistic
  classes); model P(any odd n > 2^46 with f >= 4) < 1e-150. Eventual budget 4 (odd 3, even 4), as conjectured by
  Granville–Soundararajan (1998); naive Cramér gives 3 (M0, PROVED about the model).
- M1 PROVED: with a fixed finite Q of positive three-power local density, the model a.s. has eventual budget <= 4.
- M2 PROVED: the model with only the four Fermat primes {3,5,17,257} as local factors has eventual budget exactly 4
  a.s. (odd budget-2 failures >= 2^{0.739 L - O(log L)} expected per block); naive Cramér gives 3.
- CHECKED: min over ALL residue classes of the three-power local density w.r.t. every prime of prime-power order
  <= 128 (31 groups, exact per group, independent across groups) is >= 0.6788. Exact minima (branch and bound) for all
  primes with ord | Lambda: Lambda = 48: 0.7187 (two powers 0.0981); 60: 0.7410; 64: 0.8115 (two powers 0.0308);
  80: 0.7858; 128 (2-power tower): two powers 0.0153. Two powers halve with each Fermat level; three powers do not.
  Realistic classes (modulus <= 2^L): greedy adversary reaches 0.60 at L = 46, 64.
- CHECKED: full-block minima of r_3(n) and r_3/lambda_3 at L = 26, 28 match the model's simulated minima
  (L = 28: min r_3 = 215 vs 213; min ratio 0.810 vs 0.812).
- Mersenne-Fermat targets 2^{2^s} - 1 (CHECKED s <= 11; N4 forces one-zero primes): counts of primes 2^L - 2^a - 1
  match the model (39 observed vs 44.7 for L = 16..2048); model: f(2^{2^s} - 1) = 3 for ~0.4% of s.

## Exact data (CHECKED)
- fodd.c: all odd n < 2^36: per block L = 30..35, f = 3 counts 1, 6, 6, 4, 6, 10; none with f >= 4; all ≡ 0 mod 255.
- fclass.c: n ≡ 0 mod 255, L = 36..40: 17, 43, 47, 83, 148 (matches A07); n ≡ 0 mod 15 at L = 36: 17 (none outside 255).
- localmin.c, cyclo_exact*.py, kappa*.{c,py}: exhaustive local minima and cyclotomic counts quoted above.

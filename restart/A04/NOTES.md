# A04 notes: binary digit sums of n - p

f(n) := min over primes p <= n of s_2(n - p). L := log_2 n. Baseline (coordinator, Järviniemi short intervals): f(n) <= 0.258 L.

## R1. Reduction: sparse digit blocks + exceptional sets  [PROVED]
Setup. l = floor(theta L), y = 2^l. L' = floor((1-theta)L) - 3, so y 2^{L'} <= n/8.
S' = {s < 2^{L'} : s_2(s) <= c' L'}, |S'| >= 2^{H(c')L'}/(L'+1), H = binary entropy.
Blocks B_s = (n - ys - y, n - ys] ⊂ (n/2, n], pairwise disjoint.
Fact: for p in B_s, n - p = ys + r with 0 <= r < 2^l, so s_2(n - p) = s_2(s) + s_2(r) (disjoint bit ranges).

Lemma R1. Let N_bad(n, l) = #{disjoint length-2^l blocks in (n/2, n] with fewer than 2^l/(8 log n) primes}.
If |S'| > N_bad(n, l), then f(n) <= c' L' + (1/2 + eta) l for any fixed eta > 0, n >= n_0(eta).
Proof. Some B_s is good: >= 2^l/(8 log n) primes. #{r < 2^l : s_2(r) > (1/2+eta) l} <= 2^{H(1/2+eta) l} < 2^l/(8 log n) for large n.
So a prime p in B_s has s_2(r) <= (1/2+eta) l and s_2(s) <= c'L'. QED.

Corollary. If N_bad(n, l) <= n^{1 - delta(theta) + o(1)} / y, then
  f(n) <= ((1-theta) c' + theta/2 + o(1)) L   whenever (1-theta) H(c') > 1 - theta - delta(theta).

Note: the digit set S' is used only through its size and its digit bound. Any set of blocks works; the input is an
exceptional-set bound, which is NOT an "every interval" count (outside the short-interval + cylinder class).

## R2. Under RH: f(n) <= (0.23685 + o(1)) L  [PROVED, conditional on RH]
Selberg (RH): int_{X}^{2X} (psi(x) - psi(x-h) - h)^2 dx << h X log^2 X, 1 <= h <= X.
A bad block B_s: for x in [n - ys - y/2, n - ys], (x - y/2, x] ⊂ B_s; prime powers p^k (k>=2) in B_s add O(log^2 n) to psi,
so psi(x) - psi(x - y/2) <= y/4 + O(log^2 n) and |Delta_{y/2}(x)| >= y/5 on a set of measure y/2.
Hence N_bad << n log^2 n / y^2, i.e. delta(theta) = theta - o(1).
Condition (1-theta) H(c') > 1 - 2 theta. Optimise u = 1 - theta = 1/(2 - H(c')):
  c(c') = 1/2 - (1/2 - c')/(2 - H(c')); minimum 0.23684 at c' = 0.06699, theta = 0.3922.
Compare: RH + single interval (y = n^{1/2+eps}) + pigeonhole gives 1/4. Gain 0.0132 L.
Check: compute/rh_opt.py.

## R3. What R1 needs unconditionally to beat 0.258  [PROVED arithmetic, HYPOTHESIS for the input]
c = (1-theta)c' + theta/2 < 0.258 needs delta(theta) >= (1-theta)(1 - H(c')) with c' <= (0.258 - theta/2)/(1-theta).
theta = 0.40: c' <= 0.0967, need delta(0.40) >= 0.325 (exceptional blocks <= n^{0.275}).
theta = 0.45: c' <= 0.0596, need delta(0.45) >= 0.37.
theta = 0.50: c' <= 0.016, need delta(0.50) >= 0.44.
Known unconditional exceptional sets for almost-all short intervals save only exp(-c (log X)^{1/3}) or a tiny power:
zeros with 1 - beta < 1/(B(1-theta))^2 (Vinogradov-Korobov constant B) are harmless pointwise; the rest give
delta ~ (B(1-theta))^{-2} ~ 1e-4. Far from 0.3. DEAD END unconditionally unless a sieve-based (Harman-type)
lower-bound exceptional-set estimate with power saving >= 0.33 exists at theta ~ 0.4. Open question for A02/A09.

## R4. Fourier-L1 / tilting digit methods are dominated by short intervals  [CHECKED numerics, HEURISTIC barrier]
diff(g) := (log_2 sum_{a<2^L} |ghat(a/2^L)| - log_2 sum g)/L. Short interval x^theta: diff = 1 - theta, typical digit fraction theta/2.
Binary circle method needs diff < 1/2 even with square-root cancellation for Lambdahat (RH barrier) => intervals give 1/4.
Tilt g = w^{s_2(n-m)} (uniform in n: |ghat| = prod |1 + w e(2^j t)|): diff(w) = 0.259 (w=.8), 0.478 (.5), 0.602 (.35), 0.75 (.2);
typical fraction w/(1+w). Always above the interval line diff = 1 - 2c. Indicator of {s_2 <= cL}: diff ~0.56 at c=.25, ~0.50 at c=.30.
Calibration: Maynard base-10 missing digit has diff 0.347 (= his 27/77). So tilting / Mauduit-Rivat-Drmota large deviations
cannot reach c < 0.258; best conceivable ~0.33 (diff = 1/2). compute/riesz.py, compute/l1_digitset.py, compute/maynard_calib.py.
Type II for tilted weights: Cauchy-Schwarz diagonal forces M <= x^kappa, kappa(w) = log_2((1+w)^2/(1+w^2)), and van der Corput
needs shift length R >= x^{1-kappa}; shared high digits cost (K/R)^{1-kappa}.

## R5. Barriers as c -> 0  [PROVED statements about methods]
(a) |{m < x: s_2(m) <= cL}| = x^{H(c)+o(1)}. If H(c) < 1/2 (c < 0.1100), no l2 Type II estimate
    |sum a_m b_k (1_A(mk) - |A|/x)| <= ||a|| ||b|| |A| x^{-1/2-eps} holds for A = n - D_c at M = K = x^{1/2}
    (take a, b point masses on one factorisation of one element: LHS ~ 1 > RHS).
(b) Any weight g supported on D_c has sum_a |ghat(a/x)| >= x max g, so diff >= 1 - H(c) > 1/2 for c < 0.110:
    even RH-strength minor-arc bounds cannot close a circle-method argument.
(c) R1/R2 barrier: block method under RH bottoms out at 0.2368 (exceptional-set exponent theta is optimal: Selberg's
    bound is sharp on average under RH/pair-correlation heuristics), so going lower needs digit-sensitive prime input.
(d) c = o(1) (Erdős #10 itself): sets of size x^{o(1)}; brief's sparse-deletion barrier applies.

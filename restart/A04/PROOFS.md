# A04 proofs (terse). Notation: L = log_2 n, H(t) = -t log2 t - (1-t) log2(1-t), f(n) = min_{p <= n prime} s_2(n - p).

## Lemma 0 (elementary)  [PROVED]
(a) If 0 <= r < 2^l and s >= 0 then s_2(2^l s + r) = s_2(s) + s_2(r).
(b) For 0 < t <= 1/2 and integers M >= 1: #{0 <= s < 2^M : s_2(s) <= tM} >= C(M, floor(tM)) >= 2^{H(t)M}/(M+1) * 2^{-H'}... ;
    precisely C(M,k) >= 2^{M H(k/M)}/(M+1), and |H(floor(tM)/M) - H(t)| <= H'(t-1/M)/M -> 0. So the count is 2^{(H(t)+o(1))M}.
(c) For 1/2 < b < 1: #{0 <= r < 2^l : s_2(r) > b l} <= 2^{H(b) l}.
Proof. (a) disjoint binary supports. (b),(c) standard binomial/entropy bounds (C(M,k) <= 2^{M H(k/M)}; sum_{j >= bl} C(l,j) <= 2^{l H(b)} for b > 1/2). QED

## Theorem R1 (block reduction)  [PROVED]
Fix 0 < theta < 1, 0 < c' <= 1/2, eta > 0. Put l = floor(theta L), y = 2^l, L' = floor((1-theta)L) - 3 (so y 2^{L'} <= n/8),
S' = {0 <= s < 2^{L'} : s_2(s) <= c'L'}, B_s = (n - ys - y, n - ys] (s in S'); the B_s are disjoint subsets of (n/2, n].
Let N_bad = #{s in S' : B_s contains fewer than y/(8 log n) primes}. If N_bad < |S'| then
  f(n) <= c'L' + (1/2 + eta) l <= ((1-theta)c' + theta/2 + eta) L      (n >= n_0(theta, eta)).
Proof. Pick s in S' with B_s good. For p in B_s, n - p = ys + r, 0 <= r < y. By Lemma 0(c), at most 2^{H(1/2+eta) l}
values r have s_2(r) > (1/2+eta) l; since 2^{H(1/2+eta) l} < 2^l/(8 log n) for n large (H(1/2+eta) < 1, l ~ theta L),
some prime p in B_s has s_2(r) <= (1/2+eta) l. By Lemma 0(a), s_2(n - p) = s_2(s) + s_2(r) <= c'L' + (1/2+eta) l. QED

## Lemma R1' (bad blocks -> exceptional measure)  [PROVED]
Let E(n, h) = {x in [n/2, n] : psi(x + h) - psi(x) < h/2}, h = y/2. If B_s has fewer than y/(8 log n) primes, then for every
x in [n - ys - y, n - ys - y/2], (x, x + h] ⊂ B_s and psi(x+h) - psi(x) <= (y/(8 log n)) log n + (# prime powers p^k, k >= 2,
in B_s) log n <= y/8 + O(log^2 n) < h/2. Hence N_bad <= 2 |E(n,h)| / y.
(Prime powers: an interval of length y < n contains <= 1 + y/(2 sqrt(n/2)) squares-of-primes ... in total <= sum_{2<=k<=L}(1 + y n^{1/k-1}) = O(L + y n^{-1/2}) prime powers; for theta <= 1/2 this is O(L).)

## Theorem R2 (RH)  [PROVED, conditional on RH]
Assume RH. Then for every eps > 0 and n >= n_0(eps): f(n) <= (c_RH + eps) L, c_RH = min_{0<c'<1/2} [1/2 - (1/2 - c')/(2 - H(c'))]
= 0.236841... (attained at c' = 0.06699, theta = 1 - 1/(2 - H(c')) = 0.3922).
Proof. Selberg (1943) under RH; in the uniform form (e.g. Saffari-Vaughan 1977, Goldston-Montgomery 1987):
  int_X^{2X} (psi(x + h) - psi(x) - h)^2 dx << h X log^2 X,   1 <= h <= X.
With X = n/2, h = y/2: |E(n,h)| (h/2)^2 << h n log^2 n, so |E(n,h)| << n log^2 n / y, and N_bad << n log^2 n / y^2 (Lemma R1').
|S'| = 2^{(H(c') + o(1))(1-theta) L}. If (1-theta) H(c') > 1 - 2 theta then |S'| > N_bad for large n; apply R1:
f(n) <= ((1-theta)c' + theta/2 + eta) L. For fixed c', the constraint is u := 1 - theta < 1/(2 - H(c')); c = 1/2 - u(1/2 - c')
decreases in u, so c -> 1/2 - (1/2 - c')/(2 - H(c')). Minimise over c' (compute/rh_opt.py). QED
Referee notes: uniformity in n is explicit (all constants from Selberg's bound and Lemma 0); no circularity; theta = 0.392 < 1/2 so the
prime-power estimate in R1' applies; the digit set enters only through |S'| and max s_2.

## Proposition R3 (unconditional input needed)  [PROVED as arithmetic; input open]
Gafni-Tao (arXiv 2505.24017) define mu(theta): PNT in (x, x + x^theta] holds outside a set of measure X^{mu(theta)+o(1)} in [X, 2X].
R1 + R1' give f(n) <= ((1-theta)c' + theta/2 + o(1))L whenever (1-theta) H(c') > mu(theta) - theta.
RH: mu(theta) <= 1 - theta (their Lemma 1.1(ii)) -> R2.
To reach c < 0.258 one needs mu(theta) <= 1 - 0.334 at theta = 0.411 (81% of RH strength); c < 0.25 needs 88%.
Unconditional: their Theorem 1.2 with the current A(sigma) table gives mu(0.40) <= 0.880, mu(0.45) <= 0.825, mu(0.50) <= 0.785
(delta = 1 - mu = 0.12, 0.175, 0.215; compute/gafni_tao.py), best R1 output 0.308 > 0.258.
LH (A(sigma) <= 2, and A <= 0 for sigma > 3/4) gives mu(theta) <= 1 - theta/2: also insufficient (LH already gives 1/4 via DH intervals).
Gap-sum inputs (sum_{d_n > x^theta} d_n) are weaker: even RH gives exponent 1 - theta there. DEAD END unconditionally.

## Proposition R5 (method barriers as c -> 0)  [(b) PROVED; (a),(c) HEURISTIC]
(a) [HEURISTIC barrier] A = n - D_c, |A| = n^{H(c)+o(1)}. If H(c) < 1/2 (c < 0.11003), the l2 Type II estimate
    |sum_{m~M,k~K} a_m b_k (1_A(mk) - |A|/n)| <= ||a||_2 ||b||_2 |A| n^{-1/2-eps} (MK ~ n) has RHS < 1/2 for unit vectors, so
    (testing point masses) it is equivalent to "A contains no product m k with m ~ M, k ~ K": Type II information degenerates
    into exact avoidance statements and carries no averaging power. (Not a theorem about all methods.)
(b) Any g >= 0 supported on D_c has sum_{a<2^L} |ghat(a/2^L)| >= 2^L max g, so (L1 - log mass)/L >= 1 - H(c) > 1/2: the binary circle
    method fails for c < 0.110 even with square-root cancellation of Lambdahat on all minor arcs.
(c) In the "square-root (RH) regime" diff(g) < 1/2 the best weight found is 1_{yS'} * 1_{[0,y)} (R2), c = 0.2368; product (Riesz)
    weights cannot go below 1/4 (numerics R4: diff >= 1 - 2c for tilts). Open window [0.110, 0.2368] for RH-level methods.

## Proposition R4 (product digit weights cannot beat 1/4 in the square-root regime)  [PROVED]
g(m) = prod_{i<L} w_i^{m_i} (0 <= w_i <= 1), ghat(t) = prod_i (1 + w_i e(2^i t)), mass = prod(1+w_i),
mean digit fraction c(g) = (1/L) sum w_i/(1+w_i). Then diff(g) := (1/L) log2( sum_{a<2^L}|ghat(a/2^L)| / mass ) >= 1 - 2c(g).
Proof. Fourier inversion: g(0) = 2^{-L} sum_a ghat(a/2^L), so sum_a |ghat| >= 2^L g(0) = 2^L. Hence diff >= 1 - (1/L) sum log2(1+w_i).
psi(w) = 2w/(1+w) - log2(1+w) has psi(0) = psi(1) = 0, psi' > 0 on [0, 2ln2 - 1), psi' < 0 after: psi >= 0 on [0,1]. QED
Consequence: any circle/explicit-formula argument needing diff < 1/2 (square-root barrier) with a per-bit product weight
(exponential tilts w^{s_2(n-m)}, Mauduit-Rivat-Drmota-type large deviations, cylinders, intervals) gives c >= 1/4.
Non-product weights do better: 1_{yS'} * 1_{[0,y)} reaches 0.2368 (R2). Block-digit weights (base 2^B) can violate diff >= 1-2c.

## Theorem R6 (exactness of the block method)  [PROVED]
Information class. For a non-increasing continuous mu: (0,1) -> [-inf, 1], say a set P of positive integers has block-exceptional
exponent mu if for every eps > 0, X >= X_0(eps), theta in (0,1) with y = 2^l, l = round(theta log2 X): all but X^{mu(theta)+eps}/y of
the aligned blocks [ky, (k+1)y) ⊂ (X/2, X] contain >= y/(3 log X) elements of P.
Define c(mu) = inf_{0<theta<1} [ theta/2 + (1-theta) Hinv( (mu(theta)-theta)/(1-theta) ) ],
Hinv(v) = 0 for v <= 0, = the root in [0,1/2] of H = v for 0 < v < 1, = 1/2 for v >= 1.
(a) If the primes have block-exceptional exponent mu, then f(n) <= (c(mu) + o(1)) L for all n.
(b) For every eps > 0 and L >= L_0 there is a set P' with block-exceptional exponent mu (and P' ∩ (X/2,X] of size ~ X/(2 log X)
    for all X) such that every p in P', p <= n := 2^L - 1, has s_2(n - p) >= (c(mu) - eps) L.
So c(mu) is exactly what block-exceptional-set information can give.
Proof (a). R1 with blocks in (n/2, n] is the case X = n (aligned blocks of the m = n - p variable are aligned blocks of p shifted by n;
use the 2^{l-2}-subblock trick of (b) below to pass between alignments at the cost of o(L)). Choose theta, c' with
(1-theta) H(c') > mu(theta) - theta + eps', c = theta/2 + (1-theta)c' <= c(mu) + eps. QED
Proof (b). Fix c = c(mu) - eps. Base set P0: a Cramer-random set (n in P0 with prob 1/log n independently); a.s. every block of length
>= log^3 X in (X/2, X] has (1 + o(1)) y/log X elements. Delete D = {p <= n : s_2(n - p) < cL} = {p < 2^L : s_2(p) > (1-c)L} (n = 2^L - 1,
so s_2(n-p) = L - s_2(p)). P' = P0 \ D. Bad blocks of P' are blocks with >= 1/3 of their integers in D (plus o(1)-probability events).
Scale X = 2^{aL} (0 < a <= 1), block length y = 2^l, l = theta' aL. Block integers p = yt + r, r < y, s_2(p) = s_2(t) + s_2(r).
At least 1/3 of r have s_2(r) <= l/2 + O(sqrt(l)) ... so a block with >= 1/3 of its p in D needs s_2(t) >= (1-c)L - l/2 - o(L).
t ranges over < 2^{aL - l} values, so #zeros(t) <= (a - 1 + c)L - l/2 + o(L). Count <= 2^{(aL - l) H(c_a') + o(L)},
c_a' = ((a-1+c) - theta' a/2)/(a(1-theta')) <= (c - theta'/2)/(1-theta') since (a-1+c)/a <= c.
By the definition of c(mu), (1-theta') H((c - theta'/2)/(1-theta')) < mu(theta') - theta' - eps'' for every theta' (continuity,
compactness of the theta' range where the bracket is < c(mu)); hence the count is <= X^{mu(theta')}/y. If mu(theta') = -inf the bracket
forces c < theta'/2, i.e. no t qualifies. Unaligned intervals: a bad interval of length ~2^l contains an aligned 2^{l-3}-block with
>= 1/3 deleted, same exponent. Sizes: |D| = 2^{H(c)L + o(L)} = o(X/log X). QED
Values: mu_RH(theta) = 1 - theta (theta <= 1/2), -inf (theta > 1/2): c = 0.236841 (= R2, sharp).
Unconditional (Gafni-Tao mu, every-interval sieve exponent theta0 = 0.516 => mu = -inf above theta0): c = theta0/2 = 0.258.
c(mu) -> 0 requires mu(theta) -> 0 as theta -> 0 (exceptional sets of size X^{o(1)} for intervals of length X^{o(1)}): beyond RH.
Constants: the threshold y/(3 log X) may be replaced by kappa y/log X for any fixed 0 < kappa < 2/3 (BHP-type every-interval bounds
give kappa = 9/100); R1's pigeonhole needs only kappa > 0.
Alignment in (a): each B_s (length 2^l) contains a p-aligned block of length 2^{l-1}; distinct s give disjoint sub-blocks, so
#{s : chosen sub-block bad} <= #bad aligned 2^{l-1}-blocks.

## Remark R6' (central-range digit information does not break R6)  [PROVED sketch]
In the fake set P' of R6(b) (general n: delete p with s_2(n-p) < cL; block s, m = ys + r, deleted iff s_2(r) < K_s := cL - s_2(s)),
a block's distribution of s_2(r) over P' is altered in the central range |k - l/2| <= lambda sqrt(l) only if |K_s - l/2| <= lambda sqrt(l) + o(l),
and those s are counted by the same exponent 2^{(1-theta)L H(c') + o(L)} as the bad blocks. So adding any statement of the form
"outside X^{mu(theta)+o(1)}/y exceptional blocks, s_2(n - p) over primes p in the block obeys a local limit law / equidistribution mod q
in the central range" (Mauduit-Rivat, Drmota-Mauduit-Rivat type, in short intervals) leaves the barrier c(mu) unchanged.
Only large-deviation digit information inside short blocks (|k - l/2| >= eps l) is violated by P' on many blocks; that is the input
any proof below c(mu) must supply (or a non-block weight with an L1/explicit-formula argument).

## Proposition R7 (square-root minor arcs + GRH)  [CHECKED numerics, conditional]
Hypothesis SQ: |sum_{N1<n<=N2} Lambda(n) e(n t)| <= N^{1/2+eps} for t outside the major arcs (q <= N^eps, |t - a/q| <= N^{-1+eps}).
With GRH for the major arcs, the circle method applied to g = 1_{yS'} * 1_{[0,y)} (S' = D_{c'} at scale 2^{L'}) needs only
(1/L) log2(sum_a |ghat(a/x)| / mass) < 1/2. Saddle point: |1hat_{D}(t)| <= r^{-k}(1-r)^{-1} int_0^1 prod_i |1 + r e(psi + 2^i t)| dpsi,
and sum_a prod_i |1 + r e(psi + a 2^i/2^L)| <= 2^L (S_k(r))^{ceil(L/k)}, S_k = sup_{psi,theta} P_{r,psi}^k 1 (positive transfer operator).
compute/sq_rigorous2.py (k = 12, grids with Lipschitz margins) gives per-bit log2 S_k^{1/k} <= 0.0414, 0.0738, 0.1158, 0.1672, 0.2285
for r = 0.3,...,0.7, so diff(D_{c'}) <= 1 + min_r [rho(r) - c' log2 r] - H(c') and c_SQ <= 0.229 (c' ~ 0.10); ~0.221 with the
phase-averaged growth (compute/sq_conditional.py). Not RH-only: under RH the phases are Mellin (log(1 - ys/n)), which destroys the
digit product structure (compute/mellin_l1.py: log-phase L1 tracks Cauchy-Schwarz, linear phase gains).

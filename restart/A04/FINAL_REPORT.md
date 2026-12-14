# A04 final report: binary digit sums of n - p

f(n) = min_{p <= n prime} s_2(n - p), L = log_2 n. Baseline (coordinator): f(n) <= 0.258 L (Järviniemi short intervals, pigeonhole).

## Results (labels)
1. R1 block reduction [PROVED]. n - p = 2^l s + r with s in S' = {s_2(s) <= c'L'} (block index), r pigeonholed in a good block.
   Needs only #(prime-poor aligned 2^l-blocks) < |S'|: an exceptional-set input, not an every-interval count.
2. R2 [PROVED, conditional on RH]: f(n) <= (0.236841 + o(1)) L. (c' = 0.06699, theta = 0.3922; RH exceptional exponent mu(theta) <= 1 - theta.)
   RH + single interval gives only 1/4.
3. R6 exactness [PROVED]. For block-exceptional information with exponent mu, the best bound is exactly
   c(mu) = inf_theta [theta/2 + (1-theta) Hinv((mu(theta)-theta)/(1-theta))]: achieved by R1; matched by fake prime sets
   (Cramér set minus {p : s_2(2^L - 1 - p) < cL}) for n = 2^L - 1. RH: 0.236841 (R2 sharp). Current unconditional mu: 0.258.
   mu(theta) = 1 - A theta gives c = 0.164 (A=2), 0.125 (3), 0.083 (5), 0.046 (10) [table, conditional inputs].
   c(mu) -> 0 iff mu(theta) -> 0 as theta -> 0 (beyond RH). Bounded k (Erdős #10) is out of reach of block information.
4. R6' [PROVED sketch]: adding central-range digit laws in blocks (Mauduit-Rivat / Drmota-Mauduit-Rivat type, same exceptional
   exponent) does not move c(mu). Only large-deviation digit information inside short blocks can.
5. R3 [CHECKED, DEAD END]: unconditional exceptional sets (Gafni-Tao Thm 1.2 + current A(sigma) table): mu(0.40) <= 0.88,
   mu(0.50) <= 0.785; beating 0.258 needs mu(0.411) <= 0.666 (81% of RH strength). LH gives mu <= 1 - theta/2: useless.
   Zero density + any plausible pointwise decay of the digital Mellin kernel K_S'(t) = sum (1 - ys/n)^{it} also fails.
6. R4 [PROVED]: every per-bit product digit weight (exponential tilts w^{s_2(n-m)}, i.e. Mauduit-Rivat/Drmota-type large deviations,
   cylinders, intervals) has Fourier-L1 excess >= 1 - 2c; with the square-root barrier (excess < 1/2) this gives c >= 1/4.
7. R5(b) [PROVED]: any weight supported on {s_2 <= cL} with c < H^{-1}(1/2) = 0.110 has L1 excess >= 1 - H(c) > 1/2:
   circle-method arguments fail below 0.110 even with square-root minor arcs.
8. SQ [CHECKED, conditional on square-root minor arcs for sum Lambda(n) e(n theta) + GRH]: weight 1_{yS'} * 1_{[0,y)} with the
   saddle-point L1 bound for digit sets gives c <= 0.229 (sup-norm transfer bounds with margins), ~0.221 numerically.
9. Tilt / digit-set L1 numerics [CHECKED]: compute/riesz.py, l1_digitset.py, maynard_calib.py (Maynard base 10 diff 0.347 = 27/77).
10. Short-interval large deviations via circle method [HEURISTIC DEAD END]: need minor-arc savings y^{0.28} for prime sums in
    intervals of length x^{0.6}; known savings are x^{delta} with tiny delta.

## What a proof below 0.258 must supply (from R4, R6, R6')
- large-deviation digit information for primes in short blocks (s_2 of the low part <= (1/2 - eps) log y, in most blocks), or
- exceptional-set bounds at >= 81% of RH strength near theta ~ 0.41, or
- a non-block weight with an L1 / explicit-formula gain (needs pointwise decay of digital Mellin sums, eta >~ 0.1).

## Files
PLAN.md, NOTES.md, PROOFS.md (proofs of R1, R1', R2, R3, R4, R5, R6, R6'), compute/*.py (all numbers reproducible: python3 <file>).

# A04 plan: binary digit sums of n - p

Target statement T(c): every large n has a prime p <= n with s_2(n - p) <= (c + o(1)) log_2 n.
Erdős #10 = T with s_2 bounded. Goal: smallest provable c, plus the exact barrier at c -> 0.

## Step 0 (trivial c)
- One prime in [n - n^theta, n] (BHP theta = 0.525) gives s_2(n-p) <= theta log_2 n + 1: c = 0.525.
- Pigeonhole: BHP gives >> y/log n primes in [n-y, n], y = n^0.525. #{m < 2^L : s_2(m) > beta L} <= 2^{H(beta) L},
  H(beta) < 1 for beta > 1/2, so some prime has s_2(n-p) <= (1/2 + eps) L: c = theta/2 = 0.2625.
  Baseline to beat. Counting alone cannot go below theta/2.

## Step 1 (borrow automaton)
m = n - p via borrows b_k: if n_k != b_k then m_k = 1 - p_k, b stays; if n_k = b_k then m_k = p_k, b_{k+1} = p_k.
Reset gadget: prescribe p_j = 1 - n_j, cost <= 1, borrow state known afterwards.
Use: convert "few digits of n - p" into prescribed-digit conditions on p (Bourgain/Swaenepoel) and price it.

## Step 2 (digit methods)
- Mauduit-Rivat truncation survives shifts and reflection: g(k) = w^{s_2(n - k)} satisfies
  g(k + r) conj g(k) = truncated version except on a fraction << r 2^{-mu}. MR/DMR Type I/II should be uniform in n.
- Tilting: Sum_p w^{s_2(n-p)}, w < 1, gives c = w/(1+w) at full range. Needs MR machinery for non-unimodular weights.
- Short intervals + digits: p in [n - n^theta, n] in a digital set; c = beta * theta.
- Power-of-2 moduli: primes in short intervals in classes mod 2^j fix the low j bits of n - p to 0: c = (theta' - delta)/2.

## First lemmas
L1: pigeonhole bound c = theta_BHP / 2 (complete, explicit).
L2: exact cost of the Cauchy-Schwarz diagonal for tilted weights (barrier w_0 below which Type II fails).

## Barrier candidates
- Counting barrier theta/2 for any argument using only prime counts in short intervals.
- L2-mass barrier: 2(1 + w^2)/(1 + w)^2 > 1 for w < 1.
- Parity / sparse-deletion barrier (brief).

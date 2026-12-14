# A08 plan: function-field analogue of Erdős #10

## Dictionary
- Z, base 2, digits {0,1}  <->  F_q[t], base t, digits F_q.
- N ~ 2^n  <->  monic f of degree n (|f| = q^n). log_2 N <-> n.
- "n - p = sum of <= k powers of 2"  <->  "f - P has <= k nonzero coefficients" (Hamming weight).
- Most faithful: q = 2. Then f + {weight <= k} is the Hamming ball of radius k; no carries.
- V1 (coefficient 1 only): f - P = t^{a_1}+...+t^{a_k}. Same as Hamming version for q = 2.
- V2 (free coefficients): f - P = sum c_i t^{a_i}, c_i in F_q.

FF(q,k): every monic f of large degree n equals P + h, P monic irreducible deg n, wt(h) <= k, deg h < n.

## Heuristic
#candidates ~ C(n,k)(q-1)^k, P(irred) ~ 1/n, expected ~ n^{k-1}(q-1)^k/k!. Matches Z: (log N)^{k-1}/k!.

## Regimes
1. n fixed, q -> inf (V2): >= 1 free F_q-parameter; Chebotarev/Lang-Weil. Expect k = 2 for all f, k = 1 outside an explicit exceptional class inside t | f.
   V1 has a finite candidate set (<= n^k) independent of q: large q gives a positive proportion of bad f. Large-q limit is degenerate for V1, too easy for V2. The integer problem lives in regime 2.
2. q fixed, n -> inf: true analogue. Tools: RH for curves (GRH free), char-p tricks (Stickelberger/Pellet, derivative), sieve.

## Targets
- T1 (large q, k=2): uniform count of irreducibles in {f + u t + v}: Morse lemma (generic tangent of y=g(x) not bitangent, p > n) => S_n => explicit Chebotarev.
- T2 (large q, k=1): exact criterion; exceptions exist (t^n, rad(n) not | q-1) and lie in t | f.
- T3 (fixed q, lower bounds): F_2, f = t^n, 8 | n not within distance 2 of an irreducible (Swan + parity). Analogue of Crocker. Look for analogue of "k >= 4".
- T4 (reduction): FF(q,k) => irreducible (k+1)-nomials in every large degree (open problem). Barrier.
- T5 (fixed q, k = k(n)): n/2 + O(log n) from RH via reversal (short intervals <-> APs mod t^l); better from square-root cancellation in short intervals for large fixed q.
- T6 (fixed q, averaged): Romanoff analogue (k=1 positive proportion), Gallagher analogue (density -> 1 as k grows).
- T7: exact computation over F_2, F_3: minimal k per degree, exceptional f.
- Transfer: label each step (a) integer counterpart, (b) needs q -> inf, (c) needs char p / no carries.

## First lemma
Lemma 1 (Morse). char p > n (or 0), g in F[t] deg n >= 2. For u transcendental, g(t) + u t has n-1 distinct critical points with distinct critical values.

# G3 red-team review (phase 4): Theorem S and OC_DENSITY Theorem 1

No flaw found in either; numerics agree with both.

## Theorem S (F3 bundle [internal])
- Step 1: report (5) is a uniform-measure statement, U(G) >= exp(-(D(nu||U)+log 2)/nu(G)) with D << 1 + log log 3Z, uniform over prime sets with d <= Z and all residues; head bound (log 3Q)^{-C0}; box cells mod Q equal mass up to O(KQ/H).
- Step 2: for tail primes q <= A'H with d_q >= H^{1-eps'}, the cell ratio 2^Q has order >= d_q/Q >= H^{1-eps'-o(1)}; Gauss/Korobov gives |phi| <= sqrt(A'H) Q H^{eps'-1} log, small since eps' < 1/2. Per-cell union bound is relative (decoupled from head survival).
- Step 3: counts check under the bit budget with c*C0 < 1.
- Caveat: at realistic H, class (i) is tiny (Q <= exp((log H)^c), c < 1/C0); heavy-clique families (common period ~ exp(H^theta)) sit in the excluded middle.
- CHECKED (two codes): head = all primes dividing 2^Q - 1 (Q = 12, 24, 60), tail = all primes <= 4H with d_q >= H^{0.8}, K = 3, 4, H = 60, 90, 120. Survival(head+tail)/survival(head) = 0.645-0.751 vs predicted 1 - sum_tail 1/q = 0.664-0.708. Head survival 0.318 -> 0.276 -> 0.249 (K=3), 0.368 -> 0.300 (K=4), consistent with (log 3Q)^{-C0}.

## OC_DENSITY Theorem 1 (G2 bundle [internal])
- Proof checked line by line: (E2), split at X = tau*Y^{4 log Y}, Rankin with sigma = 1/log Y, ranges (i) and (iii), Lemma 1, dyadic combination. Cosmetic: Lemma 2(i) needs (log Y)^2 only.
- CHECKED (exact orders of 2 for all 11.08M primes <= 2*10^8): S(Y) >= 0.0880, 0.0495, 0.0423, 0.0318, 0.0303, 0.0288, 0.0201, 0.0155 for Y = 8, 10, 12, 16, 20, 24, 30, 40 (Y*S ~ 0.50-0.70), matching G2 to 3 digits; partial A_Y(tau) 0.06-1.3 vs range (ii)'s 7-9.

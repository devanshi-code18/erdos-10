# A07 model for budget exceptions (HEURISTIC, calibrated on the CHECKED counts)

## Bernoulli sieve model
Odd n, candidate set C_J(n) = {even m <= n-3 : s_2(m) <= J}. Fix a sieve level Q.
Candidate m is killed if some odd prime q <= Q divides n - m. Each surviving candidate is prime independently with
probability p(n-m) = 2 C_Q / ln(n-m), C_Q = prod_{3<=q<=Q} q/(q-1). P(n in E_J) = prod_{survivors} (1 - p).
Expected #E_J ∩ [2^k, 2^(k+1)) = sum over odd n of that probability, estimated by Monte Carlo stratified on the
divisibility pattern of n by S = {3,5,17,257,65537} (src/model.py).

Calibration (E_2, observed = CHECKED counts):
- Bernoulli is stable in Q for Q >= 1000 and matches the data (k=36..44 within sampling error, ~10-15%).
- Poisson form exp(-sum p) is NOT stable in Q (overpredicts 3x at Q=200, 15x at Q=1000): the exceptional n have
  only ~20-45 surviving candidates each with p ~ 0.3-0.5, where exp(-sum p) and prod(1-p) differ by e^{sum p^2/2}.
- Blind test: predictions for k=44,45 written to model/blind_pred_k44_46_Q2000.txt (git commit ac1d0e6) before the
  A run finished: k=44 predicted 1199, observed 1206.
- Dense regime check (E_1 = odd n with no odd prime n - m, s_2(m) <= 1): exact count by A on [2^36, 2^36+2^30):
  44,038,051 of 2^29 odd n (density 0.0820); Bernoulli model (Q = 1000 and 2000) gives 0.0873 and 0.0862 for the
  block [2^36, 2^37); Poisson gives 0.137.
- Stratum shares: the model puts 80-93% of the E_2 mass on n = 0 mod 3*5*17*257 and the rest on n = 0 mod 3*5*17;
  observed: 100% of members are 0 mod 255, 88.2% are 0 mod 257.

## Why E_2 is the Fermat class (PROVED mechanism, elementary)
Fact: 2^{2^i} + 1 | 2^h + 1 iff v_2(h) = i (ord of 2 mod 2^{2^i}+1 is 2^{i+1}, and 2^h = -1 iff h = 2^i mod 2^{i+1}).
F_j = 2^{2^j} - 1 = prod_{i<j} (2^{2^i} + 1). If F_j | n, then for every pair m = 2^b (1 + 2^h) with v_2(h) < j,
2^{2^{v_2(h)}} + 1 divides n - m (composite unless n - m is that divisor), while n - 2^a is coprime to F_j and
n itself is divisible by 3. Survivors: the ~k single powers and the ~k^2/2^{j+1} pairs with 2^j | h (k = log_2 n).

## Asymptotics in the model (HEURISTIC)
Class j has density 1/F_j ~ 2^{-2^j} and expected number of primes among survivors
lambda_j ~ (2 c_F / ln 2)(1 + k / 2^{j+1}), c_F = prod_{q | F_infinity} q/(q-1) ~ 2.0.
Optimising 2^j ~ sqrt(k): #E_2 ∩ [x, 2x] = x exp(-(c + o(1)) sqrt(log x)) with c ~ 3.4 in the crude Poisson-Fermat
version; the calibrated Bernoulli model fitted on k = 40..60 gives log(density) = -7.6 - 2.73 sqrt(ln x)
(local exponent: count per dyadic interval ~ X^{0.77} at X ~ 2^50). Hence: infinitely many n need 4 (known:
Crocker; Pan; Ding-Sun-Zhao >> x exp(-(4+eta) (logloglog x / loglog x) log x)), density -> 0, and the model predicts
the true count is x exp(-Theta(sqrt(log x))), far above the proven lower bound.

## Budget 4 (E_3: b°(n) >= 4) (HEURISTIC prediction: finite, in fact empty)
- Weight-3 candidates: ~k^3/6 (14,192 at k = 44). No Fermat-type collapse: 3 | 1 + 2^x + 2^y iff x, y even (1/4),
  5: 3/16, 17: 3/64 (vs 1/2, 1/4, 1/8 for weight 2).
- Greedy search over residues of n mod all odd primes <= 1000 and all primes q < 2^40 with ord_q(2) <= 90
  (src/greedy.py) maximising the model count of a single class: best class keeps >= 2,800 survivors at k = 44;
  log_2(model count of best class) = -490 (k=30), -747 (k=38), -974 (k=44), -1050 (k=46), -1318 (k=52), -1740 (k=60).
- Data (CHECKED): every E_2 member (the n hardest for weight 2) has r_3(n) >= 414 weight-3 prime representations;
  the minimum over E_2 ∩ [2^k, 2^(k+1)) rises from 414 (k=30) to 799 (k=44). Random odd n: mean r_3 = 859 at k=44.
- Prediction: E_3 is empty; every n >= 2 is a prime plus at most 4 powers of 2, with model probability of any
  failure beyond 2^46 below 2^{-1000}. The minimal eventual k in Erdős #10 is predicted to be exactly 4.

## Large-k extrapolation (src/model_big.py, residue-only, Q=300, nested Fermat strata)
| k | log10 count in [2^k,2^(k+1)) | log10 density | local exponent | dominant Fermat level (primes dividing n) |
|---|---|---|---|---|
| 40 | 2.19 | -9.55 |  | 3·5·17·257 |
| 48 | 4.11 | -10.04 | 0.80 | 3·5·17·257 |
| 56 | 5.83 | -10.73 | 0.71 | 3·5·17·257 |
| 64 | 7.82 | -11.15 | 0.82 | 3·5·17·257 |
| 72 | 9.56 | -11.81 | 0.73 | 3·5·17·257 |
| 80 | 11.51 | -12.27 | 0.81 | 3·5·17·257 |
| 88 | 13.36 | -12.83 | 0.77 | 3·5·17·257 |
| 96 | 15.24 | -13.35 | 0.78 | 3·5·17·257 |
| 104 | 17.12 | -13.88 | 0.78 | 3·5·17·257 |
| 112 | 19.04 | -14.38 | 0.79 | 3·5·17·257 |
| 120 | 20.96 | -14.86 | 0.80 | 3·5·17·257 |
| 128 | 23.00 | -15.23 | 0.85 | 3·5·17·257 |
| 136 | 24.99 | -15.65 | 0.83 | 3·5·17·257 |
| 144 | 27.05 | -16.00 | 0.85 | +65537 |
| 152 | 29.19 | -16.26 | 0.89 | +65537 |
| 160 | 31.36 | -16.51 | 0.90 | +641 |
| 168 | 33.55 | -16.73 | 0.91 | +641 |
| 176 | 35.81 | -16.87 | 0.94 | +641 |
| 184 | 38.02 | -17.07 | 0.92 | +641 |
| 192 | 40.30 | -17.20 | 0.94 | +641 |
| 200 | 42.48 | -17.42 | 0.91 | +641 |
Fit: ln density = -6.65 - 2.94 sqrt(ln x) over k = 48..200 (max residual 1.2); local exponent rises from 0.71 (k~50) to 0.91 (k~200); the dominant class moves from 255·257 | n to 65537 | n and 641 | n near k ~ 140-160, as the sqrt(k) optimisation predicts.

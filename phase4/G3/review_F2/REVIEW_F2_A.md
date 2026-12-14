# G3 red-team review: F2 Theorems A, A′ and the complex-tilt corollary (tilted PNT for binary digits under GRH)

[agent], 14 Dec. Labels: CHECKED = two independent codes agree; PROVED/flaw = hand check of the written proof.

## Verdict

- No flaw found in Theorem A′'s proof:
  - Lemma G: the stationary-phase split, the first-derivative test with monotone f′, the truncation term ≤ x^{1/2}(1+|β|x)^{1/2} for |β| ≤ 1;
  - arcs: major N^{7/10}L², minor N^{4/5}, model Q′ + Q²L ≤ N^{4/5}L;
  - Step 3 at Q = N^{2/5} (2^{b1} ≍ D0² ≤ N^{4/5});
  - the complex-tilt certificate perturbation M′h ≤ (λ + 2q|φ|κ)h.
- The certified window is confirmed by an independent certificate (exact interval extrema instead of F2's centre + Lipschitz), with a two-sided enclosure. All of F2's window endpoints are slightly conservative.
- Numerics to L = 36 (two codes, exact agreement) support the theorem in the window and the asymptotic outside it.
- Two numeric slips and one structural remark, below.

## 1. Transfer-operator certificate r*(q) (CHECKED: my rstar.py vs F2's tilt_rate_cert.py)

My certificate:
- Dyadic level m.
- Upper matrix entries = exact sup of |g| on (k0 + I_i)/2. |g| is monotone on [0,1/2] and [1/2,1], so the sup is at an endpoint; I round outward by 1e-12.
- Lower matrix = inf.
- Collatz–Wielandt bounds give log2 ρ(M_low) ≤ r* ≤ log2 ρ(M_up).

| q | m = 14 upper | m = 18 enclosure | F2 claim |
|---|---|---|---|
| 0.46677 / 0.53323 | 0.19989 | [0.19983, 0.19984] | < 1/5 ✓ |
| 0.44821 / 0.55179 | 0.24990 | [0.24985, 0.24986] | < 1/4 ✓ |
| 0.47713 / 0.52287 | 0.16655 | [0.16649, 0.16649] | < 1/6 ✓ (0.1666) |
| 0.32043 / 0.67957 | 0.49987 | [0.49984, 0.49984] | boundary of r* < 1/2 |
| 0.2368 | 0.63863 | [0.63860, 0.63860] | "≈ 0.633 numerically; certified ≤ 0.6386" |

Exact crossing points by bisection at m = 16 (certified upper bound; the true crossing lies within 1e-5 below each):

| threshold | crossing q | F2's window endpoint |
|---|---|---|
| r* = 1/6 | 0.477084 | 0.47713 |
| r* = 1/5 | 0.466720 | 0.46677 |
| r* = 1/4 | 0.448156 | 0.44821 |
| r* = 1/2 | 0.320340 | 0.3204 |

F2's own code at m = 12 gives 0.20035 at q = 0.46677 (centre + Lipschitz is cruder). At m = 14 it gives q=0.46677: lam=1.148673  r*<= 0.19997   (h ratio 2.24); q=0.53323: lam=1.148688  r*<= 0.19999   (h ratio 2.24).

Slips:
- (a) "r*(0.2368) ≈ 0.633 numerically" is wrong. The rate is 0.63860 (two-sided enclosure; local slope of log2 B_L(0) is also 0.6386 for L = 18…26). 0.633 is the REPORT.md table value for q = 0.76 (= 0.24); the frontier is q = 0.2368 ↔ 0.7632. The certified 0.6386 is right, and the conclusion (> 1/2) is unaffected.
- (b) Wording: "r* < 1/2 fails already at q = 0.32043" is not what the certificate shows. At q = 0.32043 the certificate gives r* ≤ 0.49987 < 1/2; the crossing is at 0.320340. "Window (0.3204, 0.6796)" is right.

## 2. Tilted PNT ratio (CHECKED: C segmented sieve vs independent numpy sieve)

- Both codes accumulate Σ log p per (bit length, popcount), so every L ≤ 36 and every z (real or complex) comes from one pass.
- π(2^32) = 203,280,221, π(2^34) = 762,939,111 and π(2^36) = 2,874,398,515 match the known values.
- All 563 (bit length, popcount) cells agree in count; log-sums agree to 1.7e-14 relative.
- R(L,z) = Σ_{p<2^L} (log p) z^{s2(p)} / ((2z/(1+z))(1+z)^L). The table shows 1e4·(R − 1):

```
ratio R(L,q) = sum_{p<2^L} log p z^{s2(p)} / ((2z/(1+z))(1+z)^L), z=q/(1-q); entries 1e4*(R-1)
q      L=26       L=28       L=30       L=32       L=34       L=36       
0.30000    +20.41    +14.05     +2.07     +3.16     +3.57     +4.99 
0.35000     +7.62     +5.36     -1.84     -1.18     +0.34     +1.10 
0.40000     +0.80     +1.57     -1.39     -0.70     -0.11     +0.19 
0.42000     -0.51     +0.79     -0.99     -0.47     -0.14     +0.06 
0.44000     -1.26     +0.21     -0.68     -0.34     -0.15     -0.00 
0.45000     -1.47     -0.01     -0.56     -0.30     -0.14     -0.02 
0.46677     -1.62     -0.32     -0.42     -0.26     -0.13     -0.04 
0.48000     -1.57     -0.48     -0.34     -0.23     -0.11     -0.04 
0.50000     -1.25     -0.59     -0.24     -0.18     -0.06     -0.05 
0.52000     -0.61     -0.49     -0.10     -0.12     -0.03     -0.04 
0.53323     -0.01     -0.29     +0.04     -0.08     -0.01     -0.04 
0.55000     +0.98     +0.12     +0.31     -0.02     -0.00     -0.03 
0.56000     +1.70     +0.47     +0.54     +0.03     -0.00     -0.03 
0.58000     +3.46     +1.41     +1.25     +0.16     -0.03     -0.04 
0.60000     +5.71     +2.72     +2.44     +0.45     -0.09     -0.05 
0.65000    +13.61     +7.28     +9.96     +3.59     -0.32     -0.04 
0.70000    +21.80     +6.10    +33.24    +15.89     -1.54     +2.14 
0.75000     +7.15    -46.94    +99.28    +44.40     -9.66    +19.17
```

Readings:
- Inside both windows (0.4668–0.5332) the deviation shrinks with L: q = 0.46677 gives 1.6e-4 → 0.04e-4 from L = 26 to 36, and q = 0.5 (plain PNT) gives 1.25e-4 → 0.05e-4.
- Outside the windows (q = 0.35–0.65) it also shrinks, to |R − 1| ≤ 1.1e-4 at L = 36.
- At q = 0.3 and q ≥ 0.7 it is noisy (2–20e-4 at L = 34–36). The noise is consistent with:
  - the effective sample size n_eff = ((1+z)²/(1+z²))^L, i.e. σ ≈ √(L·ln2/n_eff): 2.7e-4 at q = 0.3, L = 36;
  - plus singular-series terms from moduli with small order of 2 (255, 511, 129, 257), whose model values (exp/model.py) track the observed q = 0.3 deviations for L = 26–32 (+32/+15/+8.6/+3.1 vs observed +20/+14/+2.1/+3.2).
- So the asymptotic is plausibly true for all q (as F2 said); only the proof is window-limited.
- Complex tilts at the CLT scale (φ = C/√L): |R − 1| shrinks for C = 1, 2 at every q tested, and for C = 4 from L = 32 to 36 (e.g. q = 0.5: 27e-4 → 8.2e-4 → 4.4e-4).
- At fixed φ ≍ 1 the deviation does not shrink at L ≤ 36 (e.g. φ = 0.7: ≈ 25e-4 at L = 28–32). This is consistent with F2's stated obstruction: fixed φ is not covered.

## 3. Structural remark: a Newman secondary term caps every exact-k local law (CHECKED; new)

- The per-k ratios S_k/M_k (M_k = 2·C(L−1,k−1), the binomial model) oscillate in sign with k at amplitude ≈ 1%. That is 30× the Poisson scale at L = 32 (z-scores up to ±73).
- The weighted RMS of the oscillation is ≈ 1.10–1.15 · 2^{(log_4 3 − 1)L} for L = 20…36 (0.0732 at L = 20, 0.0062 at L = 36).
- At z = −1: Σ_{p<2^L} (log p)(−1)^{s2(p)} = −c_{L mod 2} · 3^{L/2}, with c_even = 0.995–1.03 and c_odd = 0.58–0.60 for L = 16…36. This is exactly the q′ = 3 singular-series term (Newman's phenomenon: |1 − e(1/3)|^L = 3^{L/2}).
- Consequence:
  - The real-tilt theorem sees this term only at size (1 − 3q(1−q))^{L/2}, negligible near q = 1/2.
  - Un-tilting to exact k integrates over φ ∈ [−π, π], and at φ = π the q′ = 3 term is N^{log_4 3} against the main term N/√L.
  - So any exact-k local law #{p < N : s2(p) = k} = (model)(1 + err) has err ≥ N^{log_4 3 − 1 − o(1)} = N^{−0.2075} near k = L/2, unless a Newman correction is added to the main term. A power saving beyond 0.2075 is impossible for the uncorrected law.
  - This does not contradict F2's HYPOTHESIS (which asks only 1 + o(1)), but it fixes the best possible error term and the first secondary term.

## 4. Effective range of the complex-tilt corollary (remark, not a flaw)

- The certificate perturbation raises the rate by about 2q|φ|κ/(λ ln 2) per bit. At the window endpoint (slack 1/5 − r* ≈ 1.1e-4, κ = 2.24, λ = 2^{0.2}) the corollary needs |φ| ≲ 4e-5, i.e. L ≳ 10^{10}·C².
- At q = 0.5 (slack ≈ 0.2, κ = 33) it needs L ≳ 6·10^4·C².
- The statement is asymptotic and correct, but no computation can test its uniformity. The numerics above test only the ratio itself.

## Files

tsieve.c, tsieve36.c (C sieve); tsieve.py, tsieve36.py (numpy sieve); ctable36.txt, ptable36.txt (per-cell tables); ratio.py, ratio36.py, phiprof.py, perk.py, perk_scale.py, newman.py, model.py, bl0.py; rstar.py, crossing.py (independent certificate).

# Fixed-budget signed bounds with the additive GRH estimate discharged

**Base:** `lsernau/grh-lean` commit `72fead1`, `grh-compact`; Lean `4.35.0`; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; `PrimeNumberTheoremAnd` `a4fb6989b07e9c76b511807ae93e33e25b820e9b`. The bundle contains source, not build products. Unpack at `grh-compact`, then run:

```sh
lake exe cache get && bash check-signed-grh.sh
```

## Exports and exact remaining hypotheses

Import `E6.SignedGRHDensity`. The new exports are in `Erdos10.Explicit.SignedGRH`.

| Theorem | Asymptotic failure bound at budget ten | Named inputs |
|---|---|---|
| `signed_k10_window_cert` | `7/2500` (0.2800%) of odd targets in `(X,2X]` | `LiLiuProp52`, `SelbergWindowInput`, `Aone ≤ a1cap` |
| `signed_k10_prefix_cert` | `459/200000` (0.2295%) of odd targets up to `X` | `LiLiuProp52`, `JohnstonTrudgianProp2`, `Aone ≤ a1cap` |

`LiLiuProp52` is Li–Liu, arXiv:2610.15784v1, Proposition 5.2 (the complex large-deviation region). `JohnstonTrudgianProp2` is Johnston–Trudgian, arXiv:2605.17825v2, Proposition 2 (the pair bound with both primes in a single prefix). `SelbergWindowInput` asserts the factor-4 weighted Selberg estimate in the actual window for the required range of positive even shifts; it is independent of the GRH bridge. A prefix upper bound is not subtracted to obtain this window estimate. `Aone = 2*(1 + DeltaK 1)` and `a1cap = 25569/10000 = 2.5569`. The cited decimal bounds on `C₀` and `R₀` give `2*C₀*R₀ < 2.556886258128`, not `2.5568842`. At the corrected cap the prefix seed is bounded by `6.57488` times `X`, and the window seed still by `8.14` times `X`. Both headline percentages are unchanged.

Neither theorem assumes a principal prime-spectrum estimate, prime number theorem, minor-arc supremum, major-arc moment, singular-series mean or arithmetic truncation estimate. `circleInputs_grhLean` obtains the full record from the checked all-modulus `DyadicGRH.signedAdditiveGRH_grhLean`, rather than taking the record as an argument. The previous named-input wrappers remain in their own namespace for compatibility.

## Proof and audit

The von Mangoldt additive estimate transfers to odd-prime prefix differences after removing prime powers and the prime 2. On major cells, the summed squared approximation error is `o(X)`. Model Fourier energy gives the principal mass and tightness, and the additive estimate also implies the minor-arc bound for each layout. The major-model moments use freezing of the lacunary exponential sum at rational centers, with beta width `(log X)^3 / X`. The outer cutoff is `P = X^(1/3)/(log X)^4`; the lower one-power estimate uses the inner cutoff `P/(log X)^3`. Their logarithmic ratios both tend to `1/3`, and the endpoint half-cells combine into one denominator-one cell. The finite Ramanujan expansion, its uniform nonzero-shift limit, the all-power singular-series average and the sum of the squared Möbius/totient weights are checked.

The `#print axioms` audit distinguishes the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) from the inherited numerical checks. The variants without `_cert` take the two variance caps explicitly and use only the standard axioms. Each `_cert` variant inherits exactly nine native checks per cap: eight head shards and one small-modulus check each. The signed integration adds no axioms or native checks. `python3 verify-signed-grh-audit.py signed-grh-audit.txt` checks the names of all axioms and the certified theorem signatures.

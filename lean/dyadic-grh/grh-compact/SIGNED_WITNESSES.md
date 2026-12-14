# Stronger signed budget-ten witnesses

Base: `lsernau/grh-lean` commit `72fead1`, `grh-compact`, Lean `4.35.0`, Mathlib `56a00585`, and `PrimeNumberTheoremAnd` `a4fb6989b07e9c76b511807ae93e33e25b820e9b`. This is a source overlay. Run at `grh-compact`:

```sh
lake exe cache get && bash check-signed-witnesses.sh
```

## Exact conclusions and inputs

The final exports are in `Erdos10.Explicit.Signed`. Import `E6.SignedWitnessCertifiedAP` for the unconditional theorem and `E6.SignedWitnessGRHLean` for the two generalized Riemann hypothesis (GRH) theorems. The check script verifies them in separate Lean environments: the ordinary prime-number-theorem dependency and the GRH proof library both provide a root-level `nabla` declaration at this pin. Neither upstream library was changed.

| Theorem | Asymptotic odd failure density at budget ten | Remaining inputs |
|---|---|---|
| `signed_k10_uncond_09032_cert` | `9032/1000000` (0.9032%) over prefixes | `0 < ε₀ < 1`; the unconditional `MajorArcInput` at degrees 2, 3, 4, 7, 9, 10; `MajorArcSeedInput`; Vaughan `MinorArcInput`; Pintz–Ruzsa I §7 Cor. 2 `PRCor2Printed`; Li–Liu `LiLiuProp52`; Johnston–Trudgian `JohnstonTrudgianProp2`; `A₁` cap; variance caps at degrees 2, 3, 4 |
| `signed_k10_grh_prefix_01656_cert` | `1656/1000000` (0.1656%) over prefixes | Li–Liu `LiLiuProp52`; Pintz–Ruzsa `PRCor1Printed`; Johnston–Trudgian `JohnstonTrudgianProp2`; `A₁` cap; variance caps at degrees 2, 4 |
| `signed_k10_grh_window_01954_cert` | `1954/1000000` (0.1954%) in `(X,2X]` | Li–Liu `LiLiuProp52`; Pintz–Ruzsa `PRCor1Printed`; factor-4 `SelbergWindowInput`; `A₁` cap; variance caps at degrees 2, 4 |

The `A₁` input is `2*(1 + DeltaK 1) ≤ 2.5569`. The cited bounds `C₀ < 0.6601619` and `R₀ < 1.93656` give `2*C₀*R₀ < 2.556886258128 < 2.5569`; the identification with `A₁` is separate from this numerical comparison. The normalized GRH prefix seed cap is `6.57488` in units of `X` (or `3.28744` in units of `2X`); the window cap `8.14` and the unconditional cap `3.25` in units of `2X` are unchanged. The remaining Khalfalah–Pintz caps are `DeltaK 2 ≤ 0.0554900000000`, `DeltaK 3 ≤ 0.0135980000000` and `DeltaK 4 ≤ 0.0039920000000` where required. The window sieve is not obtained by subtracting two prefix upper bounds. The word unconditional concerns the absence of a zero-location hypothesis, not removal of the cited published inputs.

The cap-parametric variants in `E6.SignedWitnessGramDensityAP` (unconditional) and `E6.SignedWitnessGramDensity` (GRH) additionally take the pure seventh, ninth and tenth variance caps. The two variants named GRH in that module take the all-modulus additive estimate. The `_cert` versions use the existing variance certificates and, in the second and third rows, the checked `DyadicGRH.signedAdditiveGRH_grhLean`. The analytic deductions take no PNT, signed major-arc estimate, finite Gram bound, Bernstein positivity or numerical approximation as a new hypothesis.

## Proof structure

- Signed finite Parseval works for arbitrary degree and signed coefficients. Support on represented targets, not positivity, is what Cauchy–Schwarz needs.
- The unconditional column uses the same full `LL X = floor(log₂ X)` for the count, all moments and both exceptional sets. The shortened subbox appears only in the lower bound on the first moment. The other column keeps the shortened length; its radial exceptional-set transfer starts at the full length and uses uniform radius slack. Both printed corollaries use the zero-based sum and integer `N`. `E6.SignedPRTransfer` formalizes Corollary 1's doubling and integer-to-real length transfer; `E6.SignedPRTransferCor2` derives `LargeValuesInput` from printed Corollary 2, including the radius slack and the weakening from `L^-100` to `L^-97`. The underlying cap-parametric unconditional deduction still accepts `LargeValuesInput`.
- For each fixed denominator cutoff and core width, the model comes from ordinary prime number theorem in arithmetic progressions (unconditional) or the all-modulus additive estimate (shortened column). The compact energy comparison and periodic center limits give exact exhaustion. Positivity controls the remaining pure tails, and finite Cauchy–Schwarz controls the corresponding signed tail. The odd and even squarefree denominators are both counted, including the two denominator-one half cells.
- The local Gram head runs through denominator 129 and is checked with an exact cyclic-order residue expansion. The residual uses a weighted square-norm triangle bound and rational upper square roots. The complex bounds use a maximum-modulus reduction followed by exact Bernstein checks on both boundary pieces. No floating-point grid or optimizer is used in the Lean deductions.
- `E6.SignedRepeatFinal` proves the repeated block's minor bounds and the local sum comparison with `DeltaK (1+r+4*m)` for `P(z) = z^(1+r)*(z^8*(2*z-1))^m`. The exact minor bases are `0.585` and `0.465`. These are bounds for the minor term, not an improved overall exponential bound for the represented complement.

`WitnessAnalyticAudit.lean` and `SignedWitnessAudit.lean` separate standard-kernel proofs from the inherited nine checks for each of the seventh, ninth and tenth pure variance certificates. No new native decisions are used.

# Signed fixed-budget density deductions

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, E6 base `1d5754f9679c643440617914e1e5f727faa495db`. Overlay at the base package root and run `lake exe cache get && bash check-signed-density.sh`. To rebuild both variance certificates and verify the no-cap-parameter headlines, add `--certified` to the script invocation.

## Statements and scope

- `Erdos10.Explicit.Signed.signed_k10_window`: at budget 10, odd failures in `(X,2X]` are at most `(7/2500 + ε)*(X/2)` for every positive `ε`, eventually in real `X`.
- `Erdos10.Explicit.Signed.signed_k10_prefix`: at budget 10, odd failures up to `X` are at most `(459/200000 + ε)*(X/2)` on the same scale. The tighter sieve is used only for prefixes.
- Both are deductions from named analytic inputs. They are not statements with no hypotheses, nor derivations from a Lean declaration of Dirichlet GRH alone. Their `CircleInputs` records the ordinary prime number theorem for the logarithmically weighted odd-prime prefix count, the principal-arc mass and tightness, the two separate nonprincipal monomial moments, the lower one-power major-arc moment, the singular-series average, and the minor-arc supremum. The fixed-budget all-modulus additive combination behind those arc estimates is distinct from a dyadic separate-character prime estimate.
- `LiLiuProp52` states Li–Liu, arXiv:2610.15784v1, §5, Proposition 5.2, with parameters `λ`, `ρ`, the exact complex region, and a constant independent of the positive length. `JohnstonTrudgianProp2` states Johnston–Trudgian, arXiv:2605.17825v2, §2.2, Proposition 2 for the positive even shifts needed here. It counts unweighted pairs with both primes `≤N`; `prefixPair_weighted` proves the transfer to logarithmic weights with leading factor `3.3907` against the singular series. The window theorem instead uses the separate factor-4 Selberg upper sieve. No pair asymptotic is assumed.

## Code layout

- `SignedInterface`: definitions and the two published-preprint inputs.
- `SignedCount` and `SignedParseval`: genuine normalized prime-only counts, vanishing on failures, signed Cauchy–Schwarz, and exact finite orthogonality. These arguments do not assume that the signed combination is nonnegative.
- `SignedPNT` and `SignedDiagonal`: uniform endpoint comparison from the ordinary PNT, normalization over ordered tuples (with repeats), and the log-squared prime diagonal in both layouts.
- `SignedPairs`, `SignedSeed`: exact one-power diagonal/off-diagonal decomposition, positive-even-shift normalization, weighted prefix transfer, and full-minus-major seed.
- `SignedArcs`, `SignedLocalization`, and `SignedPrincipal`: measured arc sets and named analytic inputs. The principal input is only mass and tightness for the prime spectrum, and the polynomial estimate there is derived from uniform convergence of `z` near the three half-integer centers. Combine the principal mass with weighted Cauchy–Schwarz on the two pure tails.
- `SignedRegion`, `SignedScale`, `SignedMinor`: complex polynomial and rate certificate, floor and log limits, and the negligible exceptional contribution.
- `SignedNumerics`, `SignedBound`, `SignedMain`: rational constants and assembly. `SignedAudit.lean` shows the exact kernel dependency list.
- `SignedCertified`: `signed_k10_window_cert` and `signed_k10_prefix_cert` use `Erdos10.Delta10.deltaCap9` and `Erdos10.Delta10.deltaCap10`. The outputs have neither variance-cap hypothesis. The underlying bounds proved by the imported certificates are `DeltaK 9 ≤ 133520588/10^13` and `DeltaK 10 ≤ 54676982/10^13`; the signed proof uses the original, weaker caps to preserve its referee-checked constants. Both wrappers still take the named analytic estimates and the `A₁` cap. They inherit 18 native-decision axioms from the two variance certificates (eight head shards and one near-tail check per budget). The new proofs use no native decisions. The cap-parametric theorems above depend only on `propext`, `Classical.choice`, and `Quot.sound`.

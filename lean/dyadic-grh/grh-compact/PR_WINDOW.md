# Theorem 8.10: the exact Pintz–Ruzsa odd-window input

Lean 4.35.0; grh-lean `72fead102f663d5c7a407964a13dc0cf9d977207`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, PrimeNumberTheoremAnd `a4fb6989b07e9c76b511807ae93e33e25b820e9b`. This archive includes the corrected signed proof sources and the new window modules. Extract it into `grh-compact/` on the pinned public checkout.

## Scope

`import E6.PRWindow`; namespace `Erdos10.Explicit.Signed`.

- `pintzRuzsaInput_k10_of_additive` proves `PintzRuzsaInput 10 Δ (tupleShifts 10)` with `DeltaK 10 ≤ Δ`, `SignedAdditiveGRH`, `Aone ≤ a1cap`, `PRCor1Printed`, and `SelbergWindowInput`.
- `pintzRuzsaInput_k10_grhLean` discharges the additive premise with `DyadicGRH.signedAdditiveGRH_grhLean`.
- `x3_k10_density_grhLean` proves the original `1.1017%` upper asymptotic failure density among odd targets in `(X,2X]`, retaining the stated Khalfalah–Pintz variance cap. `import E6.PRWindowCertified` adds `x3_k10_density_grhLean_cert` in the same Lean namespace and discharges that cap using the existing degree-ten certificate. The latter inherits its nine native axioms and introduces none.

These are the original `tupleShifts` list, its multiplicities, its exponent range `1,…,⌊log₂(X/40)⌋`, and `Rsum` with the actual von Mangoldt weights. No arbitrary list family is claimed. `PintzRuzsaInput` is an actual window bound; the printed prefix Lemma 13 of Pintz–Ruzsa I is not an assumption or a window subtraction. The only Pintz–Ruzsa input is their printed Corollary 1.

## Proof

The existing principal and remote major arcs bound the shortened pure moment by `2(1+Δ)X`. The one-power Selberg window seed is `8.14X`, with an arbitrary asymptotic slack. The printed large-value estimate is first transferred to a radius strictly below `0.716344`; this leaves room for comparing the full and shortened normalized dyadic sums, so the final radius is exactly `rhoPR`.

The shortened and full normalized degree-ten counts differ by `o(√X)` in the discrete square norm. A sup norm comparison of the dyadic sums alone is insufficient: the coefficient energy of the weighted prime sum is `O(X log X)`. Keeping one dyadic factor yields the stronger bound by `O(δ|z_short|+δ²)` with `δ=O(1/√log X)`. Its one-power energy on the enlarged prime range is `O(X)` by the two windows at `X` and `X/2`. Finite orthogonality gives the count estimate.

The omitted prime-power square norm is at most the square of the tuple count times `Σ_{m≤2X,m not prime} Λ(m)²`, which is `o(X)` by the Chebyshev difference bound. The exact first moment follows from prime number theorem estimates at the translated endpoints of the original window. There is no remaining first-moment assumption.

## Reproduce

From `grh-compact/`, run `lake exe cache get`, then `bash check-pr-window.sh`. The script checks the exact theorem types and axiom closures and runs `leanchecker` on the two headline modules.

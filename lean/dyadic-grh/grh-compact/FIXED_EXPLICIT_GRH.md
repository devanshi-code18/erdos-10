# Exact bridges for Proposition 8.7 and Theorem 8.8

Lean 4.35.0; grh-lean `72fead102f663d5c7a407964a13dc0cf9d977207`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, PrimeNumberTheoremAnd `a4fb6989b07e9c76b511807ae93e33e25b820e9b`. Extract the source overlay into `grh-compact/` on that pin.

## Proposition 8.7

`import E6.FixedGRHConsequences`. In namespace `Erdos10.GRH`, `prop_fixed_grh_i_grhLean` and `prop_fixed_grh_ii_grhLean` prove the two consequences for the exact von Mangoldt spectrum on the closed window `[3X/4,2X]`. The restricted prefix estimate is subtracted at the integer just before the left endpoint. The bound for the full Ramanujan spectrum follows through the existing localized Dirichlet approximation. The unrestricted `GRHMajorArc` proposition is not asserted; the legacy deductions remain available.

## Theorem 8.8 and Corollary 8.9

`import E6.FixedExplicitGRH`. In namespace `Erdos10.Explicit.Signed`:

- `fixed_mainTermInput`: the original `MainTermInput k δ (1 + DeltaK k)`; no premise besides the ranges of `k` and `δ`.
- `fixed_varianceInput_grhLean`: the original `GRHVarianceInput`, for `2 ≤ k`, `0 < δ ≤ 1/5000`, and `2 ≤ cR`. Retains the cap on `Aone`, the printed Pintz–Ruzsa I Corollary 1, and the shortened prime-only factor-4 Selberg window input.
- `thm_fixed_explicit_grhLean`, `thm_fixed_explicit_all_grhLean`, `cor_fixed_classes_grhLean`: all stated odd-window and all-integers bounds for budgets in Theorem 8.8, and positive lower density in each residue class modulo at most 480. The degree-ten variance cap is an explicit input in these declarations.
- `E6.FixedExplicitCertified` supplies the optional degree-ten certificate wrappers. They inherit the nine axioms of the existing certificate and introduce no native arithmetic.

The model and mixed moments retain the original `RQ`, odd denominators `Q = X^(1/4−δ)`, original ordered tuple list (including multiplicities), exponent range `Lx k X`, and actual von Mangoldt coefficients. For the model square, the exact odd-window geometric sum makes the off-diagonal error `O(Q⁴)` in normalized tuple units, before division by `X`. The odd-denominator arithmetic tends to `1 + DeltaK k`. For the mixed moment, the same arithmetic is obtained by the additive estimate at the rational centers on each translated original window `(X-s,2X-s]`; the error is `O(X^(7/8) log² X)` in those units. Neither comparison assumes an unproved shifted-prime estimate. The prime number theorem for the exact list comes from the same additive estimate at zero.

The pure upper bound of Theorem 8.10 is generalized to every fixed `k ≥ 2` and retains its named inputs. Subtracting twice the mixed moment and adding the model square cancels the common term `2(1+DeltaK k)`. The remaining coefficient `8.14·rhoPR^(2k−2)` is bounded by the original `(3/4)^(2k−2)·(3.75 cR+0.65)` for `cR ≥ 2`. This avoids treating a bound on the residual diagonal or a large-value exponent at radius `0.75` as an additional premise.

## Reproduce

From `grh-compact/`, run `lake exe cache get`, then `bash check-fixed-explicit.sh`.

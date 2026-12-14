# Restricted additive twists and the tilted-digit and level-set consequences

Lean 4.35.0, public base `72fead102f663d5c7a407964a13dc0cf9d977207`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, PrimeNumberTheoremAnd `a4fb6989b07e9c76b511807ae93e33e25b820e9b`. Apply in `grh-compact/` on that base.

## Lemma 6.17, restricted form

For every integer `x ≥ 2`, modulus `1 ≤ q ≤ x`, Dirichlet character `χ` modulo `q`, and real `β` with `|β|√x ≤ 16`, one uniform constant bounds

```text
|∑_{1≤n≤x} Λ(n) χ(n) e(nβ) − 1_{χ=1} ∑_{1≤n≤x} e(nβ)|
    ≤ C √x √(1 + |β|x) log²(qx).
```

This is `E5.LemmaGcharRestricted`; `E5.lemmaGcharRestricted_grhLean` proves it. The extra left-contour term in the formalized character bound is absorbed because `1+|β|x ≤ 17√x`. The arithmetic progression expansion gives the analogous restricted additive estimate `E5.lemmaGRestricted_grhLean` in `E5.TiltAdditiveGRH`: add the factor `√q` and replace the principal indicator by `μ(q)/φ(q)` when the frequency is `a/q+β` with `gcd(a,q)=1`. No claim is made about the unrestricted all-offset statements.

For the tilted-digit proofs, the largest enlarged offset is `2/(q Q_D) + 3/N`, for `x=N−1`, `N≤32 Q_D²` and `q≥1`. Multiplication by `√x` bounds this by `12+3=15≤16`. Restricting to smaller prefix lengths preserves the required bound. This provides the input to the original Gallagher interval and partial summation arguments without changing the density range or the Fourier certificates.

`import E5.TiltPNTGRH` adds `E5.thm_A3_grhLean`, `E5.thm_A3c_grhLean`, `E5.cor_6_15_v24_grhLean` and `E5.cor_6_16_GRH_grhLean`. The real and complex tilted prime number theorems keep the slack window `[0.4159,0.5841]`. The large-deviation and central-limit conclusions on the stated interior window are unchanged. The original named-input headline lemmas remain available for compatibility.

## Proposition 8.17, consequence at λ ≥ 0.73

`import E5.Fixed.GRHLean` exports `E5.prop_8_10_consequently_grhLean` for the concrete `E5.fixedResidual`. The localized residual selects a Dirichlet rational at height `√X` and subtracts exactly its `(μ/φ)v` term from the von Mangoldt spectrum on `[3X/4,2X]`, at `X=2^L`. Proposition 8.7(i) gives its sup bound. The original level-set certificate yields the integral bound `2^{0.99L}` eventually, uniformly for `λ ≥ 0.73`. `E5.prop_8_10_consequently_of_selection` proves the same estimate for any valid selection.

## Reproduce and audit

On the pinned checkout, extract the overlay in `grh-compact/`, then run `lake exe cache get`, `bash check-tilt-grh.sh`, and `bash check-fixed-level-grh.sh`.

- Both restricted analytic estimates and the localized residual sup bound use only `propext`, `Classical.choice`, and `Quot.sound`.
- Each of the four tilted-digit declarations inherits exactly `E5.certF_ok._native.native_decide.ax_1_1` and `E5.certG_ok._native.native_decide.ax_1_1` beyond those three axioms. The 27 ported tilt modules introduce no native evaluations.
- The level-set consequence (both variants) inherits exactly `E5.boxes073_ok._native.native_decide.ax_1_1` beyond the three standard axioms. The port retains the other five original level-set certificates, separately checked in `FixedLevelGRHAudit.lean`; none is used by the `λ ≥ 0.73` consequence. No new native evaluations were introduced.

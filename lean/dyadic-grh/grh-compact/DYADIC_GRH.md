# Dyadic Dirichlet GRH bridge

Target base: `lsernau/grh-lean`, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
`grh-compact/`. Pins: Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`,
PrimeNumberTheoremAnd `a4fb6989b07e9c76b511807ae93e33e25b820e9b`.
The E5 sources are from the binary-budget proof (`bd9a9d1`); the E4 zeta helpers
come from the E4 RH bridge (`6320741`). `E4RH.Inputs` only needs Mathlib and its
original prime-number-theorem import. The E5 compatibility change consists of two
induction case tags and three import shims for the existing E4 declarations.

From this directory, with a toolchain manager using `lean-toolchain`:

```sh
lake exe cache get
lake build +DyadicGRH.Assembly
```

`DyadicGRH.grhchar2_of_zeroData` is the checked assembly from the ordinary and
Dirichlet zero statements plus `PrimitiveZeroData` (local count, left edge,
common safe horizontal height). The target is exactly `E5.Cyl.GRHchar2`; the
coefficient-level imprimitive reduction and the principal prime-2 correction
are proved. No Dirichlet completed-function estimates left of the imaginary
axis are needed for this pointwise error: the left edge is `Re s = 1/10`.

Build `DyadicGRH.Main` to get `DyadicGRH.grhchar2_of_grhLean`,
`DyadicGRH.carryBound_02347`, and `DyadicGRH.eventually_prime_add_powers_02347`
with no hypotheses. `DyadicGRH.ZeroData` proves all three uniform zero-side
estimates using the public zero statements, not new analytic inputs.
The script `bash check-dyadic-grh.sh` builds the target and audits these
exports and their underlying GRH theorems using `#print axioms`.
The complete target passed (9,938 jobs); the seven outputs in
`final-axioms.txt` list only `propext`, `Classical.choice`, and `Quot.sound`.

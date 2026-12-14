# Proposition 6.13: the bounded-weight actual-prime moment barrier

Standalone Lean 4.35.0 package, from grh-lean `72fead102f663d5c7a407964a13dc0cf9d977207` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. No dependency on the signed bounds, the RH bridge, or PrimeNumberTheoremAnd.

## Exports

`import E5.WeightedMomentBarrier`; namespace `Erdos10.WeightedBarrier`.

- `weighted_moment_barrier`: given the two prime-only log-squared estimates for the unit weight, for each fixed `c < E4.cRH` one real weight in `[0,2]` on the actual primes excludes all sufficiently large Mersenne witnesses at budget `c`, preserves the same two estimates, and changes the two global digit observables by exponentially small amounts.
- `no_black_box_below_cRH`: assuming the unit weight satisfies the stated input class, that class cannot imply the eventual budget at any fixed `c < E4.cRH`.
- `weighted_moment_barrier_sharp`: under the same baseline assumption, `E4.cRH` is the least limiting coefficient for the class (arbitrary positive slack, not attainment at equality).
- `budget_eventually_of_selberg`: the upper direction requires only the weighted prime-only mean square and the bounds on the weight. `no_short_mersenne_powerlist` rules out lists with repeated powers as well.

## Scope and proof

`WeightedMomentBarrierStatement.lean` defines the real-endpoint mass on `(x,y]`, the pointwise `√x log²(2x)` error and the uniform `Xh log² X` mean square for real `1 ≤ h ≤ X`. Both baseline estimates are named inputs, not derived from a mean square for von Mangoldt with a larger logarithmic exponent.

Disjoint good dyadic repair cells conserve unweighted prime mass after deleting the forbidden primes. Bad children give a uniform per-scale count via the mean square for light children and a strict-slack digit estimate for heavy children. Prefix errors have one partial cell. For the mean square, short cells are charged by endpoint energy, and long cells by endpoint length or the baseline integrand. Geometric scale sums preserve both logarithms. The upper direction uses the existing entropy optimum and the block argument with nonnegative weighted prime mass on actual primes.

Global tilts use the allowed one-density range `[0.416,0.584]`, with complex arguments `|φ| ≤ T/√L`. The prescribed cylinders fix at most `0.0021L` bits including parity and the leading digit, and are counted without logarithmic prime weights. The theorem does not rule out a stronger result for the literal unweighted primes or an argument using a functional equation, growing-modulus characters, or local tilted or progression counts.

## Reproduce

In this package, run `lake exe cache get` followed by `bash check-weighted-moment-barrier.sh`. The script builds the headline module, checks the five named declarations against the exact standard axiom set, and rechecks the module with `leanchecker`. To integrate into grh-compact, copy the source files under `src/carry/E5/` beginning `WeightedMomentBarrier`; keep the host project's Lake configuration and check reused dependencies are present.

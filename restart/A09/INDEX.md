# A09 proof index

Scope: a private short-arithmetic-progression attack on Erdős #10. No uniform sublogarithmic bound for actual primes, and no constant-budget disproof.

- `REPORT.md`: dyadic transfer, Mersenne carries, the verified polynomial pointwise dyadic range, and the absolute explicit-formula obstruction. `AUDIT.md`: self-referee.
- `ADAPTIVE.md`: the smaller pointwise ratio exponent 21/40 for growing polylogarithmic moduli; uniform high-conductor mass for arbitrary admissible weights; deletion obstruction simultaneous over adaptive moduli.
- `MEAN.md`: unconditional density-one near-diagonal statement at quotient length $X^{1/6+\varepsilon}$, conditional density-one logarithmic quotient under generalized Riemann hypothesis, and the conditional uniform coefficient 0.23715. Also additive and typical multiplicative Fourier mass.
- `SMOOTH_MERSENNE.md`: constructive polynomial-size Mersenne moduli with uniform pointwise short prime progressions, and the separate sparse padding cost.
- `CANONICAL.md`, `LACUNARY.md`, `SHORT_DENSITY.md`, `RANDOM_CRT.md`: exact adaptive shift count; sharp positive-density threshold and its localization; unconditional Chinese remainder obstructions for the actual primes in explicitly limited modulus ranges.
- `SHARPNESS.md`: the limit $b_*=0.2579761457\ldots$ is sharp for the stated black-box inputs, using a prime-subset model. `STRUCTURE.md` and `EH_STABILITY.md` extend the model to fixed-order Gowers uniformity, binary subcubes, and separately to square-root absolute errors plus the full averaged Elliott–Halberstam scale.
- `SELECTIVE.md`, `SIGNED.md`, and `MOMENTS.md`: exact and approximate optimal tradeoffs for canceling specified dyadic conductors, even for signed residue minorants; uniform Fourier moments for concrete admissible subsets.
- `SWEEP.md` and `SWEEP_LARGE.md`: reproducible, exact finite near-window checks through $2^{37}$, no extrapolation.
- `NEXT_INPUT.md`: the excluded routes and the precise additional short-interval or correlation estimate that would improve the budget.

Run `python3 check.py` for the first collection of exact algebra checks. Other proofs have their own `check_*.py` where useful. All asymptotic inputs are cited inside the corresponding file. The exact base-2 scope of the 2019 Banks–Shparlinski cumulative theorem is not needed for the conclusions.

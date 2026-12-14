# Markov carry bound: verified theorem with no hypotheses

Base: `lsernau/grh-lean` at `72fead102f663d5c7a407964a13dc0cf9d977207`. The archive is a source overlay for the repository root. It includes the previous dyadic prime bridge and the finite-memory improvement in `grh-compact/`. Pins: Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, PrimeNumberTheoremAnd `a4fb6989b07e9c76b511807ae93e33e25b820e9b`.

After unpacking at the base repository root:

```sh
cd grh-compact
lake exe cache get
bash check-markov-carry.sh
```

`import DyadicGRH.MarkovMain` provides the following with no hypotheses:

- `DyadicGRH.carryBound_023460702 : E5.Carry.CarryBound (23460702/100000000)`;
- `DyadicGRH.carryBound_0234608 : E5.Carry.CarryBound (234608/1000000)`;
- `DyadicGRH.eventually_prime_add_powers_023460702`: the exact coefficient in prime-plus-powers form, with a prime strictly above `7*n/8`.

The full target `DyadicGRH.MarkovMain` built successfully (9,953 jobs). All ten outputs in `markov-final-axioms.txt` list only `propext`, `Classical.choice`, and `Quot.sound`. The proof is a growing-budget result. It does not assert a fixed budget or a practical threshold.

The generic finite-state law uses a uniform common-atom coupling, block convexity and an exponential moment bound, then conditions on small atom masses. The exact sparse stationary witness and all numerical slack inequalities are proved in `CarryMarkovWitness` and `CarryMarkovBudget`. The weighted Fourier identity and the two per-residue tail bounds turn the finite-state probability law into a prime; the checked dyadic character estimate is discharged by `DyadicGRH.grhchar2_of_grhLean`.

# E8: growing-budget exceptional sets

Lean 4.36.0, with Mathlib pinned in `lakefile.toml` and `lake-manifest.json`.
This is an independent Lake project; the E5 modules it imports are vendored.

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

`E8/Inputs.lean` records the five literature inputs from Section 6 as `Prop`s.
`E8/ZeroCount.lean` records the separately named I6, the signed unit-height
zero count used in the major-arc remainder estimate. It is not present in the
paper's displayed I3 formula. I3 keeps the paper's cutoff conventions (real `t`, inclusive cutoff), which follow
from the explicit formula at real `x` cited below; I4 is stated for `4/5 < σ`, the range
in which counting `Re ρ ≥ σ` follows from (1.4). No assumption
is registered as a Lean axiom. The existence of positive real constants in the
inputs is not a certificate of numerical effectivity.

## References for the inputs

- I1: R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge
  University Press, 1997, Theorem 3.1.
- I2: H. Halberstam and H.-E. Richert, *Sieve Methods*, London Mathematical
  Society Monographs 4, Academic Press, 1974 (two-dimensional Selberg sieve).
- I3: K. S. Kedlaya, *Notes on analytic number theory*, [§11.1](https://kskedlaya.org/ant/chapter-11.html);
  for real `x`, the proof of [Theorem 10.1 with Lemma 10.2](https://kskedlaya.org/ant/chapter-10.html)
  (see `Inputs.lean` for the conventions and why `2 ≤ T ≤ t` absorbs the real-`x` terms).
- I4: Jutila, as quoted in J. Thorner and A. Zaman, [*An explicit version of
  Bombieri's log-free density estimate and Sárközy's theorem for shifted
  primes*](https://arxiv.org/abs/2208.11123), Forum Math. 36 (2024), (1.4).
- I5: Classical zero-free region for ζ (see N. D. Elkies, [*A zerofree
  region for ζ(s)*](https://people.math.harvard.edu/~elkies/M229.20/free.pdf));
  the alternating zeta series gives the absence of real zeros on `(0,1)`.
- I6: K. S. Kedlaya, *Notes on analytic number theory*, Lemma 11.1; H. Davenport,
  *Multiplicative Number Theory*, Chapter 16; H. L.
  Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*, Theorem
  10.17; see also Thorner–Zaman, Lemma 3.8, for the local count.

## Checked interfaces

- `Romanoff.lemma_6_2`: prime and parity-model energy bounds.
- `highSet_volume_scale`, `highGrid_log`, `paper_digit_parameters`: Lemma 6.3,
  including the exact binary entropy in the grid estimate.
- `lowBlock_highGrid`: Lemma 6.4, including power-of-two denominators.
- `MajorRetained.pointwise_majorArc_retained`: major-arc expansion with the same
  retained zero family on every arc. All discarded zeros are accounted for in
  the error term.
- `ParityLocal.local_two_arc_bounds`: high zeta-zero energy and the low
  zeta-zero absolute integral, with the two actual weighted local branches.
- `theorem_6_1`: the growing-budget result, with I1–I6 as explicit premises.

The circle proof uses disjoint translated arcs on a real fundamental period,
then transfers to the normalized Haar L² space. At every odd shell exception
the full coefficient is exactly −2; the low-zero correction has coefficient
at most 1/2. Parseval and the shell count produce the exponent 1/200.

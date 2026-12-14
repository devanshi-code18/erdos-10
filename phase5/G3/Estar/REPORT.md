# E* / E3 survey: R′-fold sums of powers of 2 mod p, and additive energies of ⟨2⟩ (G3, phase 5)

Private. 14 Dec 2026.
Scope: every prime p < 10⁷ with d = ord_p 2 ≤ 60. That is 81 primes, 74 of them with d ≥ 10; the largest is p = 3,033,169 with d = 58.

**Labels.** CHECKED means two independent codes agree exactly. HYPOTHESIS and STRUCTURAL (proved by a one-line argument, given below) are marked where used.

## Method
- Code 1, `conv.c` / `conv2.c` (C): dense integer convolution of the counting measure on H = ⟨2⟩ ⊂ Z/p, R′ = 1..8 times. Counts are exact over all d^{R′} ordered tuples (a₁..a_{R′}) mod d. The C code records:
  - the max over all residues n, with argmax and multiplicity;
  - the count at n = 0;
  - the support size;
  - the energy Σ_n r_k(n)², computed in 128-bit.
- Code 2, `conv.py` / `conv2.py` (numpy): an independent roll-based convolution with exact int64 and Python-int energies. It asserts Σ r = d^{R′} at every step.
- The two codes agree on every number: 81 primes × R′ = 1..8 × all columns, energies included.
- Notation:
  - Pr_{R′}(n) = r_{R′}(n)/d^{R′}, with M_{R′} = max_n Pr_{R′}(n);
  - T_k = Σ_n r_k(n)² = #{x₁+…+x_k = y₁+…+y_k, xᵢ, yᵢ ∈ H};
  - e_k = log T_k / log d − (2k − 2).

## Answers

### (E*): smallest R′ and η with M_{R′} ≤ C/p + C·d^{−2−η}, uniformly in n
| R′ | Verdict | Worst case | Reason |
|---|---|---|---|
| 4 | **Fails for even d** (any η > 0). For odd d it holds with η = 1, C ≈ 12 | even d, n ≡ 0: M₄·d² = 3.16–3.28 for every even d with p ≥ d³ | STRUCTURAL: −1 ∈ H when d is even, so pairs (x, −x) give r₄(0) ≥ 3d² − 2d |
| 6 | **Holds with η = 1** (fitted C = 19.0); η > 1 is impossible for even d | even d, n ≡ 0: M₆·d³ = 18.7–21.5 (p ≥ d³), decreasing in d toward 15 | STRUCTURAL: r₆(0) ≥ 15·d³(1 − O(1/d)) from the 15 perfect matchings into ± pairs |
| 8 | Holds with η = 2 (C = 74); η > 2 is impossible for even d | even d, n ≡ 0: M₈·d⁴ = 177–227, decreasing toward 105 | r₈(0) ≥ 105·d⁴(1 − O(1/d)) |

- In general, R′ = 2k with d even gives M_{2k} ≥ (2k−1)!!·d^{−k}(1 − o(1)), so η ≤ k − 2. **R′ = 6 is the smallest number of draws with η > 0 uniformly, and there η = 1 is optimal.**
- **Odd d.**
  - When 3 | d, the zero-sum triples x + ωx + ω²x = 0 (ω = 2^{d/3}) give exactly M₄ = 12·d^{−3}. This holds at d = 27, 33, 39 and 57, all with p ≥ d³, and the max is at a nonzero n.
  - They also give M₆ ≈ 52–64·d^{−4}.
  - Other odd d: M₄ ≈ 1.4–3.3·d^{−3} and M₆ ≈ 6–21·d^{−4}. The exception is d = 55 (p = 201961), where M₆·d⁴ = 54 but Pr·p = 1.2, i.e. the uniform term dominates.
  - So odd d is never the binding case.
- Fitted constants (max over primes with d ≥ 10 of M_{R′}/(1/p + d^{−2−η})):

| R′ | η = 0.5 | η = 1 | η = 1.5 | η = 2 |
|---|---|---|---|---|
| 4 | 23.8 | 171.9 (grows with d: 11.7 → 93.6 → 171.9 across d-bins) | 935 | 2600 |
| 6 | 3.7 | **19.0** (bins 3.1 / 15.6 / 19.0, saturating at ≈ 15–20) | 107.7 (grows) | 347 (grows) |
| 8 | 1.2 | 4.7 | 23.1 | **74.4** (bins 6.6 / 16.2 / 74.4) |

  The full table by regime (all p, p ≥ d², p ≥ d³), split into even and odd d and by d-bin, is in `fit_tables.md`.
  - How to read the bins: at small d we have p ≪ d^{R′/2}, so the 1/p term dominates and C looks small. The constants for R′ = 6, η = 1 and R′ = 8, η = 2 rise toward the structural limits 15 and 105, which bound them from below as d → ∞ with p ≫ d^{R′/2}.
  - For any larger η (e.g. R′ = 6, η = 1.5: 8.9 → 43.1 → 107.7) the constant grows like d^{η−η_max} without bound.

### (E3) via energies: is η > 0 plausible in T_k ≤ d^{2k−2−η}?
- **k = 2: no.** T₂ ≥ 2d² − d (odd d) or 3d² − 2d (even d) trivially, so e₂ > 0 always. CHECKED: e₂ ∈ [+0.17, +0.34] for p ≥ d³, slowly tending to 0 like log 3/log d. The energy route needs k ≥ 3.
- **k = 3: yes, plausibly η → 1** (HYPOTHESIS, with strong numerical support).
  - In the regime p ≥ d³ (16 primes, d = 13–58), e₃ ∈ [−0.55, −0.12]. So T₃ ≈ d^{3.45 … 3.88}, against the target d^{4−η} and the known bound d^{4.25}.
  - The model T₃ = c·d³ + d⁶/p fits precisely: T₃/(6d³ + d⁶/p) = 0.94–1.09 for odd d and 3.06–3.30 for even d. That is c ≈ 6 (the diagonal x = σ(y)) or c ≈ 15 + O(1) (the ± matchings, since T₃ = r₆(0) when −1 ∈ H).
  - Hence η = 1 − log c/log d − o(1), positive once d > 20^{1/η'} for the desired η'. The worst observed case is d = 32 (p = 65537), e₃ = −0.115.
  - **Conjecture consistent with all data:** T₃(⟨2⟩ mod p) ≤ C(d³ + d⁶/p) with C ≈ 20. The d⁶/p term is ≤ d^{4−η} iff p ≥ d^{2+η}, which holds automatically in the (E3) range d < p^{ε′} once ε′ < 1/(2+η).
- **k = 4:** e₄ ∈ [−1.13, −0.43] for p ≥ d³. T₄ ≈ c·d⁴ + d⁸/p (c ≈ 105 for even d), consistent with η ≈ 2 at k = 4.
- Link to the counts: max_n r_{2k}(n) ≤ T_k by Cauchy–Schwarz, with equality at n = 0 for even d. So T₃ ≤ d^{4−η} gives M₆ ≤ d^{−2−η}, which is exactly (E*) at R′ = 6. The data has max r₆ = T₃ for every even d.

### (E3) partial sums on the surveyed primes (sum over p with Y < d ≤ 60 of M_{R′})
| R′ | all p, Y = 10 / 20 / 30 / 40 | only p ≥ d³, Y = 10 / 20 / 30 / 40 |
|---|---|---|
| 4 | 0.566 / 0.298 / 0.192 / 0.112 | 0.0142 / 0.0122 / 0.0114 / 0.0026 |
| 6 | 0.502 / 0.255 / 0.167 / 0.098 | 0.0028 / 0.0021 / 0.0020 / 0.0003 |
| 8 | 0.493 / 0.249 / 0.164 / 0.096 | 0.0010 / 0.0006 / 0.0006 / 0.0001 |

- The "all p" sums are dominated by primes p ≈ d (Pr ≈ 1/p, e.g. p = d + 1). Those lie outside the (E3) range d < p^{ε′}.
- Inside the range, M₆ ≈ 20·d^{−3} per prime. The number of primes of order d with p ≥ d^{1/ε′} is ≤ ε′·d/log₂ d. So the tail is Σ_{d>Y} 20ε′/(d² log₂ d) ≤ 1/16 already for small Y [heuristic count, not a proof].

## Worst cases (all CHECKED)
- **Even d, n ≡ 0, at every R′.** The largest observed constants are at d = 32 (p = 65537), d = 34 (p = 43691), d = 46 (p = 2,796,203) and d = 58 (p = 3,033,169).
- **d = 54, p = 87211** (2·27: both ± pairs and order-3 triples): M₆·d³ = 33.6 and M₈·d⁴ = 511, the largest for p ≥ d²·⁸.
- **3 | d, odd:** M₄ = 12/d³ exactly, at nonzero n.
- **Small p (p ≈ d to d²):** Pr ≈ 1/p, the uniform term dominates. Examples: p = d + 1 for d = 10, 12, 18, 28, 36, 52, 58, 60.

## Caveats
- p < 10⁷ and d ≤ 60 give p ≤ d^{4.5}. The (E3) regime d < p^{ε′} with small ε′ cannot be reached numerically, so only trends in d are shown.
- The structural lower bounds are exact; the upper-bound fits are empirical.

## Files (bundle)
- `conv.c`, `conv2.c`, `conv.py`, `conv2.py`: the two codes.
- `primes.txt`: the 81 primes with their orders.
- `c2_all.txt`, `py2_all.txt`: raw output, identical.
- `maxcount_table.md`: per prime and R′ = 4, 6, 8, the max count, argmax n, Pr·p and Pr·d^{R′/2}.
- `energy_table.md`: T₂, T₃, T₄ and e_k per prime.
- `fit_tables.md`, `fit.py`, `energy.py`.

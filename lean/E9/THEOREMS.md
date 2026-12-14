# Cluster E9 (Erdős #10, Lean certificates): theorem index

Pin: Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (same as E2). `bash reproduce.sh`
builds and prints the audit (`axioms.txt`). No `sorry`, no new axioms. Every finite check is a kernel
`decide +kernel` (axioms `[propext, Classical.choice, Quot.sound]` or a subset), except one
`native_decide` (`CoreMain.core_ok`, Theorem 9.9's core evaluation); its auxiliary axiom
`core_ok._native.native_decide.ax_1_1` appears only under `CoreMain`. On a 32 GB machine build with
`gen/night_build.sh` (bounded parallelism; about 80 min in total).

Paper: v22, labels as in E0's inventory.

## Proposition 10.9 `prop:barriers-r2data`, range `25 ≤ d ≤ 400` (complete)

| Lean name | File | Status |
|---|---|---|
| `Erdos10.E9.R2.r2data_25_400` | `E9/R2All.lean` | kernel |
| `Erdos10.E9.R2.D<d>.bound`, `D<d>.check` (`25 ≤ d ≤ 400`) | `E9/R2/D<d>.lean` | kernel |
| `Erdos10.E9.R2.r2_le_of_classOK`, `dvd_primPart`, `bound_of_dCheck`, `count_sums`, `count_vals` | `E9/R2Gen.lean` | kernel |
| `Erdos10.E9.Pock.prime_of_pockCheck`, `prime_of_checkCerts` | `E9/Pock.lean` | kernel |

**Statement.** `r2 q d c = #{(i, j) ∈ [0, d)² : 2^i + 2^j ≡ c (mod q)}` (verbatim the definition of
`Erdos10.E2.R2.r2`). For `25 ≤ d ≤ 400` and every prime `q` with `orderOf (2 : ZMod q) = d`:
`d² ≤ q → ∀ c ≠ 0, r2 q d c ≤ 17` and `d⁴ ≤ q → ∀ c ≠ 0, r2 q d c ≤ 11`. Together with E2's
`r2data_le_24` (`8 ≤ d ≤ 24`, 19 primes) this is the paper's statement over all 1049 primitive prime
factors with `8 ≤ d ≤ 400` (1030 of them have `25 ≤ d ≤ 400`; 6 are above `2^256`).

**Method.**
- *Factorizations.* `primPart d es = (2^d - 1) / gcd(2^d - 1, ∏_{p ∣ d} (2^{d/p} - 1))`; every prime
  of order `d` divides it (`dvd_primPart`). Each `D<d>` gives its complete factorization `fs`
  (`primPart d es = ∏ fs` checked in the kernel). It also contains the intrinsic prime (`p ∣ d`) when
  that divides; 10 such entries, all `< d²`, so they need no bound.
- *Primality.* Pocklington's criterion (`prime_of_pockCheck`: `F ∣ n - 1`, `n < F²`, `a^{n-1} ≡ 1`,
  `gcd(a^{(n-1)/p} - 1, n) = 1` for `p ∣ F`), recursive, with Mathlib's kernel-efficient `powMod`.
  The factor of `n - 1` in each certificate covers more than half of its digits.
- *`R₂` bound.* Write `2^i + 2^j = 2^j (1 + 2^k)`, `k = i - j mod d`. Then
  `r2 q d c ≤ #{k < d : 1 + 2^k ≢ 0, (1 + 2^k)^d ≡ c^d}`: the multiplicity of one label in
  `[(1 + 2^k)^d mod q]` (`r2_le_of_classOK`). The kernel check is `d` modular powers and a `d²`
  multiplicity count. Observed maxima `R₂(q)` over the range: at most 9 (`d = 44`, `260`).
- *Kernel cost.* 3 to 55 s per `d` (4 GB). 376 modules in about 50 min on 4 cores.

**Inputs.**
- Factorizations: PARI/GP `factor` for 363 values of `d`. For 13 values of `d`
  (`277, 289, 293, 311, 317, 349, 353, 359, 361, 367, 383, 391, 397`) the complete factorizations of
  `2^d - 1` come from the public factor database (factordb.com, status FF).
- For one prime (`d = 389`), a partial factorization of `n - 1` also comes from factordb.com.
- None of this is trusted: products and primality are re-checked in the kernel.
- Generator: `gen/prim.py`, `gen/fdb.py`, `gen/certgen.py`, `gen/genall.py`.

## Theorem 9.9 `thm:cong-10000` (complete; kernel plus one `native_decide`)

| Lean name | File | Status |
|---|---|---|
| `Erdos10.E9.CoreMain.three_powers_10000` | `E9/CoreMain.lean` | kernel + one `native_decide` (`core_ok`) |
| `Erdos10.E9.CoreMain.core_ok` (`coreCheck L C = true`) | `E9/CoreMain.lean` | `native_decide` on the precompiled evaluator `E9Fast.Core`: evaluated `true` (38 min 42 s, one core, 2.7 GB) |
| `Erdos10.E9.Core.core_of_check`, `core_of_bounds`, `wspec_le_wmax`, `wone_eq`, `vfast_eq`, `h2core_get`, `wspec_le_shift`, `acc60_eq` | `E9/CoreSpec.lean`, `E9/CoreAlg.lean` | kernel |
| `Erdos10.E9.PeelMain.three_powers_of_core` | `E9/PeelMain.lean` | kernel, assumes `CoreClaim` |
| `Erdos10.E9.PeelMain.stages_ok` (281 stages), `certs_ok`, `complete_ok`, `final_ok` | `E9/PeelMain.lean` | kernel |
| `Erdos10.E9.Peel.stage_lift`, `of_checkStages`, `mem_of_completeCheck` | `E9/Peel.lean` | kernel |
| `Erdos10.E9.Three.lift_count`, `lift_bad_le`, `energy_cyc`, `atom_le_abound`, `card_range_mod3` | `E9/Three.lean` | kernel |
| `Erdos10.E9.Atom.atom_le_sq`, `atom_sq_le_energy` (the atom lemma) | `E9/Atom.lean` | kernel |

**Statement.** `three_powers_10000 (r : ℕ → ℕ) : ∃ a b c ≥ 1, ∀ p, p.Prime → p ≠ 2 → p ≤ 10000 →
(2^a + 2^b + 2^c) % p ≠ r p % p`.

**Core (kernel-proved reduction plus one evaluation).**
- `CoreSpec`: exponent triples `e ∈ [0, n)³`. `Wspec p ℓ R ρ = #{e ∈ [0, ℓ)³ : S3 e 1155` avoids the
  pattern `R` at `3, 5, 7, 11`, `S3 e p = ρ}` with `ℓ = lcm(60, ord_p 2)`: exactly the paper's count over
  exponent triples modulo `lcm(60, d(p))`.
- `core_of_bounds` is the union bound over `[0, L)³`: `Σ_p max_ρ Wspec / (ℓ/60)³ < Acc60(R)` for the
  pattern `R` of `r` implies a triple avoiding every core prime. The 1155 patterns are all checked
  directly; there is no doubling symmetry.
- `CoreAlg` proves the evaluator correct:
  - the pair histogram over `[0, ℓ)²` (`h2core_get`);
  - the triple count from it (`vfast_eq`, `wone_eq`);
  - the shift `e ↦ e + 60 (mod ℓ)` multiplies the target by `2^60` (`wspec_le_shift`), so the maximum
    over orbit representatives bounds every target, given the computed orbit cover (`coverOK`, checked);
  - `acc60Arr = Acc60` (the same evaluator at `p = 1`);
  - `core_of_check`: `coreCheck = true` implies the core claim.
- `E9Fast/Core.lean` (core Lean only, `precompileModules = true`) is the evaluator itself.
  - Cost: about `6.6·10¹⁰` array operations (pairs `Σ(60d)² = 2.4·10¹⁰`, triples `3.2·10¹⁰`,
    patterns `10¹⁰`); evaluated in 38 min 42 s on one core (2.7 GB).
  - It agrees with `exact/counts11.cc` where compared: `p = 241`, `3851` at pattern 0, and brute force
    for `p = 13, 17`.
- `core_ok` is the only `native_decide` in E9. Its auxiliary axiom is
  `Erdos10.E9.CoreMain.core_ok._native.native_decide.ax_1_1 : decide (coreCheck L C = true) = true`
  (`#print`); it appears only under `CoreMain` (`core_ok`, `three_powers_10000`), see `axioms.txt`.
  The trusted base for 9.9 is therefore the kernel plus the Lean compiler on `E9Fast/Core.lean`.

**Peeling (kernel).**
- *Atom lemma.* For a finite set `H` in a field and `c₁, c₂, c₃ ≠ 0`, `N(r) ≤ |H|²` and
  `N(r)² ≤ |H| · E(H)`. For `d = 2` this gives `3/8`.
- *Energy.* `E(⟨g⟩) = d · #{v + w - 1 ∈ H}`, with membership checked as `x^d = 1`.
- *Lifting.* `lift_count`: the lifts of a triple along `x + M j` hit `ρ` exactly `(K/d)³ N(ρ)` times.
- *Stages.* `stage_lift` checks the 281 stages of `exact/peel.py`, with `M = L / q^c` (`L` = lcm of all
  orders, 810 digits).
- *Primes and completeness.* 1228 Lucas certificates, plus completeness for the odd primes `≤ 10000`.
- *Margin.* The largest stage sum is `0.98433 < 1`. Kernel: 286 s, 21 GB.

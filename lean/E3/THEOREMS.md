# THEOREMS (cluster E3: no-covering theorems of Erdős #10, Lean phase)

Pin: Lean v4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Build and axiom audit: `./reproduce.sh` (needs the E0 package at `../E0`). Full `#print axioms` output: `axioms.txt`. No `sorry`, no new axioms, no `native_decide` (all proofs kernel-checked); published inputs are explicit hypotheses (`def … : Prop`).

## Headline: paper theorems from published inputs only

| Paper (v26) | Lean | Published inputs used |
|---|---|---|
| 10.19 Theorem S (`thm:barriers-S`), v26 range: every `c ∈ (0,1)`, bound `c_K H^K/(2 log 3Q)` | `E3.thmS26_lit : … → TheoremS26` | BGK, Bourgain (Kim 2.3), Bourgain–Chang (two-prime; Cor 4.5), PolyBSG, Brun–Titchmarsh |
| 10.19 Theorem S, v22 form (bound `H^K (log 3Q)^{-C₀}/2`, `c < 1/C₀`) | `E3.thmS_lit : … → ∃ C₀ > 0, TheoremS C₀` | BGK, Bourgain–Chang (two-prime; Cor 4.5), PolyBSG, Brun–Titchmarsh |
| 10.20 head dimension one (`thm:barriers-head`), complete model | `E3.headDimOne_lit : … → HeadDimOne` | BGK, Bourgain (Kim 2.3), Bourgain–Chang (two-prime), PolyBSG, Brun–Titchmarsh |
| 10.20, box part (exponents in `[0,E)`, `E ≍ H`) | `E3.headDimOneBoxComparable_of_bazzi : BazziRazborov → HeadDimOne → HeadDimOneBoxComparable` | as 10.20, plus Bazzi–Razborov |
| 10.21 Theorem S′ (`thm:barriers-Sprime`) | `E3.thmSprime_lit : … → ∀ c' ∈ (0,1/3), TheoremSprime c'` | Bazzi–Razborov, BGK, Bourgain (Kim 2.3), Bourgain–Chang (two-prime; Cor 4.5), PolyBSG, Brun–Titchmarsh |
| Theorem S″ (`thm:barriers-Sdouble`) | `E3.thmSdouble_lit : … → TheoremSdouble c'` | as S′ |
| Theorem S‴ (`thm:barriers-Striple`) | `E3.S3.thmStriple_lit : … → ∀ c' ∈ (0,1/3), TheoremStriple c'` | as S′, plus Rudnev |
| 10.28 MS′ (`thm:barriers-MSprime`), complete model | `E3.msPrime_lit : … → MSprimeComplete` | as 10.20 |
| 10.31 MS♮ (`thm:barriers-MSnat`), box-law clauses | `E3.MS.msnat_lit : … → MSnatBox` | Bazzi–Razborov, BGK, Bourgain (Kim 2.3), Bourgain–Chang (two-prime; Cor 4.5), PolyBSG, Brun–Titchmarsh, Iwaniec–Kowalski Lemma 6.3 |
| 10.32 NC_K (`thm:barriers-NC`) | `E3.MS.nck_lit : … → NCK` | as 10.31, plus Rudnev |
| 10.11 conic families (`prop:barriers-conic`), both directions | `E3.Conic.conic_reducible_iff_C : n ≠ 0 → (¬ Irreducible P ↔ α + γ = 2β − 2)` over `ℂ`; `E3.Conic.conic_reducible_iff_Q : Odd n → (¬ Irreducible P ↔ α + γ = 2β − 2 ∧ Even α ∧ IsSquare n)` over `ℚ`; `E3.Conic.conicPoly_eq_sq` (E3/Conic.lean) | kernel (no inputs) |
| 9.16 Theorem R (`thm:cong-rough`, v61): rough remainders `(log n)^c` with a fixed number of powers of 2 | `E3.R.theoremR_lit' : … → TheoremR` (E3/RLitGen.lean) | BGK, Bourgain–Chang (two-prime; Cor 4.5 not used), PolyBSG, Brun–Titchmarsh, Bourgain (Kim 2.3), Iwaniec–Kowalski Lemma 6.3 (`BetaSieveIK`) |

Every theorem in the table uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`; see `axioms.txt`).

## Published inputs (the only hypotheses)

| Lean name | File | Source, stated as |
|---|---|---|
| `Erdos10.E0.BGK` | ../E0/ErdosE0/Defs.lean | Bourgain–Glibichuk–Konyagin, J. London Math. Soc. 73 (2006), Theorem 1: `|∑_{x∈H} e(tx/p)| ≤ |H| p^{-η}` for subgroups `|H| ≥ p^ε`, `t ≢ 0`. |
| `Erdos10.E0.BourgainChangTwoPrime` | ../E0/ErdosE0/Defs.lean | Bourgain–Chang, GAFA 2006 (preprint 2004), Theorem 2.1, balanced two-prime case. |
| `E3.BourgainChangCor45` | E3/InputBC.lean | Bourgain–Chang, GAFA 16 (2006), Cor 4.5 (preprint numbering), with the source's implicit range `q^δ < t ≤ ord_q θ` (Cor 4.5 is Thm 4.1 applied to `{θ^s : s ≤ t}`). Without that range the statement is false (`q = 7`, `θ = 2`, `δ = 1/2`: `∑_{s≤3m} e_7(2^s) = mη`, `|η| = √2`). |
| `Erdos10.E0.PolyBSG` | ../E0/ErdosE0/Defs.lean | Polynomial Balog–Szemerédi–Gowers (Tao–Vu, Additive Combinatorics, Theorem 2.29), symmetric form. |
| `Erdos10.BrunTitchmarsh` | ../E0/ErdosE0/BrunTitchmarsh.lean | Montgomery–Vaughan, Mathematika 20 (1973), Theorem 2. |
| `E3.BourgainArbitrary` | E3/HeadInputs.lean | Bourgain's arbitrary-modulus subgroup bound, as stated in Kim (arXiv:1509.03768), Theorem 2.3. |
| `E3.HeadSandwich.BazziRazborov` | E3/HeadSandwichBazzi.lean | Bazzi, SIAM J. Comput. 38 (2009); Razborov, ACM ToCT 1 (2009), Theorem 1 (quantitative DNF form). |
| `E3.MS.BetaSieveIK` | E3/MSnatPieces.lean | Iwaniec–Kowalski, *Analytic Number Theory*, Lemma 6.3, verbatim: `κ > 0`, `z ≥ 2`, `D ≥ z^{9κ+1}`, multiplicative density `0 ≤ g(p) < 1` satisfying IK (6.34) `∏_{w≤p<z}(1−g(p))^{-1} ≤ K (log z/log w)^κ` for `2 ≤ w < z`; upper and lower β-sieve weights (`β = 9κ+1`, level `D`) with error `e^{9κ+1−s}K^{10}`. The only sieve input. |
| (derived) `E3.BetaSieveFL`, `E3.MS.BetaSieveFLGen` | E3/MSnatPieces.lean, E3/RSieveGen.lean | The fundamental lemma with the additive dimension condition `(log z/log w)^κ(1 + K/log w)`, error factor `(1 + K/log 2)^{10}`: consequences of `BetaSieveIK` with `K′ = 1 + K/log 2` (`E3.MS.betaSieveFL_of_IK`, `E3.MS.betaSieveFLGen_of_IK`). Not inputs. |
| `E3.RudnevPointPlane` | E3/Rudnev.lean | Rudnev, Combinatorica 38 (2018), arXiv:1407.0426, Theorem 3 (points/planes in `ℙ³`), special case `𝔽 = 𝔽_p`, affine points, planes `aX + bY + Z = d`. |

Discharged (no longer hypotheses): Mertens' second theorem (`E3.mertens2`, proved in the E0 package), (5) (`E3.bound5_of_E0`), the subgroup atom lemma (`E3.atomLemma_of_E0`), `BGKPrime` (`E3.bgkPrime_of_E0`), `FibreHit` (`E3.fibreHit`), `TouchWeight` (`E3.touchWeight_of_shared`), `NewPrimeExclusion` (`E3.newPrimeExclusion`), and every MS♮ piece (table below). Korobov's bound is not needed anywhere.

## Results

| Paper label | Statement (as formalized) | Lean name | File | Status |
|---|---|---|---|---|
| (fix) | Period reduction: under `BourgainChangCor45`, for all `t` (no upper bound), `|∑_{s=1}^t e_q(ξθ^s)| ≤ t·T^{-ε} + t^{1-ε} + q^δ`, `T = ord_q θ`. | `E3.bc_period_reduction` | E3/BCReduction.lean | modulo `BourgainChangCor45` |
| (5) remark | (5) at budget `K` implies (5) at every `K' ≥ K` with the same `C₀` (conditioning on the extra exponents). | `E3.bound5_mono` | E3/Bound5.lean | kernel |
| — | Fourier counting: if every nonzero frequency has `∏_i|∑_{a∈S_i} e_q(ξ2^a)| ≤ B`, then `|#{a ∈ ∏S_i : ∑2^{a_i} ≡ r} − ∏|S_i|/q| ≤ B`. | `E3.abs_count_hits_sub_le` | E3/Fourier.lean | kernel |
| — | Head proportion: for `K ≥ 4`, `completeAvoid ≥ 0.6·(log 3Q)^{-C₀}·L^K` (from (5) for `Q ≥ 3`; for `Q ≤ 2` the head is `∅` or `{3}` and a direct count gives `≥ 0.6`). | `E3.head_proportion` | E3/Bound5.lean | modulo `Bound5` |
| — | Big primes: `ord_q 2 ≥ H` ⇒ at most `H^{K-1}` box tuples hit `q`; `2 ≤ ord_q 2 ≤ H` ⇒ at most `(2H)^K(1/q + C_A ord^{-A})` (atom lemma). | `E3.card_box_hit_le_of_ord_ge`, `E3.card_box_hit_le_atom` | E3/Tail.lean | kernel / modulo `AtomLemma` |
| — | Theorem S, deterministic form (explicit inequality for each `H, Q, P, r`). | `E3.thmS_main` | E3/MainS.lean | modulo inputs |
| **10.19** `thm:barriers-S` | **Theorem S.** For every `A ≥ 1` there are `K`, `ε' > 0`, `c ∈ (0, 1/C₀)` and `H₀` such that for all `H ≥ H₀`, every finite set `P` of odd primes with `∏_{q∈P} q ≤ 2^{AH}`, all residues `r`, and every integer `Q ≥ 1` with `log Q ≤ (log H)^c`: if each `q ∈ P` has `ord_q 2 ∣ Q` or `ord_q 2 ≥ H^{1-ε'}`, then at least `H^K (log 3Q)^{-C₀}/2` tuples `a ∈ [0,H)^K` satisfy `∑_i 2^{a_i} ≢ r_q (mod q)` for every `q ∈ P`. Here `C₀` is the constant of (5) (`Bound5 K_univ C₀`). | `E3.thmS : Bound5 K_univ C₀ → AtomLemma → BourgainChangCor45 → Mertens2 → TheoremS C₀` (statement `E3.TheoremS`) | E3/TheoremS.lean, E3/Statements.lean | **Lean, modulo (5), atom lemma, Bourgain–Chang Cor 4.5, Mertens** |

Parameter choices in the proof: `ε' = 1/20`, `c = min(1/(2C₀), 1/2)`, `K` even with `K ≥ max(K_univ, K_atom(4), 4, 10/ε)`, `ε` the one-prime Bourgain–Chang saving at `δ = 1/2`; `H₀ = ⌈exp Λ⌉ + 1` with explicit `Λ`.

Notes for the faithfulness audit:
- The paper's proof applies (5) with `Z = Q`, which needs `Q ≥ 3`. For `Q ∈ {1, 2}` the head is empty or `{3}`; `head_proportion` handles these directly (an exact count of sums of `K` terms from `{1,2}` mod 3).
- In the proof, `ε'` is fixed at `1/20` rather than the paper's `0.2`. The theorem only asserts that some `ε' > 0` exists, so this is a proof choice, not a change to the statement.
- The cell decomposition uses the lcm `L` of the head orders (which divides `Q`) instead of `Q`. Then `ord_q(2^L) ≥ ord_q 2 / L ≥ H^{1-ε'}/Q`.

| 10.32 (proof, §9 of X1) | Four-term concentration: for `p` odd prime, `ord_p 2 ≥ E ≥ 1`, `2E³ ≤ c p²` and `K ≥ 4`, every residue is hit by at most `C₁ E^{K-2}√E` tuples of `[0,E)^K`. Steps proved: the incidence injection `(s₁..s₄,u,u') ↦ ((s₁u, u'⁻¹, s₂), (u⁻¹, −s₃u', s₄))`, at most `2E` planes through any line (Cartesian grid), `E⁺(S)E² ≤ C(n√n + 2En)`, `E⁺(S) ≤ 7C⁺E²√E`, four-term atom `≤ E⁺(S)` (Cauchy–Schwarz), extra summands do not increase atoms. | `E3.card_box_hit_le_rudnev` (also `energy_mul_sq_le`, `energy_le`, `four_sum_le_energy`, `hitsZ_add`) | E3/Rudnev.lean | modulo `RudnevPointPlane` |

| — | Bonferroni inequalities for `∏_{p∈T}(1-x_p)`, `x_p ∈ [0,1]`: odd truncations are lower bounds, even truncations upper bounds; `e_j ≤ (∑x)^j/j!`. | `E3.bonferroni`, `E3.bonf_le_prod`, `E3.prod_le_bonf`, `E3.esym_le` | E3/NCKDefs.lean | kernel |
| 10.32 (proof) | NC_K deterministic form: survivors `≥ H^K Π (c f_r − κ A_odd − ε S) − ∑_{removed p} #hits(p)`, from the pointwise sandwich `w⁻ ≤ 1_{avoid Q} ≤ w⁺`, Bonferroni at odd depth with `w⁻` at even and `w⁺` at odd depths, and the mixed means. | `E3.nck_main` | E3/NCKMain.lean | kernel (abstract weights) |
| **10.32** `thm:barriers-NC` | **NC_K.** There is an even `K_*` and `c₁ > 0` such that for every `A ≥ 1` there is `H₀(A)`: for `H ≥ H₀`, every finite set `P` of odd primes with `∏_{q∈P} q ≤ 2^{AH}` and all residues `r_q` leave at least `c₁ H^{K_*}/log H` tuples of `[0,H)^{K_*}` avoiding every `q ∈ P`. | `E3.thmNC : MSnatBox → AtomLemma → BourgainChangCor45 → RudnevPointPlane → Mertens2 → NCK` (statement `E3.NCK`) | E3/TheoremNC.lean, E3/NCKDefs.lean | **Lean, modulo MS♮ (box-law clauses), atom lemma, Bourgain–Chang Cor 4.5, Rudnev, Mertens** |

`E3.MSnatBox` (E3/NCKDefs.lean) states the box-law clauses (i)–(iii) of paper Thm 10.31 (MS♮) with the paper's quantifiers; it is proved from published inputs as `E3.MS.msnat_lit` (section on 10.31 below). Notes on that statement:
- Quantifier order as in the paper's dependency chain (proof of 10.32): `c, C'` depend on `c', a, b` only; `η₀` on `c', a, b`; `K₀` on `η` and the depth `r`; the threshold `H₀` additionally on the fixed `A₁` and on the tolerance `ε` that formalizes the uniform `o(Π/N_J)` of (iii).
- (iii) is stated for arbitrary targets of `J`, with the same weights; the complete-model clauses of 10.31 are omitted (10.32 uses only the box law), so `MSnatBox` is implied by 10.31 as stated.

Proof of 10.32 as formalized: `c' = a = 1/4`, `b = 3`, `η = min(η₀, 1/10)`, odd depth `r` with `(log(1/η)+1)^{r+1}/(r+1)! ≤ η/16`; `K_*` even and at least `K₀(η,r)`, the atom thresholds at exponents `3` and `3/η+1`, `4` and `3/(η ε_BC)`; `A₁ = max(1, 10 A log 2/c₂)` with `c₂ = 0.8 c e^{-(B+|C|+3)}/3` (`B, C` the Mertens constants), `c₁ = c₂/2`. Removed absolutely: sparse middle primes (atom lemma, exponent 3, at most `d` primes of order `d`), tail primes in `(A₁H, H⁴]` (one-prime Bourgain–Chang, `δ = η/5`, period-reduced), in `(H⁴, ∞)` with order in `[H^η, H)` (atom lemma, exponent `3/η+1`), and with order `≥ H` (four-term concentration via Rudnev). `Π ≥ e^{-(B+|C|+3)}/(3η log H)` uses Mertens and `|{p : ord_p 2 ≤ Z₁}| ≤ (Z₁+1)²` for the large head primes. The paper's survivor bound `Π(7/8 cη − κ_*(C'+1)/(2η))` is replaced by the equivalent estimate `c(∏(1−1/p) − e_{r+1}) − (κ_*/2 + ε)∏(1+1/p) ≥ 0.8 cη`; no gap found.

### Theorem 10.20 (head dimension one): progress

| Item | Statement | Lean name | File | Status |
|---|---|---|---|---|
| inputs | `BGKPrime` (Kowalski arXiv:2401.04756 Thm 1.1), `BourgainArbitrary` (Kim arXiv:1509.03768 Thm 2.3), `BrunTitchmarsh` (Montgomery–Vaughan 1973 Thm 2) | — | E3/HeadInputs.lean | named inputs |
| foundation | complete model on CRT blocks: `crtEquiv`, `dependsOn_fst`, `fibre_count_bounds`, `lower_step`, `upper_step`, `count_lift`, `card_fin_eq_cplx` | — | E3/Complete.lean, E3/HeadLift.lean | kernel |
| shared | `FibreHit`: on fibres of the blocks outside `I(q)` (`ord_q 2 = sR`, `s ∣ m`, `R ∣ n`, `R ≥ q^{1/20}`), `|#hits − n^K/q| ≤ C n^K/q²` | `E3.fibreHit : BGKPrime → FibreHit` | E3/FibreHit.lean | modulo BGK |
| iteration | `(∀ K ≥ K₁ even, OneStepLower K ∧ OneStepUpper K) → Bound5 → HeadDimOne` (iteration `log z ↦ √(log z)`, base from (5) and the finitely many primes of bounded order) | `E3.headDimOne_of_steps` | E3/HeadIter.lean | kernel |
| (3a) lower half | `∃ K₁, ∀ K ≥ K₁, Even K → OneStepLower K`, i.e. `U(G_z) ≥ U(G_0) V(P_new)(1 − 2/(log z)²)`. Local deletion with `F` = tests not touching `I(q)` (modulus split `M = m n`, `n` the `I(q)`-part of `M`, `s`/`R` the corresponding parts of `ord_q 2`), induction over the good primes (`lower_iter`), conversion between moduli (`avoid_count_eq`, `hit_count_eq`), touching weight `∑_{p: ℓ ∣ ord_p 2} U(B_p) ≪ (1 + log log z)/(ℓ − 1)` (dense primes via `TouchWeight`, sparse via the atom lemma at exponent 20), `|I(q)| log Y ≤ log z`, `∏_{good}(1 − 1/q − C/q²) ≥ V(P_new)(1 − 2C/⌊z₀⌋)`, `Y = (log z)^{C₀/2+6}`, bad primes by `NewPrimeExclusion` at `D = C₀/2+4`, relative errors against `U(G_0) V(P_new) ≥ 2^{-C₀} e^{-(B+|C|+3)} (log z)^{-C₀/2-1}/10` (from (5) and Mertens) | `E3.oneStepLower : Bound5 → AtomLemma → BGKPrime → Mertens2 → TouchWeight → NewPrimeExclusion → …` (core: `E3.lower_det`) | E3/HeadLowerStep.lean … E3/HeadLowerFinal.lean | modulo inputs |
| (3b) upper half | see the section below | `E3.HU.oneStepUpper_of_inputs_noMertens_BGK` | E3/HU*.lean | modulo inputs |
| **10.20** `thm:barriers-head` (complete model) | **The head has dimension one**: for every sufficiently large even `K` there are `c_K, C_K' > 0` with `c_K V(P) ≤ U(G_z) ≤ C_K' V(P)` for every `z ≥ 2`, every finite set `P` of odd primes with `ord_p 2 ≤ z`, and all targets | `E3.headDimOne_thm : BGKPrime → BourgainArbitrary → AtomLemma → Mertens2 → TouchWeight → NewPrimeExclusion → Bound5 K_univ C₀ → HeadDimOne` | E3/HeadDimOne.lean | **Lean, modulo BGK, Bourgain (arbitrary modulus), atom lemma, Mertens, (5), `TouchWeight`, `NewPrimeExclusion`; all but the published inputs discharged in `E3.headDimOne_lit`** |

The box part of 10.20 (exponents uniform in `[0,E)`, `E ≍ H`, `z ≤ Z₁`) uses the head sandwich of Theorem S′: `E3.headDimOneBoxComparable_of_bazzi` (E3/HeadSandwichFinish.lean), modulo Bazzi–Razborov.

## Thm 10.20 (head dimension one), part (3b): the upper half of the one-step recurrence

Files: E3/HUTwoPrime.lean, E3/HUBridge.lean, E3/HUAtom.lean, E3/HUStep.lean, E3/HUIter.lean, E3/HUDet.lean, E3/HUAnalytic.lean, E3/HUMain.lean (namespace `E3.HU`; no shared name changed). Axiom audit: `lake env lean scripts/AxiomsHU.lean` (output `axiomsHU.txt`): all std axioms only, no `sorry`.

| Statement | Lean name | Status |
|---|---|---|
| **(3b)** `∃ K₁, ∀ K ≥ K₁, Even K → OneStepUpper K`, i.e. `U(G_z) ≤ U(G_0) V(P_new)(1 + C/(log z)²)` | `E3.HU.oneStepUpper_of_inputs : BourgainArbitrary → AtomLemma → Mertens2 → Bound5 K_univ C₀ → FibreHit → TouchWeight → NewPrimeExclusion → …` | modulo the listed inputs |
| same, with `FibreHit` discharged by `E3.fibreHit` | `E3.HU.oneStepUpper_of_inputs_BGK` (takes `BGKPrime` instead of `FibreHit`) | modulo inputs |
| same, **`Mertens2` discharged** | `E3.HU.oneStepUpper_of_inputs_noMertens : BourgainArbitrary → AtomLemma → Bound5 K_univ C₀ → FibreHit → TouchWeight → NewPrimeExclusion → …` | modulo the listed inputs |
| same, `Mertens2` and `FibreHit` discharged | `E3.HU.oneStepUpper_of_inputs_noMertens_BGK` (takes `BGKPrime`) | modulo inputs |
| Upper half of Mertens: `∑_{p ≤ x} 1/p ≤ log log x + B'` | `E3.HU.mertensUpper_proof` (from `Erdos10.mertensReciprocal_proof`, ErdosE0/MertensProof.lean, vendored verbatim, Mathlib-only) | kernel |
| Core form (hypothesis `MertensUpper`) | `E3.HU.oneStepUpper_core` | modulo inputs |
| Two-prime bound: distinct dense odd primes `p, q` (`p < ord_p(2)^{10}`), `ord_p 2, ord_q 2 ∣ M`: at most `4 M^K/(pq)` tuples of `[0,M)^K` hit both, for `K ≥ ⌈1/δ⌉` | `E3.HU.card_box_two_hit_le` | modulo `BourgainArbitrary` (Fourier inversion mod `pq`, frequencies split by conductor `p`, `q`, `pq`; orbit sums = subgroup sums over `⟨2⟩ ⊆ (ℤ/m)^×`) |
| One step of the upper recurrence (local deletion with `F` = tests not touching `I(q)`; modulus split `M = m n`, `n` the `I(q)`-part) | `E3.HU.step_count` | modulo `FibreHit` (uses `E3.upper_step`) |
| Deterministic inequality `U(G_z) ≤ ∏_{good}(1-α_q)(U(G_0) + ∑_{old sparse, ord>Y} U(B_p)) + ∑_{good} e_q` | `E3.HU.det_upper` | modulo `BourgainArbitrary`, `FibreHit`, `TouchWeight` |
| Old sparse removal cost `∑ U(B_p) ≤ 2 C_A / Y²` (`ord_p(2)^{10} ≤ p`, `ord_p 2 > Y`) | `E3.HU.sparse_old_le` | modulo `AtomLemma` (at `A = 4`) |
| `U(B_p)` modulo any multiple of `ord_p 2` equals `hitProb`; `U(G)` modulo any multiple equals `headProb` | `E3.HU.probC_hitC_eq_hitProb`, `E3.HU.probC_avoidC_eq_headProb` | kernel |
| Reference product: `V(P_new) ≥ e^{-2(log log z^{10} + B' + 1)}`; `V(P∖Bad) ≤ V(P)(1 + 2∑_{Bad}1/q)` | `E3.HU.Vprod_lower`, `E3.HU.Vprod_sdiff_le` | modulo `Mertens2` / kernel |

Parameters in the proof: `Y = (log z)^B` with `B = max(C₀,0) + 10`; `NewPrimeExclusion` used at `D = 2` (first conjunct only: the reciprocal mass of the bad new primes); `C = 8 max(C_N,0) + 4`; `z₁ = max(exp L₀, z_N)` with an explicit `L₀`. Notes:
- The old sparse tests of order `> Y` are removed before the iteration (this only enlarges the survivor count), so every test deleted when forming `F` is dense and the two-prime bound applies to it; old sparse tests of order `≤ Y` cannot touch `I(q)`.
- Only an upper bound `∑_{p ≤ x} 1/p ≤ log log x + B'` is used from `Mertens2` (`E3.HU.MertensUpper`, derived by `E3.HU.mertens_upper`); it is also proved outright from `Erdos10.mertensReciprocal_proof` (`E3.HU.mertensUpper_proof`). `ErdosE0` is a separate `lean_lib` in `lakefile.toml` (root `ErdosE0.MertensProof`).
- `|I(q)| ≤ log(ord_q 2)/log 2 ≤ 2 log z`; the touching sum uses `TouchWeight` at `X = z^{10}` (dense tests are `< z^{10}`, and `ℓ ∣ ord_p 2 ∣ p - 1`).

## Shared lemmas of Theorem 10.20 and Theorem 10.28

| Statement | Lean name | File | Status |
|---|---|---|---|
| `TouchWeight`: `∑_{p ≤ X, p ≡ 1 (ℓ)} 1/p ≤ C(1 + log log X)/(ℓ − 1)`, `C = 4(1 + log 3)/log 2` (dyadic blocks `p = 1 + kℓ`, `2^j ≤ k < 2^{j+1}`, Brun–Titchmarsh per block, harmonic sum) | `E3.touchWeight : BrunTitchmarsh → TouchWeight` | E3/HeadTouch.lean | modulo Brun–Titchmarsh |
| The shared Montgomery–Vaughan interval form implies the form used here (`x = 0`) | `E3.brunTitchmarsh_of_shared`, `E3.touchWeight_of_shared` | E3/HeadBT.lean | kernel |
| `∑_{ord_p 2 = d} 1/p ≤ (1 + log d)/d` | `E3.recip_ord_eq_le` | E3/HeadNPE1.lean | kernel |
| Rankin (finite): `∑_{s∈S} s^θ ≤ ∏_{ℓ≤Y}(1 − ℓ^θ)^{-1}` for `θ < 0`, `S` `Y`-smooth | `E3.smooth_sum_le`, `E3.rankin_tail` | E3/HeadRankin.lean, E3/HeadNPE2.lean | kernel |
| `NewPrimeExclusion` (bad new primes: reciprocal and hit mass `≤ C(log z)^{-D}` for every `D`) | `E3.newPrimeExclusion : AtomLemma → NewPrimeExclusion` | E3/HeadNPE.lean | modulo atom lemma |
| **10.28** `thm:barriers-MSprime` (complete model), in the stronger form: any set `Q` of odd primes of order above `Z₁` (dense or not), `c U(G) V(Q) ≤ U(G ∩ ⋂_{Q} B_q^c) ≤ C U(G) V(Q)` and `≍ V(P₀ ∪ Q)` | `E3.msPrime_of_headDimOne : HeadDimOne → MSprimeComplete` | E3/MSprime.lean | modulo 10.20 |

## Theorem 10.31 (MS♮) and Theorem 10.32 (NC_K): the pieces

Interface: E3/MSnatPieces.lean (namespace `E3.MS`). Assembly: `E3.MS.msnat_of_pieces : MSnatOfPieces` (E3/MSnatMain.lean; auxiliary files E3/MSnatAux.lean, E3/MSnatNum.lean, E3/MSnatWeighted.lean, E3/MSnatWeight.lean, E3/MSnatAssembly.lean), i.e. `HeadDimOne → PrunedTree → RefExpect → NonIndMass → PowMass → CompleteMoments → MixedTail → HeadBox → MSnatBox`.

| piece | Lean | status |
|---|---|---|
| weights: graph-pruned two-gate β-sieve tree, bracket (2), level (3), `|λ| ≤ 1` | `E3.MS.PT.prunedTree : PrunedTree` (E3/MSnatPb.lean, E3/MSnatPrunedTree.lean) | kernel |
| correction and bad-prime mass; graph and bad mass | `E3.MS.NI.nonIndMass : NonIndMass`, `E3.MS.graphBadMass : GraphBadMass` (E3/MSnatNonInd.lean) | kernel |
| total mass `∑_{S⊆Q} p_S(1+|S|) ≤ (log H)²` | `E3.MS.powMass_proof : PowMass` (E3/MSnatMass.lean) | kernel |
| mixed tail estimate (6), both laws, on cells | `E3.MSP.mixedTail_of_BC : BourgainChangCor45 → MixedTail` (E3/MSPFourier.lean, E3/MSPMixed.lean, E3/MSPMixedMain.lean) | modulo Bourgain–Chang |
| head sandwich, head insertion, box transport | `E3.MS.headBox_of_inputs : BazziRazborov → BGKPrime → BrunTitchmarsh → MixedTail → CompleteMoments → HeadBox` (E3/HeadSandwich*.lean) | modulo Bazzi–Razborov, BGK, Brun–Titchmarsh |
| box part of 10.20 | `E3.headDimOneBoxComparable_of_bazzi` (E3/HeadSandwichFinish.lean) | modulo Bazzi–Razborov |
| complete moments (4), (5), corrections, bad singletons | `E3.MSP.completeMoments_of_inputs : BGKPrime → BourgainArbitrary → AtomLemma → TouchWeight → CompleteMoments`; `E3.MSP.completeMoments_lit : E0.BGK → BourgainArbitrary → PolyBSG → BrunTitchmarsh → CompleteMoments` (E3/MSPFibre.lean, E3/MSPCond.lean, E3/MSPJoint.lean, E3/MSPMeans.lean, E3/MSPAsymp.lean, E3/MSPParts.lean, E3/MSPHead.lean, E3/MSPTouch.lean, E3/MSPFive.lean, E3/MSPMoments.lean) | modulo BGK, Bourgain, atom lemma, Brun–Titchmarsh |
| reference expectations (two gates, graph drop) | `E3.MS.refExpect_of_betaSieveFL : BetaSieveFL → RefExpect` (E3/MSnatRef*.lean), `BetaSieveFL` from `BetaSieveIK` | modulo IK Lemma 6.3 |
| **10.31** MS♮ (box clauses) | **`E3.MS.msnat_lit : BazziRazborov → E0.BGK → BourgainArbitrary → BourgainChangTwoPrime → PolyBSG → BrunTitchmarsh → BourgainChangCor45 → BetaSieveIK → MSnatBox`** (E3/MSnatFinal.lean) | **Lean, modulo published inputs only** |
| **10.32** NC_K | **`E3.MS.nck_lit : … → RudnevPointPlane → BetaSieveIK → NCK`** (E3/MSnatFinal.lean) | **Lean, modulo published inputs only** |

Assembly constants: `c = c_h/2`, `C' = 2C_h` from Theorem 10.20 (uniform in `K` by conditioning on extra coordinates, `E3.MS.headDimOne_uniform`); `η₀ = min(η_R, a/(8b), 1/8, c_h/(32C_h(2C_h+1)))`; `ω` from `RefExpect`; tail error `L₀ = r + 2`; `Π ≥ e^{-(B+|C|+3)}/log H` (`E3.MS.Vprod_lower_H`).

## Theorems S′ and S″ (E3/SprimeAux.lean, E3/SprimeCore.lean, E3/Sprime.lean)

- `E3.SprimeCore` (single box parameter `N`): heads of order `≤ Z` with `(log N)² ≤ Z ≤ exp((log N)^δ)`, `δ < 1/3`; tails of order `≥ N^η`; sparse primes `ord_q(2)^{10} ≤ q` anywhere; `∏ q ≤ 2^{AN}`. Conclusion: at least `(η/2) c₀/log(3Z) · N^K` survivors in `[0,N)^K`. Proof `E3.sprimeCore : HeadDimOneBoxComparable → HeadBox → AtomLemma → BourgainChangCor45 → SprimeCore`: the NC_K skeleton (`nck_main`, `nck_tail`) with the trivial weight; head lower bound in the box from the box part of 10.20; Lemma T is `HeadBox` with `S = ∅` (tails `p ≤ A₁N`, Bonferroni of odd depth `r(η)`); sparse primes, tails in `(A₁N, N⁴]` (Bourgain–Chang, period-reduced) and `p > N⁴` (atom lemma for `ord < N`, the trivial count `≤ N^{K-1}` for `ord ≥ N`, `E3.sprime_cost_R3`) removed absolutely.
- `E3.TheoremSprime c'` and `E3.TheoremSdouble c'` are the paper's statements with `E = H − 3 − ⌈log₂K⌉` (`E3.boxLenE`) and `δ₀ = c₀/log(3Z₁)`, `c₀ > 0` depending only on `K`. The paper writes `δ₀ = c_K/log(3Z₁)` with `c_K` from Theorem 10.20; here `c₀ = c_K·e^{-(B+|C|+3)}/3` absorbs the Mertens constant from `V(P₀) ≫ 1/log Z₁`. S″ is proved with `η/2` (stronger than the stated `0.45η`).
- Transport to `E`: `E3.sprime_scales`, `E3.sprime_E_of_core` (apply the core at `N = E`, `A' = 2A`, `δ = (c' + 1/3)/2`).

## Theorem S in the v26 range (E3/MainSGen.lean, E3/TheoremS26.lean)

`E3.TheoremS26` is the v26 statement: every `c ∈ (0,1)`, bound `c_K H^K/(2 log 3Q)` with `c_K > 0` depending only on `K`. `E3.thmS26 : HeadDimOne → AtomLemma → BourgainChangCor45 → TheoremS26` reruns the proof of `thmS` with the deterministic form generalized to any head proportion `ρ` (`E3.thmS_main_gen`) and `ρ = c_K/log(3Q)` from Theorem 10.20 plus `V(P_h) ≥ e^{-(B+|C|+3)}/(3 log max(4,Q)) ≥ e^{-(B+|C|+3)}/(6 log 3Q)` (`E3.heads_Vprod_ge`); `c_K = c_{10.20}(K)·e^{-(B+|C|+3)}/6`, `ε' = 1/20`. The range condition `c < 1` enters through `(log H)^{1-c} ≥ max(10, 10E/c_K)`.

## Theorem S‴ (periodic middles) (E3/StripleInterface.lean, E3/StripleAux.lean, E3/StripleCore.lean, E3/Striple.lean, E3/StripleFinal.lean)

`E3.S3.TheoremStriple c'` is the paper's statement: middle primes have orders in `(Z₁, H^η)` dividing one `P_mid ≤ H^{1-ε}`; at least `c E^K/log H` survivors in `[0,E)^K`, `E = H − 3 − ⌈log₂K⌉`, `c = c(η,K) > 0`. In Lean `K` is chosen after `c'` as well (`∀ c' η ε, ∃ K`).

| piece | Lean | status |
|---|---|---|
| (1) head and periodic middle in the box: `|box(1_G 1_Mid) − U(G ∩ Mid)| ≤ (log N)^{-3}`, mixed counts over `N_J` | `E3.S3.headMidBox_of_inputs : BazziRazborov → MidTail → HeadMidBox` (E3/StripleHead.lean, E3/StripleHeadFinite.lean) | modulo Bazzi–Razborov |
| (2) Lemma T on cells modulo `lcm(m_j, P_mid)` (tails of relative order `≥ N^{η/2}`) | `E3.MSP.midTail_of_BC : BourgainChangCor45 → MidTail` (E3/S3MidTail.lean) | modulo Bourgain–Chang Cor 4.5 |
| (3) near-middle tails (relative order `< N^{η/2}`): reciprocal mass `≤ N^{-η/8}` | `E3.S3.NM.nearMidMass : NearMidMass` (E3/S3NearMid.lean) | kernel (no inputs) |
| assembly, single box parameter `N` | `E3.S3.stripleCore : HeadMidBox → NearMidMass → HeadDimOne → AtomLemma → BourgainChangCor45 → RudnevPointPlane → StripleCore` | modulo the listed |
| transport to `E` | `E3.S3.thmStriple_of_core` (core at `N = E`, `A' = 2A`, `ε' = ε/2`, head exponent `(c' + 1/3)/2`) | kernel |
| **S‴** | **`E3.S3.thmStriple_lit`** | **Lean, modulo published inputs only** |

Proof as formalized: the NC_K skeleton (`nck_main`, `nck_tail`) with the middle avoidance as the exact weight `midW M = ∑_{S⊆M} (−1)^{|S|} x_S` (`E3.S3.midW_eval`); head and middle lower bound from (1) and Theorem 10.20 for `P₀ ∪ M` (`V(P₀ ∪ M) ≥ e^{-(B+|C|+3)}/(3η log N)`); near-middle tails removed absolutely (one-prime Bourgain–Chang at `δ = η/2`, `K ε₁ ≥ 3`, `E3.S3.nearmid_cost`); primes above `A₁N` as in NC_K. `c = c₂/2`, `c₂ = 0.8 (c_{10.20}/2) e^{-(B+|C|+3)}/3`.

Note on step (5) of the paper's proof ("the primes above `A₁H` are treated as in Theorem S′"): in S′ the primes `q > H³` with `ord_q(2) ≥ H` are removed by the trivial bound `1/E` each, a total `O(A/log H)`, which S′ absorbs because its main term is `≫ (log H)^{-c'}`. In S‴ the main term is `c(η,K)/log H` with `c` independent of `A`, so that bound does not suffice. As formalized, these primes (`q > N⁴`, `ord_q(2) ≥ N`) are removed as in NC_K with Rudnev's point–plane bound (`E3.nck_cost_R3`), and S‴ depends on Rudnev.

## Theorem R (rough remainders, paper v61 Theorem 9.16 `thm:cong-rough`)

`E3.R.TheoremR` (E3/RInterface.lean): there are a fixed `K` and `c > 0` such that every large odd `n` is `m + ∑_{i≤K} 2^{a_i}` with `a_i ≥ 1`, `2∑ 2^{a_i} ≤ n`, and `m` free of prime factors up to `(log n)^c`.

Proof architecture (the refereed write-up of the sketch): `E = ⌊log₂(n/(4K))⌋`, `Y = ⌊log E/4⌋`, `M = lcm(1..Y)`, `J = ⌊E/M⌋`, `z = E^c`, exponents `a_i = β_i + 1 + M j_i` with `β ~ ν` (head law) and `j` uniform on `[0,J)^K`.

| piece | Lean | status |
|---|---|---|
| head law `ν` (`ν(G) ≥ 1/2`, density `≤ (2/ρ_Q) θ_Q(g)`) | `E3.R.headLawR_of : BGK → BourgainChangTwoPrime → PolyBSG → HeadLawR` (E3/RHeadLaw.lean; E0's `Erdos10.E0.Avoid.headLaw`, ErdosE0/HeadLaw*.lean) | published inputs |
| tail sieve | `E3.R.tailSieve_of : BourgainArbitrary → BetaSieveFL → TRMassR → TailSieveR` (E3/TR*.lean); `trMass_of : TRNSR → TRAuxR → TRMassR`, `trAux : TRAuxR` | published inputs (`TRNSR` is `E3.R.trNS`, E3/TRNSR*.lean, kernel) |
| conditional upper sieve on `p ∣ m` | `E3.R.condUpper_of : BourgainArbitrary → BetaSieveFL → TRMassR → CondUpperR` (E3/TRUpper.lean) | published inputs |
| averaged one-prime bound (density + atom lemma) | `E3.R.ubAtomR_of_inputs : BGK → PolyBSG → UBAtomR` (E3/RoughUnion*.lean) | published inputs |
| mass of `P ∖ P'_p` | `E3.R.compMassR_of_BT : BrunTitchmarsh → CompMassR` | published inputs |
| U2–U6 | `E3.R.uRestR_of_BT : BrunTitchmarsh → URestR` | published inputs |
| U1 (Dickman mass; dimension-2 upper sieve, Rankin) | `E3.R.U1.u1Mass_of : SieveNBound → U1MassR` (E3/RU1*.lean: canonical decomposition, Rankin merge, `ℓ*`-sum); `E3.R.sieveN_of_gen : BetaSieveFLGen → SieveNBound` (with `BetaSieveFLGen` from `BetaSieveIK`) (E3/RSieveN.lean: upper β-sieve of dimension 2, `β = 19`, level `X^{1/2}`, sifting range `min(w, X^{1/38})`; pointwise bracket `E3.R.upper_gated`, E3/RSieveGen.lean) | IK Lemma 6.3 |
| assembly | `E3.R.theoremR_of : HeadLawR → TailSieveR → CondUpperR → UBAtomR → CompMassR → URestR → U1MassR → TheoremR` (E3/RAssembly.lean) | kernel |
| **9.16 Theorem R** | **`E3.R.theoremR_lit' : BGK → BourgainChangTwoPrime → PolyBSG → BrunTitchmarsh → BourgainArbitrary → BetaSieveIK → TheoremR`** (E3/RLitGen.lean) | **Lean, modulo published inputs only** |

Superseded: `E3.R.SieveUpperHR` (E3/RU1Sieve.lean) and `E3.R.theoremR_lit` (E3/RLit.lean, via `E3.R.U1.u1Mass_of_HR`). `SieveUpperHR` assumed the dimension condition only on intervals ending at `z`, so it is not a faithful statement of Halberstam–Richert Theorem 2.2 (whose `Ω₂(κ)` is on all intervals), and the reduction to IK Lemma 6.3 claimed in its first docstring does not go through under that form. `theoremR_lit'` replaces it: the U1 sieve bound is proved in Lean from IK Lemma 6.3 (`sieveN_of_gen`), with the interval dimension condition derived from Mertens.

Correction (input audit): earlier versions stated the fundamental lemma with the additive dimension condition `(log z/log w)^κ(1 + K/log w)` (the hypothesis of IK's main β-sieve theorem) together with the error `e^{9κ+1−s}K^{10}` of IK Lemma 6.3, whose `K` is the multiplicative constant of (6.34). That pairing is stronger than IK Lemma 6.3. The input is now `E3.MS.BetaSieveIK`, IK Lemma 6.3 verbatim; the additive forms used at the call sites are derived from it with `K′ = 1 + K/log 2`, which changes only constants (every use takes `s → ∞`).

## Proposition 10.11 (`prop:barriers-conic`, conic families) (E3/Conic.lean)

`P = n − 2^α X² − 2^β XY − 2^γ Y²` is `E3.Conic.conicPoly n α β γ ∈ K[X, Y] = MvPolynomial (Fin 2) K`; "reducible" is `¬ Irreducible`. Over `ℂ` (any `n ≠ 0`): reducible iff `α + γ = 2β − 2`, and then `P = n − 2^α(X + 2^{β−1−α}Y)²`. Over `ℚ` for odd `n`: reducible iff moreover `α` is even and `n` is a perfect square. The "if" directions give the factorization `(c − dL)(c + dL)` with `c² = n`, `d² = 2^α` (factors are nonunits because they are nonconstant). The "only if" direction (`relations_of_reducible`): a factorization into nonunits has two factors of total degree one (`totalDegree_mul_of_isDomain`); writing them as `a₀ + a₁X + a₂Y`, `b₀ + b₁X + b₂Y` and evaluating at six points gives `a₁b₂ = a₂b₁` and `2^{2β} = 4·2^{α+γ}`, hence `α + γ = 2β − 2`, and `n = 2^α(a₀/a₁)²`; over `ℚ` the 2-adic valuation of `n = 2^α q²` (with `n` odd) forces `α` even, and then `n` is a rational, hence integral, square. The "if" direction over `ℂ`/`ℚ` as a polynomial identity is also E7's `E7.Conic.conic_identity`.

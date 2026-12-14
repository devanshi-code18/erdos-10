# Erdős #10, Lean cluster E0: Section 9 chain (Lemmas 9.1–9.3, Theorem 9.4, survival bound (5))

Pin: Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. No `sorry`, no new axioms.
Axiom report: `axioms.txt` (from `lake env lean Axioms.lean`); every theorem below prints
`[propext, Classical.choice, Quot.sound]`. No native_decide.

Named literature inputs (`Prop`s in `ErdosE0/Defs.lean`, passed as hypotheses):
- `BGK`: Bourgain–Glibichuk–Konyagin 2006, Theorem 1 (`|∑_{x∈H} e(tx/p)| ≤ C|H|p^{-η}` for `|H| ≥ p^ε`, `t ≠ 0`).
- `BourgainChangTwoPrime`: Bourgain–Chang, Theorem 2.1, specialized to moduli `N = pp'` with both
  primes `≥ N^κ` and both projections of `H` of size `≥ N^γ` (the paper's "balanced case").
  To be checked against the source.
- `PolyBSG`: polynomial Balog–Szemerédi–Gowers in the symmetric form the paper uses in Step 2 of
  Lemma 9.1 (`E(U) ≥ |U|³/K'` ⇒ `B ⊆ U` with `|U| ≤ C K'^C |B|`, `|B − B| ≤ C K'^C |B|`); follows
  from Tao–Vu Thm 2.29 plus the Ruzsa triangle inequality (Mathlib has Ruzsa's triangle inequality,
  covering lemma and Plünnecke–Ruzsa, which the proof uses directly).
- `Erdos10.E1.MertensReciprocal` (vendored verbatim from cluster E1, `ErdosE0/Vendor/E1Mertens.lean`):
  `|∑_{p ≤ x} 1/p − log log x| ≤ C`. **Now proved** from Mathlib: `Erdos10.mertensReciprocal_proof`
  in `ErdosE0/MertensProof.lean` (imports only Mathlib; statement is E1's verbatim; kernel axioms
  only). Route: Legendre (`Nat.factorization_factorial`, `factorization_factorial_le_div_pred`),
  Chebyshev `θ(x) ≤ x log 4` (Mathlib), `n log n − n ≤ log n! ≤ n log n` give
  `|∑_{p≤n} log p/p − log n| ≤ 9`; discrete summation by parts with weights `1/log n` gives the
  second theorem. `Erdos10.E0.mertensReciprocal` discharges the hypothesis everywhere.
- `Erdos10.BrunTitchmarsh` (`ErdosE0/BrunTitchmarsh.lean`, standalone so other clusters can vendor it
  verbatim): Montgomery–Vaughan 1973, Theorem 2: for `q ≥ 1`, `gcd(a,q) = 1`, `x ≥ 0`, `y > q`, the
  number of primes `p ≡ a (mod q)` in `(x, x+y]` is at most `2y/(φ(q) log(y/q))`. Used only for (5).

| Paper | Lean name | File | Status |
|---|---|---|---|
| Lemma 9.2 (`lem:cong-oneorder`) | `Erdos10.E0.one_order_sum` (all primes of order d), `sum_inv_le_of_ordTwo_eq` (any finite set of them) | ErdosE0/OneOrder.lean | kernel |
| Lemma 9.3 (`lem:cong-twoprime`) | `Erdos10.E0.two_prime` | ErdosE0/TwoPrime.lean | modulo inputs: BGK, BourgainChangTwoPrime |
| Lemma 9.1 (`lem:atom`), statement | `Erdos10.E0.AtomLemma` / `AtomBound A` | ErdosE0/AtomDense.lean | statement |
| Lemma 9.1, reduction by Hölder | `Erdos10.E0.prob_le_moment` | ErdosE0/Fourier.lean | kernel |
| Lemma 9.1, dense case `p < d^{2A+2}` | `Erdos10.E0.atom_dense` | ErdosE0/AtomDense.lean | modulo inputs: BGK |
| Lemma 9.1, sparse case (flattening, Steps 1–6) | `Erdos10.E0.flattening`, `sparse_moment` | ErdosE0/AtomSparse.lean (+ SumProduct, L2, Flatten1, Flatten3, FlattenCore) | modulo inputs: PolyBSG |
| **Lemma 9.1** (`lem:atom`), full | `Erdos10.E0.atom_lemma : BGK → PolyBSG → AtomLemma` | ErdosE0/AtomSparse.lean | modulo inputs: BGK, PolyBSG |
| **Theorem 9.4** (`thm:uniform`), incl. distinct exponents | `Erdos10.E0.Avoid.uniform_avoidance : BGK → BourgainChangTwoPrime → PolyBSG → MertensReciprocal → ∃ K, Even K ∧ ∀ P r, (odd primes) → ∃ a : Fin K → ℕ, injective, positive, ∀ p ∈ P, ¬ ∑ 2^{a_i} ≡ r_p [MOD p]` | ErdosE0/Uniform.lean | modulo inputs: BGK, BC, PolyBSG, Mertens |
| 9.4 layered distortion framework (product law, marginals, density domination, distortion kernel, leak ≤ Eα²/(δ(1−δ))) | `Erdos10.E0.Distort.*` (`Enu_le_dom`, `Enu_bad_le`, `layerKernel_*`) | ErdosE0/Distort.lean | kernel |
| 9.4 Step 1 (mixing on `F_D`, `|G₀|/|S₀| ≥ ρ/2`) | `mixing_block0`, `G0_large` | ErdosE0/Step1Mix.lean, Step1.lean | modulo atom bound |
| (9.1) `ρ_Q ≫ (log Q)^{-4}` | `Erdos10.E0.rho_bound` | ErdosE0/Numerics.lean | modulo Mertens |
| 9.4 Step 3 / Step 4 (`E f_p ≤ B/p`, `f_p ≤ 1/p + C₄q^{-4}`, `E f_p f_p' ≤ B/(pp')`) | `dense_single`, `fP_le`, `dense_pair`, `U_pair` | ErdosE0/Pairs.lean, PairProb.lean, LayerLeak.lean | modulo BGK, BC, atom bound |
| 9.4 Step 5 (`W_q ≪ (log q)^{17}/q`, layer and sparse leak totals) | `W_bound`, `layer_leak`, `layer_total`, `sparse_leak`, `sparse_total` | ErdosE0/Numerics.lean, LayerLeak.lean, Totals.lean | modulo Mertens |
| **Survival bound (5)** (= (9.3), `eq:cong-survival`, Step 1 of Thm 9.13), together with Thm 9.4 for the same `K` | `Erdos10.E0.Avoid.uniform_avoidance_survival : BGK → BC → PolyBSG → Mertens → BrunTitchmarsh → ∃ K, Even K ∧ (Thm 9.4) ∧ ∃ C₀ ≥ 0, ∀ Z ≥ 3, ∀ P r, (odd primes, d(p) ≤ Z) → (log 3Z)^{-C₀} ≤ #{a : Fin K → Fin L : ∀ p ∈ P, ¬ ∑ 2^{a_k} ≡ r_p [MOD p]} / L^K`, `L = P.lcm ordTwo` | ErdosE0/Final.lean | modulo inputs: BGK, BC, PolyBSG, Mertens, Brun–Titchmarsh |
| (5) Step: relative entropy, chain rule, `blockEnt ≤ log max κ`, two-outcome inequality `U(G) ≥ ν(G) e^{-(D+1)/ν(G)}` | `ent_eq_sum`, `blockEnt_le`, `two_outcome` | ErdosE0/Entropy.lean | kernel |
| (5) Step: `D(ν‖U) ≤ log c₀ + 2c₀B₁ ∑_{dense} θ(d(p))/p`; `ν(G) ≥ 1 − leaks` | `ent_bound`, `core_nuG` | ErdosE0/Survival.lean, Core.lean | modulo BGK |
| (5) Step: `∑_{p≤x, p≡1 (a)} 1/p ≪ (1 + log log x)/φ(a)`; `∑_{p ≤ x} θ(p−1)/p ≪ 1 + log log x` | `bt_reciprocal`, `theta_sum_bound` | ErdosE0/SurvivalBT.lean | modulo Brun–Titchmarsh |
| Mertens' second theorem (E1's `MertensReciprocal`) | `Erdos10.mertensReciprocal_proof` | ErdosE0/MertensProof.lean | kernel |
| Mertens' second theorem with constant and decaying error, E3's `Mertens2` verbatim: `∃ B C, ∀ x ≥ 2, |∑_{p≤x} 1/p − log log x − B| ≤ C/log x` | `Erdos10.mertens2_proof` | ErdosE0/Mertens2Proof.lean (Mathlib-only) | kernel |
| **Thm 9.4 + (5), Mertens discharged** | `Erdos10.E0.uniform_avoidance_survival' : BGK → BC → PolyBSG → BrunTitchmarsh → …`, `uniform_avoidance' : BGK → BC → PolyBSG → …` | ErdosE0/Discharge.lean | modulo inputs: BGK, BC, PolyBSG (+ Brun–Titchmarsh for (5)) |
| (5) Step: the block law is the uniform law on exponent residues mod `L` (CRT for the blocks) | `sum_map_eq_top`, `EU_transfer` | ErdosE0/Transfer.lean | kernel |

Faithfulness notes:
- Lemma 9.2: the paper sums over all primes with `d(p) = d`; Lean states it for the finite set
  `{p ∣ 2^d − 1 : d(p) = d}` (all such primes lie there, `ordTwo_eq_mem`) and for every finite set of
  such primes.
- Lemma 9.3: stated for any distinct primes (the paper says odd primes; the proof does not use it).
  `|μ̂_H(t)| ≪ N^{-η}` is `‖∑_{h∈H} e(t₁h₁/p + t₂h₂/p')‖ ≤ C |H| N^{-η}`.
- Lemma 9.1: `Pr(X_1+⋯+X_K = c)` is `cnt H x c / |H|^K`, `cnt` the number of `h ∈ H^K` with
  `∑ x_i h_i = c`. "All constants are effective" is not formalized (Lean gives existence). The
  formal statement `AtomBound A` is for odd primes, `d ≥ 2`, even `K ≥ K_A`, as in the paper.
- Lemma 9.1 proof follows the paper's steps: Hölder reduction (`prob_le_moment`), dense case from
  BGK, sparse case: Parseval (`l2sq_selfConv`), truncation (`step1`), energy + BSG (`step2`,
  `flatten_contra`), dilates (`step3`), closure under field operations (`good_add`, `good_sub`,
  `good_mul`, `good_inv`), scalar growth (`growth`, `iterate_growth`), collision count
  (`exists_large_dilate`), doubling iteration (`sparse_moment`). Constants: one round of Step 5
  raises the level `M` to `M^1372` (the paper says "a fixed polynomial"); no step needed a change.
- Theorem 9.4 sample space: the exponent residues live in `ZMod M`, `M = lcm_{p ∈ P ∪ F_D} d(p)`
  (Step 1's fixed set `F_D` is added to the sampling modulus, the paper's "one may enlarge the
  sampling modulus"), split into one block per prime `q > Q` dividing `M` (increasing) and one
  block for all `q ≤ Q`; block `j` is `I_j = {x : m_j x = 0}`, `m_j` the `q_j`-part (resp. `Q`-smooth
  part) of `M`. The exponent is the sum of the block values; `2^a` is a homomorphism `ZMod M → ⟨2⟩`.
- Theorem 9.4 proof follows the paper's Steps 1–5. Quantitative choices that differ (all harmless):
  `ρ_Q ≫ (log Q)^{-4}` instead of `(log Q)^{-2}` (Mertens upper half only), `W_q ≪ (log q)^{17}/q`
  instead of `(log q)^3/q`; layers' leak totals `≪ (log Q)^4 Q^{-1/2}`. The diagonal term `p = p'`
  uses `θ(d)` once and `c₀ = |S₀|/|G₀|` appears once per pair, as in the paper.
- Theorem 9.4: residues `r_p` are arbitrary naturals (`r : ℕ → ℕ`); exponents `a_i = a_i' + (i+1)M`
  are distinct and positive, which also gives the paper's remark on distinct exponents.
- No errors were found in Section 9's proofs so far.
- Survival bound (5): `U` is the uniform law on `(ℤ/L)^K`, `L = lcm_{p∈P} d(p)` (the paper's "independent
  uniform law on all prime-power coordinates of K exponent residues"); `K` and `C₀` are those of
  Theorem 9.4's proof, uniform in `Z`, `P`, `r`. The proof follows Step 1 of Thm 9.13: `ν(G) ≥ 1/2`,
  chain rule with per-block entropy `≤ log(1/(1 − min(α_q, δ_q))) ≤ 2α_q` and `≤ log c₀` at block 0,
  marginal domination, `θ(d(p)) ≤ θ(p−1)` and `p ≤ Z^{10}` for dense `p`, `θ = ∑_{a|·} g(a)`,
  Brun–Titchmarsh by dyadic blocks (instead of partial summation; the range `p ≤ 2a` gives `≤ 1/a`),
  `∏_{q>Q}(1 + g(q)/(q−1)) ≤ e^{16}`, then the two-outcome inequality. The two-outcome inequality is
  proved in the form `U(G) ≥ ν(G) exp(−(D+1)/ν(G))` (Jensen + `ν log(U/ν) ≤ U − ν` off `G`), which is
  the paper's `D ≥ ν(G) log(1/U(G)) − log 2` up to the constant. No errors found.
- `Mertens2Proof.lean` (Mathlib-only): from Mertens' first theorem `|∑_{p≤n} log p/p − log n| ≤ 9`,
  summation by parts with weights `1/log n` gives `∑_{p≤N} 1/p = log log N + (1 − log log 2 − ∑_{n<N} d_n
  + ∑_{n<N} e_n) + R_N/log N` with `0 ≤ d_n ≤ 1/(n² log² 2)`, `|e_n| ≤ 9(1/log n − 1/log(n+1))`,
  `|R_N| ≤ 9`. Both series converge absolutely (`Summable`), with tails `≤ 2/(log² 2 · log N)` and
  `≤ 9/log N`; `B = 1 − log log 2 − ∑ d + ∑ e`, `C = 2(19 + 2/log² 2)`.

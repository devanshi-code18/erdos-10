# Cluster E2 (finite and barrier results): Lean theorem index

Pin: Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. `bash reproduce.sh` builds and
prints the audit (`axioms.txt`). No `sorry`, no new axioms. Every finite check is a kernel `decide`
except one: `Heads.heads_16_min` (10.7 at `Λ = 16`, `2.7·10⁸` elementary checks) uses `native_decide`, whose
auxiliary axiom appears only under `heads_16` in `axioms.txt` (whitelisted in `reproduce.sh`).
"kernel" below = axioms `[propext, Classical.choice, Quot.sound]` (or a subset).

Paper: v22 (14 Dec 2026), labels and numbers as in E0's inventory (artifact [internal]).

## New formalizations

| # | Paper label | Lean name | File | Status |
|---|---|---|---|---|
| 10.24 (i) | `prop:barriers-correlation` (i) | `Erdos10.E2.FKG.harris_fkg_fails` (+ `order_23`, `order_89`, `mersenne_11`, `pow_period`) | `E2/FKG.lean` | kernel |
| 10.24 (ii) | `prop:barriers-correlation` (ii), integer laws | `Erdos10.E2.Barrier.bounded_order_barrier` (+ `law_two`, `joint_prob`, `barrier_of_cert`) | `E2/Barrier.lean` | kernel |
| 10.23 | `prop:barriers-O1` | `Erdos10.E2.O1.prop_O1`, `fourier_moment_lower`, `route_fails`, `prob_zero_or_ge` (+ `sum_norm_pow_eq`, `energy_ge`, `descFactorial_ge`) | `E2/O1.lean` | kernel |
| 10.22 | `thm:barriers-blocks` (inequality and its two consequences) | `Erdos10.E2.Blocks.blocks_inequality`, `forces_far_from_uniform`, `converse` (+ `digit_periodic`, `val_block_approx`, `sum_ee_val`) | `E2/Blocks.lean` | kernel; counting bound and Bernoulli sharpness NOT formalized |
| 10.22 | counting bound for `e = 2^T − 1` and its sharpness | `Erdos10.E2.BlocksCount.count_bound` (for `0 < η < 1/3`, `δ > 0`, eventually `#{k mod e : |S| ≥ T^{1−η}} ≤ 2^T exp(−T^{1−2η−δ})`), explicit form `count_S`, both from `BHC`, which is proved: `bhc_proof` (Bretagnolle–Huber–Carol from Mathlib's Hoeffding inequality and Hoeffding's lemma, union over the `2^K` sets of over-represented values); `Erdos10.E2.Bernoulli.bernoulli_sharp` (for `0 < η ≤ 1/3`, eventually `#{k mod e : |S| ≥ T^{1−η}/8} ≥ 2^T exp(−14 T^{1−2η})`, any `T`, so also when `e` is prime) | `E2/BlocksCount.lean` … `E2/BlocksCountFinal.lean`, `E2/BHCProof.lean`, `E2/Bernoulli1.lean` … `E2/Bernoulli5.lean` | kernel, unconditional |
| 3.6 | `prop:equiv-ap` | `Erdos10.E2.Legacy.progressions` (Dirichlet premise discharged: `dirichlet_statement` from Mathlib `Nat.forall_exists_prime_gt_and_eq_mod`) | `E2/Legacy36.lean` | kernel |
| 1.1 | `lem:weight` | `Erdos10.E2.Weight.lem_weight` (+ `wt_add_le`, `exists_shift`) | `E2/Weight.lean` | kernel |
| 5.1 | `lem:comp-reduction` | `Erdos10.E2.Weight.odd_reduction`, `even_reduction`, `four_powers_iff`, `five_powers_needs` | `E2/Weight.lean` | kernel |
| 3.8 | `thm:equiv-comparable` | `Erdos10.E2.Equiv.comparable`, `comparable_iff` (+ `zero_window`, `choose_a`) | `E2/Equiv.lean` | kernel |
| 3.9 (ii) | `prop:equiv-local` (ii) | `Erdos10.E2.Equiv.local_pattern` (+ `fails_after_sub` = `lem:equiv-sub` in `wt` form) | `E2/Equiv.lean` | kernel |
| 3.9 (i) | `prop:equiv-local` (i) | `Erdos10.E2.Local.separated`, `separated_count`, `m_lower` (+ `digit_step`, `W_le`, `wtSet_card`) | `E2/Local.lean` | kernel |
| 9.15 | `prop:cong-crt` | `Erdos10.E2.CRT.crt_block`, `size_bounds`, `free_of_small_order` | `E2/CRT.lean` | kernel |
| 10.29 | `prop:barriers-l1level` | `Erdos10.E2.Elementary.l1_level` (+ `harmonic_tail`) | `E2/Elementary.lean` | kernel |
| 10.31 | `lem:barriers-mersenne` | `Erdos10.E2.Elementary.mersenne_subgroup` (+ `order_two_mersenne`) | `E2/Elementary.lean` | kernel |
| 10.35 | `lem:barriers-borrow` | `Erdos10.E2.Borrow.bit_r`, `wt_sub`, `cyl_injective`, `card_cyl`, `cyl_bijective`, `cyl_count`, `cyl_count_sharp` (+ `invariant`, `bit_identity`) | `E2/Borrow.lean` | kernel |
| 10.24 (ii) | real relaxation, necessity | `Erdos10.E2.RealThreshold.necessity_odd`, `necessity_even` (+ `no_open`, `no_boundary`, certificates `K0`–`K6`) | `E2/RealThreshold.lean` | kernel; all `k ≤ 14` |
| 10.24 (ii) | real relaxation, sufficiency, all `k ≤ 14` | `Erdos10.E2.Quadrature.real_threshold` (iff, every `1 ≤ k ≤ 14`), `threshold_odd`, `threshold_even`, `suff_odd` (Gauss), `suff_even` (Gauss–Radau); general tools `exists_orth`, `roots_orth`, `gauss`, `root_ge`, `root_gt` (Gauss quadrature for a positive definite functional), `Lp`, `Lp_FF`, `Lp_pd` (Poisson functional), `G_table`, `L1_nonneg`, `L1_pos` (kernel basis); explicit `k ≤ 4` atoms: `RealThreshold.suff_one`–`suff_four` | `E2/Quadrature.lean`, `E2/PoissonL.lean`, `E2/Kernels.lean`, `E2/Sufficiency.lean`, `E2/RealThreshold.lean` | kernel |
| 10.24 (ii) | adjoining independent events | `Erdos10.E2.Adjoin.adjoin`, `barrier_adjoined`, `marginals` | `E2/Adjoin.lean` | kernel |
| 10.17 | `prop:barriers-adversarial` | `Erdos10.E2.Adversarial.adversarial_30_1`, `_30_2`, `_60_1`, `_60_2`, `shares` | `E2/Adversarial.lean` | kernel (`decide +kernel`, ~2.5 min) |
| 10.7 | `cor:barriers-heads`, `Λ = 16` | `Erdos10.E2.Heads.heads_16`, `head_primes_16`, `heads_16_attained` | `E2/Heads.lean` | lower bound: **native_decide** (`heads_16_min`, 65535 residue classes × 4096 triples); attainment and head primes kernel; `Λ ≥ 48`: next row |
| 10.7 | `cor:barriers-heads`, `Λ = 48, 60, 64, 72, 80, 96` (exact minima `30946/110592`, `56428/216000`, `106200/262144`, `94946/373248`, `172694/512000`, `244270/884736`) | `Erdos10.E6.Heads.heads_48`, `heads_60`, `heads_64`, `heads_72`, `heads_80`, `heads_96`, `head_primes_*` | `heads/HeadsCore.lean` (compiled core), `E2/HeadsBB.lean` (soundness), `E2/HeadsBig.lean`, `E2/Heads72.lean`, `E2/Heads80.lean`, `E2/Heads96.lean` | branch and bound `HeadsCore.check` (union-bound closure, splitting prime by prime), proved sound in the kernel (`check_sound`, `count_eq`; large primes relabelled by verified ranks, `transfer`); the runs `cert_*`, `verify_*`, `attained_*` are **native_decide** on the precompiled module; head primes kernel; tail clause and "no budget-five construction" for every `Λ` (modulo `ShparlinskiL3`): E7 tree, `E7.Tail.heads<Λ>_tail`, `E7.Budget.no_budget_five_<Λ>` |
| 5.8 | `thm:comp-sparse`, rigorous clauses | `Erdos10.E2.Sparse.mersenne_iff`, `two_ones_iff` (+ `SparseCheck.check_0`–`check_11`, `not_prime_of_fermat3`, `mersenne_*`, `fermat_5`–`fermat_12`) | `E2/Sparse.lean`, `E2/SparseCheck.lean` | kernel (`decide +kernel` ≈ 13 min; Lucas–Lehmer via Mathlib's kernel-reducible `norm_num`); BPSW clauses NOT done |
| 5.8 | `thm:comp-sparse`, BPSW witnesses and the `z(L)`, `w(L)` distribution (`3 ≤ L ≤ 6000`) | `Erdos10.E2.BPSW.sparse58` (per length: an `L`-bit `bpsw` probable prime with exactly `z_L` zeros, resp. `w_L` ones, and every `L`-bit number with fewer zeros, resp. ones, is not prime; `z_L = 0/1/2` for `19/5200/779` lengths, `w_L = 2/3/4` for `4/5173/821`), `sparse_witnesses` (`≤ 2` zeros and `≤ 4` ones at every length); `bpsw` (strong base-2 Miller–Rabin + strong Lucas, Selfridge A), `comp_sound`, `struct_zeros`, `struct_ones`, `wt_zNum`, `wt_wNum`, `zbound`, `wbound` | `E2/BPSW.lean`, `E2/SparseData.lean`, `E2/BPSWWit.lean`, `E2/SparseMin.lean`, `E2/SparseRescan.lean`, `E2/SparseFinal.lean`, `E2/S58/*.lean` (generated by `scripts/s58/`) | witnesses: kernel (`decide +kernel`, 24 chunks); minimality rescans: **native_decide** (`rz0`–`rz8`, `rw0`–`rw8`, 18 chunks, about 4.9 M candidates, 277 k Fermat tests on up to 6000-bit numbers; kernel reduction estimated at 70 h); `bpsw n = true` is a probable-prime predicate, not a primality proof |
| 6.16 (i) | `prop:growing-charlimits` (i), the reduction (paper v87, §6) | `Erdos10.E2.WG.reduction`: assume `GRHchar2`, the named input, copied verbatim from E5 `E5.Cyl.GRHchar2` and discharged by the dyadic bridge in `lean/dyadic-grh`. Let `0 ≤ β < 1/2` and suppose that for every `η > 0`, every large `K` and every `n` there is a probability `μ` on `ZMod (2^K)` supported on the ball (unit residues with `wt((n−x) mod 2^K) ≤ βK`) with `Σ_χ |μ̂(χ)| ≤ 2^{K(γ+η)}`. Then for every `ε > 0` and all large `n` there is a prime `p ≤ n` with `wt(n−p) ≤ (c(β,γ)+ε) log₂ n`, `c(β,γ) = 1/2 − (1/2−β)/(2max(γ,1/2))`. The proof takes `2^K = n^{κ−ε'}`, `κ = 1/(2max(γ,1/2))`. Pieces: `wsum_grh` (orthogonality: `|φ Σ_{m≤x} Λ(m)μ(m) − x Σμ| ≤ A(μ) C √x log² x`), `nonprime_mass`, `heavy_card`/`heavy_weight` (high bits of `n−p`: each block of length `2^K` meets each residue once; complement symmetry), `good_sum_lower`, `kappa_bound`, `poly_small`. Cauchy–Schwarz point: `cs_point` (uniform measure on the ball achieves `γ = 1 − H₂(β)/2` at every large `K`, via weighted Parseval `parseval_w`, `amass_cs`, `ball_card_ge` and the binomial lower bound `choose_ge`: `2^{N H₂(k/N)} ≤ (N+1) C(N,k)`), so `cs_budget` gives the budget `c(β, 1 − H₂(β)/2)` | `E2/WR1.lean` … `E2/WR8.lean` | kernel, conditional only on the named `GRHchar2` (a hypothesis, not an axiom); class-membership remarks for Thm 6.14 and Cor 6.15 omitted, per the coordinator; `c_RH` identified exactly: `cs_min_eq_cRH` (`IsLeast` of `β ↦ c(β, 1 − H₂(β)/2)` on `(0, 1/2)` is `cRH = 1/2 − 1/(2 log₂(2+√3))`, attained at `u* = (2−√3)/4`: `cs_cost_ge`, `cs_cost_ustar`, via the tangent of `H₂` at `u*`), `cs_budget_cRH` (budget `c_RH` under `GRHchar2`), `cRH_bounds` (`0.236837759894 ≤ cRH ≤ 0.236837759895`, `norm_num` with series bounds, `E2/WRC.lean` generated by `scripts/cert616/gen_crh.py`) in `E2/WR9.lean`, `E2/WRC.lean`; hypothesis-free versions on the grh-lean pin: see the grh-compact overlay (`reduction_grhLean`, `cs_budget_grhLean`, `cRH_budget_grhLean`) |
| 6.16 (ii) | `prop:growing-charlimits` (ii) and the class floor (paper v87, §6) | `Erdos10.E2.WG.gamma_floor` (for `0 < δ < β < 1/2`, `m₀ > 0`: every exponent `γ` achievable by the class satisfies `γ ≥ 1 − H₂(β) + ε_δ(β)`, `ε_δ(β) = (1−2β)/2·min{D₂(δ‖β), β(1−β)(1 − (1+2δ)^{−1/2})/ln 2}`), from `floor_main` (uniform form: for `K ≥ K₀(β,δ,m₀,η)`, every `n` and every probability `μ` on `ZMod (2^K)` with mass `≥ m₀` on the unit residues `x` with `wt((n−x) mod 2^K) ≤ βK`: `Σ_χ |μ̂(χ)| ≥ 2^{K(1−H₂(β)+ε_δ(β)−η)}`); `class_floor` (every real `β`, every achievable `γ`: `c(β,γ) = 1/2 − (1/2−β)/(2max(γ,1/2)) ≥ 0.111295`). Pieces: duality with `1_B − P_j 1_B` (`duality`, `duality_le`, `fhat_P`), coset bound `P_ball_le` (relative-entropy Chernoff on the top `K − j` bits, `j = ⌊(1−2β−2ξ)K⌋`, any `ξ > 0`), prefix split `factor` with `add_char`, `k_odd`, `twist`, `freq_inj` (≤ 2 prefixes per frequency), `few_trans_card` (`≤ 2·2^{sH₂(δ)}` frequencies with `< δs` bit changes), `bad_mass` (Chernoff + atom bound), `orbit_bound` (`R²(1+2δ) ≤ (1+2/s)²`), `Pz_bound`, roots-of-unity extraction `coef_filter`, `ball_sum_bound`, `high_cond`, `linf_floor` (`β = 0`); six-box certificate `box1_num`–`box6_num`, `box_cover` | `E2/WG1.lean` … `E2/WG14.lean`, `E2/WGC1.lean`, `E2/WGC2.lean` (generated by `scripts/cert616/`), `E2/WGC3.lean` | kernel, unconditional; certificate by `norm_num` (series bounds for every logarithm, Mathlib's `log_two_gt_d9`/`lt_d9`), margins `1.556e-4, 7.236e-4, 4.959e-5, 1.317e-5, 1.740e-6, 5.015e-7`; ball mass counts unit residues only (see issues) |
| 10.9 | `prop:barriers-r2data`, `8 ≤ d ≤ 24` | `Erdos10.E2.R2.r2data_le_24` (+ `prim_d`, `bound_d`, `bound_of_ok`) | `E2/R2.lean` | kernel; `25 ≤ d ≤ 400` NOT done |
| 9.9 | `thm:cong-10000`, pieces (theorem owned by E9) | `Erdos10.E2.Atom.atom_two` (`d = 2`: `3/8`), `AtomEnergy.N3_le_sq` (`1/d`), `AtomEnergy.N3_sq_le` (`N² ≤ d·E(H)`), `Cong.lift` (one peeling removal), `Cong.beta_inv`, `beta_energy`, `beta_two` | `E2/Atom.lean`, `E2/AtomEnergy.lean`, `E2/Cong10000.lean` | kernel; sent to E9 (artifact [internal], with a native peel check) |
| 9.7 | `thm:cong-ppower` (prime-power orders, `K = 3`, exponents `0 < a < b < c`) | `Erdos10.E2.PPower.cong_ppower` (unconditional); two-draw bound `Erdos10.E2.Stepanov.twoDraw`: Jacobi regime `jacobi_bound` (`N₂ ≤ t²/p + √p`), `t ≤ 64` trivial, Stepanov regime `twoDrawStepanov` (`exists_lambda`, `D_le_rootMultiplicity`, `Psi_ne_zero`, `card_mul_le`); union bounds `base_odd_sum`, `base_two_sum`; `three_draw_bound`, `two_t_dvd`, `small_primes` | `E2/PPower*.lean`, `E2/Stepanov1.lean` … `E2/Stepanov4.lean`, `E2/PPowerFinal.lean` | kernel, except the six histogram maxima of three draws at the Fermat factors `3, 5, 17, 257, 65537, 641` (`max3_*`, **native_decide**) |
| 8.20 | `prop:fixed-delta` | `Erdos10.E2.DeltaBounds.prop_fixed_delta` (E6's `DeltaK`), `prop_fixed_delta_E1` (E1's `delta`) (+ `deltaTerm_eq_val`, `coprime_sum_eq`, `hist_spec`, `deltaFactorTerm_summable`) | `E2/DeltaBounds.lean`, `E2/DeltaCert.lean`, `E2/DeltaE1.lean`; E6/E1 definitions vendored verbatim in `vendor/` | kernel, except the two finite certificates `cert2`, `cert3` (**native_decide**: 851 exact rational terms, ≈ 3·10⁸ array steps) |
| 10.39 | `prop:barriers-transfer` | `Erdos10.E2.Transfer.transfer`, `transfer_budget` (+ `adjust`) | `E2/Transfer.lean` | kernel |

### Statements as formalized

- **10.24 (i).** Exponent pair uniform on `ZMod 11 × ZMod 11`, `A_q = {q ∣ 53 − 2^{a₁} − 2^{a₂}}` (in ℤ):
  `Pr(A_23) = 6/121`, `Pr(A_89) = 4/121`, `Pr(A_23 ∩ A_89) = 0`, `Pr(neither) = 111/121`,
  `(1 − Pr A_23)(1 − Pr A_89) = 13455/14641`, and `111/121 < 13455/14641`. Also `orderOf (2 : ZMod 23) = 11`,
  `orderOf (2 : ZMod 89) = 11`, `23·89 = 2^11 − 1`, and `q ∣ 2^11 − 1 → q ∣ 2^{a+11} − 2^a`
  (exponents matter only mod 11).
- **10.24 (ii), integer laws.** For `k ∈ {2,4,6,8}` there is `P : Finset (Fin 60) → ℚ` (the law of the
  set of occurring events) with `P ≥ 0`, `Σ P = 1`, `P` invariant under every permutation of `Fin 60`
  (exchangeable), `Σ_{S ⊇ I} P S = (((k+1)/2)/60)^{|I|}` for every `I` with `|I| ≤ k` (each event has
  probability `μ/N`, `μ = (k+1)/2`, and every `≤ k` of them are independent), and
  `Σ_{S : ∀ i, i ∉ S} P S = 0` (`Pr(no event) = 0`). `law_two`: the `k = 2` law is
  `X = 1, 4, 5` with probabilities `817/960, 23/240, 17/320`. General lemma `joint_prob`: for any law `p`
  of the number of occurring events, `Pr(∩_{i∈I} A_i) = E[(X)_{|I|}]/(N)_{|I|}`.
  This is the corrected wording sent to the coordinator (14 Dec): the paper's sentence "for μ ≥ (k+1)/2
  when k is odd and μ > k/2 when k is even" is NOT claimed for genuine events; "adjoining independent
  events" (exchangeability lost) and the real-valued (Poisson-limit) thresholds for k ≤ 14 are separate
  items, not yet formalized.
- **10.23.** For `f ≥ 1`, `A ⊆ ZMod f` nonempty with `|A| = T`, `Â(v) = T⁻¹ Σ_{g∈A} stdAddChar(g v)`
  (`stdAddChar j = exp(2πi j/f)`), energy `E_r(A) = #{(x,y) ∈ A^r × A^r : Σx = Σy}`:
  `Σ_v |Â(v)|^{2r} = f E_r(A)/T^{2r}`; `E_r(A) ≥ r!·(T)_r`;
  `Σ_{v≠0} |Â(v)|^{2r} ≥ f·r!·(T)_r/T^{2r} − 1`. `prop_O1` states it for `G : Subgroup (ZMod f)ˣ`
  (A = image of G). `route_fails`: if `r² < T` and `f > C T^r/(r!(1 − r²/T))` then
  `Σ_{v≠0} |Â(v)|^{2r} > C − 1`. `prob_zero_or_ge`: for R uniform draws from a set of size T, every event
  has probability 0 or in `[T^{-R}, 1]`.
- **10.22.** For `e ≥ 1`, `T ≥ 1`, `e ∣ 2^T − 1`, `k ∈ ℤ`, every `m`: with `digit y n = ⌊2^n y⌋ mod 2`
  (binary digits of `y = k/e`, `T`-periodic: `digit_periodic`), `block y T m a = (w_{a+1..a+m})` cyclic,
  `val u = Σ_j u_j 2^{-(j+1)}`, `nu u = #{a < T : block a = u}/T`, `S = Σ_{a<T} exp(2πi 2^a k/e)`:
  `‖S/T − Σ_{u ∈ Bool^m} nu(u) e(val u)‖ ≤ 2π/2^m`. `forces_far_from_uniform`: if `η ≥ 0`,
  `m ≥ η log₂ T + 4` and `‖S‖ ≥ T^{1−η}` then `Σ_u |nu(u) − 2^{-m}| ≥ T^{-η}/2`. `converse`: if
  `‖Σ_u nu(u) e(val u)‖ ≥ 2T^{-η}` and `2π/2^m ≤ T^{-η}` then `‖S‖ ≥ T^{1−η}`.
  Counting bound (`count_asymp`): positions split into `m` classes of `⌊T/m⌋ − 1` disjoint blocks,
  `T‖ν_m − U‖₁ ≤ n Σ_r ‖ν^{(r)} − U‖₁ + 4m`, each class pattern has `2^{T−nm}` words above it, BHC per
  class; `m = ⌈η log₂ T⌉ + 4`. Sharpness (`bernoulli_sharp`): `E_p S = T Π_j((1−p) + p e(2^j/e))`
  exactly (product measure, `2^j` periodic mod `e`), modulus `≥ ε T/2`; Chebyshev on `|w|` and
  `μ_p(w) ≤ exp(−T H(p) + λ log((1−p)/p))` on typical words give `≥ 2^T exp(−14 T^{1−2η})` values of
  `k` with `|S| ≥ T^{1−η}/8`. The paper's `≈ (4/π) T^{1−η}` is replaced by the explicit `T^{1−η}/8`.

- **1.1.** `wt m = (Nat.digits 2 m).sum`; `(∃ l : List ℕ, l.length ≤ k ∧ Σ_{e∈l} 2^e = m) ↔ wt m ≤ k`.
- **5.1.** `R k n` (`f(n) ≤ k`): `∃ p ≤ n` prime, `wt(n − p) ≤ k`; `Bo k n` (`b°(n) ≤ k`): same with `p ≠ 2`.
  Odd `n ≥ 2`: `R k n ↔ Bo k n ∨ wt(n−2) ≤ k`. Even `n ≥ 4`: `R k n ↔ (1 ≤ k ∧ Bo (k−1) (n−1)) ∨ wt(n−2) ≤ k`.
  `N ≥ 2`: `¬R 3 N ↔ (N even ∧ ¬Bo 2 (N−1) ∧ wt(N−2) ≥ 4) ∨ (N odd ∧ ¬Bo 3 N ∧ wt(N−2) ≥ 4)`;
  `¬R 4 N →` `N ∈ E_3°` (odd) or `N − 1 ∈ E_3°` (even).
- **3.8.** `(∀ n ≥ N₀, R h n) → ∃ N₁, ∀ n ≥ N₁, ∃ p ≤ n` prime, `n < 2^{L+1} p`, `wt(n−p) ≤ h+1`,
  `L = (h+1)(h+2)+h`. `comparable_iff`: `(∃ h N, ∀ n ≥ N, R h n) ↔ ∃ h' N, ∃ c > 0, ∀ n ≥ N, ∃ p ≤ n`
  prime, `c n ≤ p`, `wt(n−p) ≤ h'`. (Proof uses `h+1` disjoint windows of `h+2` bits instead of a maximal
  run; same `a`.)
- **3.9 (ii).** `¬R (h+d) n`, `a < b`, `2·2^b ≤ n`: the image of `S ↦ n − Σ_{i∈S} 2^i` over
  `d`-subsets `S ⊆ [a,b)` has exactly `C(b−a, d)` elements, each `x` with `n − 2^b ≤ x ≤ n`,
  `x ≡ n (mod 2^a)`, `¬R h x`.
- **3.9 (i).** `(∀ x ≥ N₀, R h x)`, `B = 2^e`, `⌊n/B⌋ < 2^{m+2}`, `N₀ + 2^m B ≤ n`: a set `P` of primes
  `p ≤ n` with `wt(n−p) ≤ h+d`, pairwise `≥ B` apart (`p < p' → p + B ≤ p'`), and `C(m,d) ≤ 4W|P|`,
  `W = #{x < 2^{m+2} : wt x ≤ h} ≤ (h+1)(m+2)^h` (`separated`); `separated_count`:
  `|P| ≥ (m+1−d)^d / (4·d!·(h+1)(m+2)^h)` (`≫ m^{d−h}`); `m_lower`: for `e = ⌈η log₂ n⌉` and
  `m = ⌊log₂⌊n/B⌋⌋ − 1`, `m > (1−η) log₂ n − 3`. Together: `≫_{h,d,η} (log n)^{d−h}` primes.
- **9.15.** `1 ≤ K ≤ L`: odd `n`, `2^{16L²} ≤ n ≤ 2^{16L²+2}`, `T` with `|T| = K−1`, all exponents `> L`;
  for `a ∈ [1,L]`: `σ_a = Σ_{i∈T∪{a}} 2^i` (`K` distinct powers, `σ_a < 2^{L+K}`) and `r_a = n − σ_a` with
  `1 < r_a`, `r_a` not prime, `gcd(r_a, 2^d − 1) = 1` for `1 ≤ d ≤ L`, some prime `p ∣ r_a` with
  `p² ∤ r_a`, and `gcd(r_a, r_b) = 1` for `a ≠ b`. `free_of_small_order`: then no prime `ℓ` with
  `1 ≤ ord_ℓ 2 ≤ L` divides `r_a`. `size_bounds`: `3L ≤ √(log n) ≤ 4L`, `2^{L+K} ≤ exp(√(log n))`.
  Construction as in the paper (Bertrand primes in the `2L` doubling intervals above `2^L`, CRT with
  `m ≡ M₀ (mod 2M₀)`, i.e. the referee's `m` odd fix).
- **10.29.** `A : Finset ℕ`, `A_d = #{a ∈ A : d ∣ a}`, `2|A| < D`:
  `|A|(log(D/2|A|) − 1) ≤ Σ_{2|A|<d≤D} |A_d − |A|/d|`.
- **10.31.** `t ≥ 7`: `orderOf (2 : ZMod (2^t−1)) = t` and `t − 4.42 ≤ Re Σ_{j<t} e(2^j/(2^t−1))`.
- **10.35.** `borrow n p` (`b_0 = 0`, `b_{i+1} = b_i` if `n_i = p_i` else `p_i`), `res n p L = (n−p) mod 2^L`.
  `bit_r`: `r_i = n_i ⊕ p_i ⊕ b_i` (`i < L`). `wt_sub`: `p ≤ n < 2^L →`
  `wt(n−p) = wt n − wt p + Σ_{0<i<L} b_i` (in ℤ). Cylinder `cyl L F c` (`p < 2^L`, bits outside `F` fixed),
  `F ⊆ [0,L)`: `p ↦ {i ∈ F : r_i = 1}` is injective with image all subsets of `F` (`card_cyl`:
  `|C| = 2^{|F|}`); `cyl_count`: `n < 2^L →` `#{p ∈ C : p ≤ n, wt(n−p) ≤ k} ≤ Σ_{j≤k} C(|F|, j)`;
  `cyl_count_sharp`: equality for `n = 2^L − 1`, `F = {1,…,L−1}`, bit 0 fixed to 1.
- **10.39.** Cylinder `(m, F, c)` (`2^{m−1} ≤ u < 2^m`, bits `i ∈ F ⊆ [0, m−1)` equal `c i`):
  `2^m ≤ n < 2^{m+1} → ∃ u ∈ C, ∃ s, n = u + s ∧ wt s ≤ |F| + 1`. `transfer_budget`: if every member
  `u ≥ U` of every `C_m` has budget `K` and `|F_m| ≤ t`, every `n ≥ 4U + 4` has budget `K + t + 1`.

- **10.24 (ii), real relaxation.** `Feasible k μ`: a probability measure `ν` on `ℝ` with
  `ν`-a.e. `x ≥ 1`, `(x)_j = x(x−1)⋯(x−j+1)` integrable and `∫ (x)_j dν = μ^j` for all `j ≤ k`.
  `necessity_odd r` (`1 ≤ r ≤ 7`): `Feasible (2r−1) μ → (k+1)/2 ≤ μ`; `necessity_even r`:
  `Feasible (2r) μ → k/2 < μ`. `threshold_one/two/three/four`: `Feasible 1 μ ↔ 1 ≤ μ`,
  `Feasible 2 μ ↔ 1 < μ`, `Feasible 3 μ ↔ 2 ≤ μ`, `Feasible 4 μ ↔ 2 < μ` (laws: point mass; atoms
  `{1, μ²/(μ−1)}`; Gauss nodes `((2μ+1) ± √(4μ+1))/2`; Gauss–Radau nodes `1`, `((2μ²−μ−4) ± √D)/(2(μ−2))`). Note G1's B1 says "iff μ ≥ ⌈k/2⌉"; for even `k` the boundary
  `μ = k/2` is infeasible (`at_r`), as in the corrected wording.
- **10.24 (ii), adjoining.** `P` a law on `N` events with `Pr(∩_I A_i) = q^{|I|}` (`|I| ≤ k`) and
  `Pr(none) = 0`, `p j ∈ [0,1]`: the product law `comb P p` on `Finset (Fin N) × Finset (Fin M)` is a
  probability law with `Pr(∩_I A_i ∩ ∩_J B_j) = q^{|I|} Π_J p j` for `|I| ≤ k` and `Pr(none) = 0`;
  `marginals`: originals `q`, adjoined `p j` (so not exchangeable unless all `p j = q`).
  `barrier_adjoined`: combined with `bounded_order_barrier` (`k = 2,4,6,8`, `N = 60`).
- **10.17.** `uncovered H P β` = number of triples `a < b < c < H` with
  `2^a + 2^b + 2^c ≢ β q (mod q)` for all `q ∈ P` (`P` = odd primes `≤ cH`). Explicit `β` (one residue
  in `[0,q)` per prime, `Assigns`) with counts `797/4060`, `588/4060`, `5898/34220`, `4657/34220`.
  Upper bounds on the minimum, as the paper states; the random-residue comparison is not formalized.
- **10.7, `Λ = 16`.** `∀ r : ℕ → ℕ`, `#{t ∈ (Fin 16)³ : ∀ q ∈ {3,5,17,257}, 2^{t₁}+2^{t₂}+2^{t₃} ≢ r q
  (mod q)} ≥ 1680`, with equality for `r ≡ 1`; `head_primes_16`: `ord_q 2 ∣ 16 ↔ q ∈ {3,5,17,257}`.

- **5.8 (rigorous clauses).** For `3 ≤ L ≤ 6000`: `(2^L − 1).Prime ↔ L ∈ {3, 5, 7, 13, 17, 19, 31, 61, 89,
  107, 127, 521, 607, 1279, 2203, 2281, 3217, 4253, 4423}` (`z(L) = 0` exactly at the 19 Mersenne prime
  exponents); `(∃ p prime, 2^{L−1} ≤ p < 2^L, wt p = 2) ↔ L ∈ {3, 5, 9, 17}` (`w(L) = 2` exactly there).
  Composite `2^L − 1`: `L` composite (Mathlib `Nat.prime_of_pow_sub_one_prime`) or the base-3 Fermat test
  fails (`fermat3`, binary exponentiation `pm` proved correct, `pm_spec`); Fermat numbers `F_5..F_12` by
  explicit factors.
- **5.8 (BPSW witnesses and distribution).** `bpsw` agrees with the F2 report's code B on 1524 test numbers
  (random 8–800-bit, Mersenne primes, strong pseudoprimes to base 2 and strong Lucas pseudoprimes). The
  witness table is F2's code-A output (`run_A.jsonl`). Zero and one counts are proved from the positions
  (`posOK`), not computed. A number with fewer zeros is `2^L − 1` (Lucas–Lehmer / Fermat, `mersenne_iff`)
  or `2^L − 1 − 2^j`; with fewer ones `2^{L−1} + 1` (`two_ones_iff`) or `2^{L−1} + 2^a + 1`; each such
  candidate has a prime factor below `3000` or fails the base-3 Fermat test (`comp_sound`), checked for
  all `1 ≤ j, a ≤ L − 2` at the 779 lengths with `z_L = 2` and the 821 with `w_L = 4`. The paper's
  consequences `f(2^L − 1) ≤ 2`, `f(2^L) ≤ 3` still need the witnesses to be prime (BPSW has no known
  counterexample, but none of the 5998 + 5998 witnesses is certified).

- **9.9, first piece.** `p` odd prime, `a, b, c ≠ 0` in `ZMod p`: `#{ε ∈ {±1}³ : ε₁a + ε₂b + ε₃c = r} ≤ 3`
  (`atom_two`), via `two_cosets`: `±a ± b` hits `t ≠ 0` at most once and `0` at most twice.
- **9.7, first piece.** In any groups: `g^x = g^y ↔ x ≡ y (mod ord g)`; coprime orders give every target
  pair `(g₁^i, g₂^j)` at some `x < ord g₁ · ord g₂` (`decouple`); `two_unit` supplies `2 ∈ (ℤ/p)^*`.
- **10.24 (ii), real relaxation, sufficiency.** For odd `k = 2r − 1` and `μ ≥ r`: Gauss quadrature of
  the Poisson functional `L_μ(p) = e^{−μ} Σ μⁿ/n! p(n)` (`L_μ((x)_j) = μ^j`) with `r` nodes, the roots
  of its orthogonal polynomial (existence by duality, real and simple by the PD argument
  `0 = L(P g) = L(((X−a)g)²) + b²L(g²) > 0`). The nodes are `≥ 1` because `L_μ((X−1)q²) ≥ 0` for
  `deg q < r`: expand `q` in the kernels `K_0, …, K_{r−1}` (orthogonal for `L_μ((X−1)·)`, norms
  `μ − 1`, `j!μ^{j+1}(μ−j)(μ−j−1)`). For even `k = 2r` and `μ > r`: Gauss quadrature of
  `L₁ = L_μ((X−1)·)` with nodes `> 1`, plus the node `1` with weight `L_μ(P²)/P(1)² > 0`. Together
  with the necessity certificates, `real_threshold`: `Feasible k μ ↔ μ ≥ (k+1)/2` (odd `k`),
  `↔ μ > k/2` (even `k`), for every `1 ≤ k ≤ 14`. The 28 kernel-basis identities are exact
  falling-factorial expansions (sympy-generated, `ring`-checked).
- **9.7.** Two-draw bound: for `√p ≤ t^{2/3}` the characters trivial on `⟨2⟩` give
  `N₂(c) ≤ (p−2)/m² + √p ≤ t²/p + √p` (all Jacobi sums other than `J(1,1)` have modulus `≤ √p`); for
  `t ≤ 64`, `N₂ ≤ t ≤ 4t^{2/3}`; otherwise Stepanov with `M = ⌊t^{1/3}⌋`, `A = M²`,
  `D = ⌊7M²/10⌋`, basis `X^{tb}(1−X)^{td+i}` (`i < A`, spanning the paper's `X^a(1−X)^{td}`), Hasse
  derivatives (so `D < p` is not needed), nonvanishing by Lagrange interpolation against falling
  factorials at the `AM ≤ t` distinct exponents `td + i < tM ≤ p`. Per order base `q`: odd `q` uses two draws with the third exponent
  `≡ 0`; `q = 2` uses three draws. The union bounds are `7/24 + 2/11 + 0.279 < 1` (`q ≥ 5`, compared
  termwise with `q = 5`), `1/3 + 1/9 + 2/27 + 6/81 + 0.257 < 1` (`q = 3`; exact prime counts at
  orders `3, 9, 27, 81` from `2^{2m} + 2^m + 1`), and `0.6777 + 0.2978 < 1` (`q = 2`: histograms at
  the Fermat factors, then `p ≡ 1 (mod 2t)` and `p ∣ 2^{t/2} + 1` from `2` being a square). The
  bases combine by CRT across coprime periods. The paper's `0.51 t log 2/log(2t+1)` count for `t ≥ 128`
  is `(t/2 + 1) log 2 ≤ 0.51 t log 2`.
- **8.20.** `Δ_3 ≥ 0.012543` and `Δ_2 ≥ 0.0545` for E6's `DeltaK` and for E1's `delta`. Each term is
  evaluated exactly: for `e = Π S`, `S` odd primes, `T` a period of `2` mod `e`,
  `deltaTerm K e = Π_{q∈S}(q−1)^{-2} · T^{-2K} Σ_{D⊆S} (−1)^{|S∖D|} (Π D) Σ_x H_D(x)²`,
  `H_D(x) = #{a ∈ (ℤ/T)^K : Σ 2^{a_i} ≡ x (mod Π D)}` (Parseval via E6's `inner_avg`, Ramanujan sums via
  E6's `ramanujan_factor`). `Δ_3`: 244 terms (single primes and pairs), margin `6·10⁻⁸`; `Δ_2`: 607
  terms (singles, pairs, triples), margin `2·10⁻⁶` (the referee's note: singles and pairs alone give
  only `0.053803`).
- **10.9, first piece.** `r2 q d c = #{(i,j) ∈ [0,d)² : 2^i + 2^j ≡ c (mod q)}` (`= r₂(c)` when
  `d = ord_q 2`). For `8 ≤ d ≤ 24` and every prime `q` with `orderOf (2 : ZMod q) = d`:
  `d² ≤ q → ∀ c ≠ 0, r2 q d c ≤ 17` and `d⁴ ≤ q → ∀ c ≠ 0, r2 q d c ≤ 11`. Completeness of the 19 primitive
  factors comes from the full factorization of `2^d − 1` (`prim_d`).

## Rebuilt legacy modules (paper §"The Lean modules", Lean 4.10 → 4.36 + Mathlib)

See `LEGACY.md` for the two one-line fixes. Names and statements unchanged.

| # | Paper label | Lean name | Status |
|---|---|---|---|
| 3.1 | `lem:equiv-sub` | `Erdos10.exceptional_after_subtraction` | kernel (P) |
| 3.2 | `lem:equiv-block` | `Erdos10.block_exception_lower_bound` | kernel (P, Q) |
| 3.3 | `thm:equiv-polylog` | `Erdos10.eventual_iff_polylog` | kernel |
| 3.4 | `lem:equiv-period` | `Erdos10.bounded_period_shift` | kernel |
| 3.5 | `lem:equiv-parity` | `Erdos10.odd_prime_rep_from_successor` (+ `three_powers_miss_30_mod_32`, `successor_of_failed_two_at_31`) | kernel |
| 3.6 | `prop:equiv-ap` | `Erdos10.progressions_of_local_avoidance` (premise `DirichletStatement`) and the unconditional `Erdos10.E2.Legacy.progressions` | kernel |
| 3.7 | `prop:equiv-mersenne` | `Erdos10.mersenne_cofactor_of_local_avoidance` | kernel |
| 5.4 | `thm:comp-first` | `Erdos10.FirstFour.*` (values, representations, witness prime) | kernel; minimality rests on 5.2 (Checked) |
| 5.5 | `thm:comp-pair` | `Erdos10.ExplicitExceptions.*` | kernel |
| 5.6 | `thm:comp-first48` | `Erdos10.F4.Exc_*.needs_four_*` (11 modules, `AxiomsF4.lean` → `axioms_f4.txt`) | kernel; roles rest on 5.3 (Checked) |
| 9.8 | `thm:cong-37` | `Erdos10.FiniteCertificate.three_powers_avoid_primes_through_37` | kernel |
| 9.12 | `lem:cong-gcd` | `Erdos10.gcd_sub_two_pows_eq_mersenne`, `pairwise_coprime_sub_two_pows` | kernel (P, Q) |

## Not formalized: status, cost estimate, split plan, first piece

| # | Paper label | Status | Cost estimate | Split plan | First piece done |
|---|---|---|---|---|---|
| 9.9 | `thm:cong-10000` | reassigned to E9 (coordinator, 12/14) | n/a | E9 has the 281-stage peeling in the kernel and builds the core evaluator | atom bounds and the abstract peeling step above |
| 10.9 | `prop:barriers-r2data`, `25 ≤ d ≤ 400` | done by E9 in the kernel (coordinator, 12/14) | n/a | — | `d ≤ 24` here |
| 5.2, 5.3, 5.7, 10.13 | T1* | kept Checked (E0) | infeasible as stated (`2^{47}`–`2^{63}` ranges; irreducibility certificates) | sample blocks could be certified | — |

## Paper issues found while formalizing (all reported to the coordinator)

- 6.16 (v87): the class must count only **unit** residues in the ball mass. A measure on even residues has `ŵ(χ) = 0` for every character, so with all residues the least cost is `0` and `γ = −∞`. In `E2/WGC3.lean`, `ballZ` uses unit residues, and `μ` may still put mass anywhere. The proof uses the cutoff `j = ⌊(1−2β−2ξ)K⌋` with any `ξ > 0`, plus relative-entropy Chernoff, in place of the paper's `K^{2/3}` and Hoeffding (coordinator-approved). The status line "Not in Lean" is now out of date.
- 6.16 (i) (v87): the reduction holds for measures *supported* on the ball and achievable at *every* large `K`, since `K` is tied to `n`. This subclass is covered by the floor (ii). Coordinator-confirmed.

1. **10.24 (ii)** (14 Dec): genuine exchangeable laws exist only for `k = 2, 4, 6, 8`, `N = 60`,
   `μ = (k+1)/2`; adjoining independent events keeps `k`-wise independence and `Pr(none) = 0` but loses
   exchangeability; the thresholds hold in the Poisson-limit real relaxation. Accepted for v24;
   formalized in that form (`Barrier`, `Adjoin`, `RealThreshold`).
2. **10.24 (ii), real relaxation**: G1's B1 says "feasible iff `μ ≥ ⌈k/2⌉`"; for even `k` the boundary
   `μ = k/2` is infeasible (`RealThreshold.at_r`, e.g. `k = 2`, `μ = 1` forces `X = 1`), so the threshold
   is `μ > k/2`, as in the corrected wording.
3. **10.22, "conversely"**: with `‖ν_m − U_m‖₁` the converse is false (`e = 2^T − 1`,
   `w = 0^{T/3}(01)^{T/3}`: `‖ν_m − U_m‖₁ ≈ 2` but `|S| = O(T 2^{−m} + m)`; at `T = 3000`, `η = 0.3`,
   `m = 8`: `|S| = 3.27 < T^{1−η} = 271.6`). The true converse is in terms of `|Σ_u ν_m(u) e(0.u)|`
   (`Blocks.converse`).

## Build times (FaaS node, Lean 4.36)

`lake build E2` from a Mathlib cache: about 25 min, dominated by `SparseCheck` (≈ 11 min of kernel
`decide`), `Heads` (≈ 5 min, one native_decide), `Adversarial` (≈ 2.5 min); the legacy `Exc_*`
certificates add ≈ 1.5 h (`Exc_2251772613973305` ≈ 14 min under 4.36, peak memory high);
`E2_SKIP_EXC=1 bash reproduce.sh` skips them.

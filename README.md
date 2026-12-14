# erdős problem #10

is there a fixed k such that every large integer is a prime plus at most k powers of 2? erdős asked this; it is still open.

this repo collects what we could establish about it, with every result labelled by how it was checked. the paper in `paper/` has the full proofs; theorem numbers below refer to it (v94).

## the picture

- **"no" cannot come from congruences.** covering congruences, the classical way to show that some n − (powers of 2) are never prime, provably fail at a fixed number of powers (thm 10.32). any "no" would need a conspiracy of the primes themselves.
- **"yes" needs primes in tiny sets.** for each n you need a prime among the numbers n − s with s a sum of at most k powers of 2. that set has only (log n)^{O(1)} elements, and no known prime-distribution input can find a prime in it (thm 10.43). even the riemann hypothesis does not decide it.
- **in between, a lot is now proved.** these results are about almost all n, n under hypotheses, the budget growing slowly with n, and exhaustive computation.

## main results

labels: **refereed** = an independent referee found no gap; **lean** = kernel-checked ("modulo X" names unformalized inputs); **checked** = two independent programs; **conditional** = refereed implication from a named hypothesis.

| result | status | paper |
|---|---|---|
| **every large n is a prime plus at most 0.23461·log2 n powers of 2 (0.23460702 exactly), fully checked in lean** on top of the lean proof of GRH for dirichlet L-functions: a carry convolution of the typical set of a 4th-order binary markov source. the threshold for "large" is astronomical | refereed (three independent referees); **lean, no inputs** (bridge in lean/dyadic-grh) | cor 6.15 |
| the simpler sphere version: every large n is a prime plus at most 0.2347·log2 n powers of 2, fully checked in lean on top of the lean proof of GRH for dirichlet L-functions (github.com/lsernau/grh-lean). the method's limit is 0.234674…: a carry convolution of two binary hamming spheres, with an exact parseval identity for the character ℓ¹ norm at modulus ≈ n^{0.64}. the threshold for "large" is astronomical | refereed (two independent referees); **lean, no inputs** (GRH from grh-lean; bridge in lean/dyadic-grh) | thm 6.14 |
| using only the riemann hypothesis for ζ (now a lean theorem): every large n is a prime plus at most (½ − 1/(2·log2(2+√3)) + o(1))·log2 n ≈ 0.2368·log2 n powers of 2, the limit of RH-type inputs (prop 6.13). earlier bounds: 0.525 (baker–harman–pintz prime gaps, 2001) and 0.258 (from järviniemi's prime-gap bounds, arXiv 2212.10965) | refereed; **lean, no named inputs** (RH supplied by the public lean RH proof) | thm 6.6 |
| **no covering construction works.** one fixed K\* such that for every A, no covering by odd primes with modulus ≤ n^A makes every n − (sum of K\* powers of 2) composite. modular only: it says nothing about primes | refereed (two referees + adversarial red team); K\* ineffective; **lean modulo published theorems only** | thm 10.32 |
| the steps behind it: small-order primes survive with dimension one (≍ ∏(1 − 1/p)); coverings fail when every 2-order is small or large, or sparse, or shares a short period; a fixed-gap sieve for the dense middle-order primes | refereed; 10.20, S, S′, S″, S‴ and 10.31 in lean modulo published inputs only | thms 10.20–10.25, 10.31 |
| **without any hypothesis: fewer than 0.91% of odd n ≤ X fail with 10 powers of 2** (0.9032%, prefix density; signed polynomials with li–liu's region and the pintz–ruzsa radius); under GRH 0.1656% (prefix) and 0.1954% (dyadic windows). below 1% / 0.1% / 0.01% from budgets 10 / 14 / 19 with no hypothesis | refereed (two independent referees); **lean modulo named published inputs** (without GRH: the major-arc inputs of thm 8.13, vaughan, pintz–ruzsa I, li–liu, johnston–trudgian, the A₁ cap, khalfalah–pintz caps; under GRH: GRH derived from its lean proof, li–liu, pintz–ruzsa I, the sieve input, A₁, khalfalah–pintz caps); named-input audit done (referee, 15 dec) | thm 8.14 |
| without any hypothesis: at most 4.4029% of odd n fail with 10 powers of 2 (5.4691% from published inputs alone); below 1%, 0.1%, 0.01% from budgets 14, 19, 23 | refereed; lean modulo the cited published inputs only (the Δ₁₀ cap is certified in lean) | thm 8.13 |
| **under GRH: at most 0.28% of odd n fail with 10 powers of 2** (0.2800% in each dyadic window; 0.2295% prefix density), via li–liu's complex large-deviation region and signed nine/ten-power counts | refereed (two independent referees); lean with GRH derived from grh-lean, modulo li–liu prop 5.2, the A₁ cap and a sieve input | thm 8.12 |
| under GRH (dirichlet, now a lean theorem): at most 1.1017% of odd n fail with 10 powers | refereed; lean with GRH derived from its lean proof. the window analogue of pintz–ruzsa I lemma 13 (stronger than the printed prefix form, which would double the main term) is proved in lean (`pintzRuzsaInput_k10_grhLean`); named inputs: pintz–ruzsa I §7 cor 1 (printed), selberg's interval sieve for prime pairs, the A₁ cap; Δ₁₀ certified (†) | thm 8.10 |
| **limits of GRH-character methods.** any method that applies GRH character by character to a measure on the low-weight residues mod 2^K has coefficient c(β, γ) = 1/2 − (1/2 − β)/(2·max(γ, 1/2)); a strict wiener-norm gap above parseval gives c ≥ 0.111295 for the whole class, so the best such method lies in [0.111295, 0.23460702]. coset measures all cost exactly 1/4 | refereed (one referee per part); lean, no hypotheses (both parts; the 0.2368 identification exact) | prop 6.16 |
| **the 0.2368 constant is sharp for its inputs.** for every c < 0.2368…, weights in [0, 2] on the primes block every large mersenne target at budget c·log2 n while keeping RH pointwise, selberg's mean value, the global digit tilts and the prescribed-digit cylinder counts. so no argument that uses only these as black boxes (and works for such weights) beats 0.2368; GRH for characters is not covered, and thm 6.14 uses it to go below | refereed (one referee, two fixes applied); lean in the stated scope (bounded weights on actual primes, under the class's two prime-only log² premises) | prop 6.13 |
| under GRH: primes with a fixed share of binary ones between 41.6% and 58.4% are counted exactly, giving the exact large-deviation exponent for the binary digit sum of primes | refereed; lean with GRH derived from its lean proof, no analytic premise | thm 6.18, cor 6.19 |
| local obstructions: the tail S(Y) ≪ (log Y)^7/Y → 0, and the measure of infinite local obstructions equals that of finite coverings, π_cov(k). under a uniform hardy–littlewood hypothesis (UHL⁺), the failure density is exactly π_cov(k), and 0 for large k | refereed; S(Y) and the identity in lean modulo mertens' second theorem; density statement conditional, in lean modulo UHL⁺ and standard inputs | thms 8.21, 8.22, 8.24 |
| erdős #9: the odd n that are not p + 2^a + 2^b have lower density ≥ ½·π_cov(2). under UHL⁺, #9 has a yes answer iff a finite two-power covering exists | refereed; second part conditional | cor 8.25 |
| every large n is an integer with no prime factor ≤ (log n)^c plus K\* powers of 2, without GRH (previously exp(c√(log log n))) | refereed; **lean modulo published inputs only**; K\* astronomically large | thm 9.16 |
| computation: no n ≤ 1.495·10^15 (≈ 2^50.41) needs 5 powers; exactly 57,377 need 4 | checked (two independent codes); 11 exceptions kernel-checked | thms 5.2, 5.3, 5.7 |
| computation, one exact pass: no n ≤ 10^16 needs 5 powers; exactly 232,504 need 4 (175,127 of them in (1.495·10^15, 10^16]) | one program (CPU and GPU engines cross-checked on calibration probes and on (2^50, 2^51]; every four-power target has a factor certificate); a second independent pass is pending | prop 5.4 |
| the problem is equivalent to having only polylogarithmically many exceptions at one fixed budget | lean | thm 3.3 |

## what is open

- **yes itself.** this means pointwise detection of a prime in each set {n − s : s has at most k binary ones}, which has polylogarithmic size. thm 10.43 shows why the standard inputs cannot do it: deleting x^{o(1)} primes leaves every zero of every L-function in Re s > 0 unchanged and can make the answer no.
- **density one at a fixed budget.** this needs UHL⁺, an averaged one-sided hardy–littlewood bound over the shifts S_k − S_k (hypothesis 8.2). numerically it holds with coefficient 1.
- **does any integer need five powers?** none does up to 1.495·10^15 (two programs), nor up to 10^16 (one exact pass; a second is pending).
- resolved: the covering side (the dense-middle covering gap, now thm 10.31 → 10.32).

## lean

status per result, as in the paper's summary table. "kernel" means no named inputs.

**§3 and computations**

| result | lean |
|---|---|
| all of §3 (thm 3.3 and the other equivalences) | kernel |
| the reduction used by the programs (lemma 5.1) | kernel |
| 11 exceptional integers (thm 5.7); mersenne primes 2^L − 1 for L ≤ 6000 and L-bit primes with two ones (thm 5.9, rigorous clauses) | kernel |
| sparse BPSW probable primes at every length 3 ≤ L ≤ 6000, with the exact minimal numbers of zeros and of ones (thm 5.9) | witnesses kernel; minimality rescans `native_decide` (†); the witnesses are BPSW probable primes, so f(2^L − 1) ≤ 2 and f(2^L) ≤ 3 still rest on BPSW |
| all of §4 (integers needing four powers), including the 32/9 theorem (thm 4.7) | modulo stewart, hong's inequality (3.1), schinzel and brun–titchmarsh; lemmas 4.2, 4.5 kernel |

**growing budgets (§6)**

| result | lean |
|---|---|
| exponential decay E_k(X) ≪ X·e^{−k/200} (thm 6.1) | modulo the literature inputs (I1)–(I6) (the formalization found the sixth, a classical local zero count, now listed) |
| the 0.2368·log2 n bound (thm 6.6) | no named inputs: `E4Bridge.growing_rh_unconditional`, with RH from the public lean RH proof (github.com/lsernau/grh-lean); the needed mean value is derived from RH via perron, landau's lemma and a contour shift to Re s = 1/10; optimization and numerics kernel-checked |
| järviniemi-type bound 0.258 (thm 6.5) | modulo järviniemi's theorem 3.2 (stated exactly) |
| primes with many and with few ones (cor 6.7(i)); exceptional sets for every c ∈ (0, 1/4] (cor 6.7(ii)); many primes with few ones, or few zeros, for every ϑ ∈ (0, 1/2] (thm 6.9, complete; its table certified to ±1/20000) | no named inputs on the RH bridge; selberg's mean value is derived from RH in lean for all 1 ≤ h ≤ X |
| fixed budgets from prime gaps (thm 6.8) | no named inputs on the RH bridge, in exactly the stated form (log X)^3, via a log³ mean value for all 1 ≤ h ≤ X |
| prescribed-digit transfer (thm 6.10); cylinders up to half the length (thm 6.11); neutrality (prop 6.12) | 6.10 and its consequence modulo swaenepoel's prescribed-digit theorem; 6.11 main count, both consequences and the generalization: no inputs (via the GRH bridge) (the 3/4-ones consequence now has the corrected error term O(√(log L/L))); 6.12 optimization kernel, its success criterion modulo its stated premise (the prime-poor pair count) |
| weight-robust barrier at 0.2368 (prop 6.13) | std axioms, no `native_decide` (`Erdos10.WeightedBarrier.weighted_moment_barrier`, `no_black_box_below_cRH`, `weighted_moment_barrier_sharp`), in the stated scope: one weight in [0, 2] on actual primes for every c < c_RH, preserving both prime-only log² estimates (real endpoints; real 1 ≤ h ≤ X) with exponentially small tilt and unlogged cylinder perturbations, excluding every large mersenne number; the full-class claims assume the class premises for the unit weights |
| markov-source refinement, 0.23460702 (cor 6.15) | **no inputs**: `DyadicGRH.carryBound_023460702` on the same GRH bridge (`lake build +DyadicGRH.MarkovMain`) |
| limits of character methods (prop 6.16) | **both parts, no hypotheses** (GRH from the lean proof via the dyadic bridge): `reduction_grhLean`, `cs_budget_grhLean`, `cRH_budget_grhLean`; `cs_min_eq_cRH` identifies the cauchy–schwarz optimum with c_RH = ½ − 1/(2·log₂(2+√3)) exactly (attained at u* = (2−√3)/4; 0.236837759894 ≤ c_RH ≤ 0.236837759895); the floor 0.111295 (`floor_main`, `class_floor`) kernel, no `native_decide`. the lean work corrected the class definition (unit residues; support on the ball and every large K for the reduction) |
| carry convolution, 0.2347 (thm 6.14) | **no inputs**: `DyadicGRH.carryBound_02347`; GRHchar2 derived from grh-lean's GRH by `DyadicGRH.grhchar2_of_grhLean` (bridge in lean/dyadic-grh) |
| tilted-digit theorem (thm 6.18) and large deviations (cor 6.19), full window [0.416, 0.584] | GRH derived, no analytic premise (`thm_A3_grhLean`, `thm_A3c_grhLean`, `cor_6_15_v24_grhLean`), through lemma 6.17 in its restricted form; two `native_decide` certificates (`certF_ok`, `certG_ok`, †) |
| tilted central limit theorem (cor 6.20) | GRH derived, no analytic premise (`cor_6_16_GRH_grhLean`); lévy continuity and portmanteau from mathlib |
| GRH with an additive twist (lemma 6.17), in the restricted form |β|√x ≤ 16 used by 6.18–6.20 | no premises (`lemmaGcharRestricted_grhLean`, `lemmaGRestricted_grhLean`); the unrestricted all-β form is a remark, not in lean |
| level sets of U (lemma 8.4) | modulo mcdiarmid's inequality only |

**fixed budgets (§8)**

| result | lean |
|---|---|
| the local-density theorem (thm 8.3) | modulo PNT in progressions to a fixed modulus only; with it the conditional density theorem (8.24) is lean modulo UHL⁺ and PNT in APs |
| large sieve for the models (lemma 8.5) | modulo the dual large sieve only |
| GRH falls short pointwise (prop 8.7) | GRH derived from its lean proof, no premises (`prop_fixed_grh_i_grhLean`, `prop_fixed_grh_ii_grhLean`), localized to the dirichlet arcs needed; the unrestricted major-arc bound is not claimed in lean |
| signed bounds without GRH, 0.9032% (thm 8.14) | modulo named inputs: `signed_k10_uncond_09032_cert`; under GRH `signed_k10_grh_prefix_01656_cert` and `signed_k10_grh_window_01954_cert` with GRH derived (no circle-method inputs); Δ₇, Δ₉, Δ₁₀ caps certified in lean (27 `native_decide` checks, †); A₁ cap = 2.5569 (from the published C₀, R₀ bounds; corrected 15 dec). named-input audit (referee, 15 dec): vaughan, pintz–ruzsa I cor 1/cor 2 (cor 2 in its printed form), li–liu and johnston–trudgian verbatim or weaker, khalfalah–pintz Δ₂–Δ₄ as their thm 2 values quoted in johnston–trudgian §3 (primary source not re-checked); the major-arc inputs and seed paper-internal (prop 8.15, every fixed k ≥ 2); A₁ corrected |
| signed nine/ten-power counts, 0.28% under GRH (thm 8.12) | GRH derived from grh-lean (second bridge, `DyadicGRH.signedAdditiveGRH_grhLean`); modulo li–liu prop 5.2, the A₁ cap = 2.5569 (from the published C₀, R₀ bounds; corrected 15 dec) and the sieve input (the interval form of selberg's upper sieve for prime pairs for windows; johnston–trudgian prop 2, even h only, for the prefix); Δ₉, Δ₁₀ caps certified in lean (†) |
| explicit GRH densities (thm 8.8) and every residue class mod M ≤ 480 (cor 8.9) | GRH derived from its lean proof (`thm_fixed_explicit_grhLean`, `thm_fixed_explicit_all_grhLean`, `cor_fixed_classes_grhLean`); named inputs: the A₁ cap 2.5569, pintz–ruzsa I §7 cor 1 (printed), the shortened factor-4 selberg interval sieve, the Δ₁₀ cap (certified, 9 `native_decide` †) |
| thm 8.10 (1.1017%) | GRH derived and its window input proved in lean (`x3_k10_density_grhLean`, `pintzRuzsaInput_k10_grhLean`; named: pintz–ruzsa I §7 cor 1, selberg's interval sieve, A₁; Δ₁₀ certified, 9 `native_decide` †) |
| variance identity (thm 8.18) and its cantelli corollary, including the D∞ clauses | kernel |
| S(Y) → 0 (thm 8.21) and P(D∞ = 0) = π_cov(k) (thm 8.22) | modulo mertens' second theorem (log p/p form) |
| the explicit chain π_cov(k) ≤ P(D∞ = 0) ≤ Δ_k ≤ 57·log k/k (theorem E) | modulo the two explicit rosser–schoenfeld bounds |
| Δ₃ ≥ 0.012543 and Δ₂ ≥ 0.0545 (prop 8.28) | exact rational certificates (`native_decide`) |

**congruences and coverings (§9, §10)**

| result | lean |
|---|---|
| subgroup atom lemma (lemma 9.1) | modulo BGK and polynomial BSG (tao–vu) |
| uniform congruence avoidance (thm 9.4) and the survival bound (5) | modulo BGK, bourgain–chang two-prime, polynomial BSG and brun–titchmarsh (mertens is proved in lean) |
| three powers avoid every prime ≤ 37 (thm 9.8) | kernel |
| three powers for all primes of prime-power order (thm 9.7) | **no inputs** (`native_decide` only for six histogram maxima); the two-draw bound proved in every regime (jacobi sums, trivial, stepanov) |
| capacity lemma and criterion (lemma 10.1, thm 10.2), R₂ lemma (lemma 10.8) | kernel, except the parts that use shparlinski's lemma (modulo it) |
| large-order primes cannot finish a cover (thm 10.6) | modulo shparlinski's lemma only |
| korobov's bound and its level (lemma 10.10) | kernel |
| two-prime short sums (thm 10.17) | modulo bourgain–chang cor 4.5 (stated with its range) |
| head dimension one (thm 10.20), complete model and box | modulo published inputs only (bazzi's theorem, BGK, bourgain–kim 2.3, bourgain–chang two-prime, polynomial BSG, brun–titchmarsh) |
| head-minima corollary (cor 10.7) | deduction modulo shparlinski's lemma, with the head survivor share as a hypothesis; exact minima in lean for every listed Λ (16, 48, 60, 64, 72, 80, 96; `native_decide`), all agreeing with the table; all clauses, including "no budget-five construction", modulo shparlinski's lemma for every listed Λ (`native_decide` †) |
| theorems S, S′, S″ (thms 10.21, 10.22, 10.24) | modulo published inputs only (S′, S″ also use bazzi–razborov and bourgain–kim 2.3); no rudnev needed |
| complete-model middle sieve (thm 10.28) | modulo published inputs only; lean proves a stronger form (any odd primes of order > Z₁, dense or not) |
| fixed-gap middle sieve (thm 10.31) | **modulo published inputs only**: bazzi–razborov, BGK, bourgain–kim 2.3, bourgain–chang (two-prime; cor 4.5 with period reduction), polynomial BSG, brun–titchmarsh, iwaniec–kowalski lemma 6.3 |
| no vanishing gap at a fixed sieve level (prop 10.30) | lean at the corrected constant (1−λ₀)·λ₀^{m+1}/(2(m+1)!), modulo bourgain's arbitrary-modulus bound (kim 2.3) only (complete model; the equidistribution input is derived); the constant was corrected after the lean work, and the qualitative claim stands |
| masked actual primes (prop 10.36) | complete, modulo mcdiarmid's product-form inequality and PNT in progressions: (a), (b), (c) and the inputs clause (α₀ = 5/32). the lean work made (c)'s discrepancy exponent explicit (x^{3/4+α₀+ε}) and corrected the hypothesis range to α₀ < 1/4 (α₀ < 1/2 with freedman's inequality) |
| conic families (prop 10.11), both directions | no inputs |
| identity families (thm 10.5) | no inputs (the irreducibility criterion and the codimension count) |
| parallelogram families (prop 10.12) | no inputs (an eisenstein route in place of the kummer cover) |
| trapezoid families (prop 10.14) | no inputs (general criterion for arbitrary nonzero coefficients; also covers parallelograms) |
| nearby primes (thm 9.11) | complete, modulo thm 9.4, PNT in progressions, selberg's pair upper bound (halberstam–richert thm 3.11) and mertens III |
| block statistics (thm 10.33) | **no inputs** (inequality, corrected converse, counting bound and bernoulli sharpness all kernel; bretagnolle–huber–carol derived from hoeffding) |
| modular non-covering (thm 10.32) | **modulo published inputs only**: the same list plus rudnev's point–plane theorem |
| critical scale, sufficiency and necessity (thm 8.6) | complete, modulo the dual large sieve and mcdiarmid (the floor estimates add mertens III and vinogradov's lemma) |
| fermat moduli cannot cover three powers (thm 10.3) | modulo shparlinski's lemma (10.1(d)); numeric core certified (Σ ≤ 0.8591, with `native_decide` for ten count checks and kernel pocklington certificates for all F₅–F₈ factors) |
| algebraic coverage (thm 10.4): c₂ = 1, c₃ = 1/4, c₄ = 3/7 | kernel |
| R₂ data for 8 ≤ d ≤ 400 (prop 10.9) | kernel (1049 primitive factors with pocklington certificates) |
| three powers through 10,000 (thm 9.9) | **complete**: kernel, plus one `native_decide` core evaluation (†) on an evaluator whose correctness is kernel-proved |
| §7 (almost primes): thms 7.1, 7.6, lemmas 7.2–7.4, hyp 7.7, thm 7.8 | stated in lean, with greaves (7.5) as a named input (restricted to z ≤ (log Y)^C in the paper and in lean; δ₂ = 0.044560 is greaves's numerical value, not a certified bound; no proved lean theorem uses it); thm 7.8(ii) proved as a deduction from 7.8(i) and the four estimates of its proof |
| level-set rates (prop 8.17) | certified one-sided bounds within 0.005 of the stated values (`native_decide`); the consequence for λ ≥ 0.73 with no hypotheses (`prop_8_10_consequently_grhLean`; the GRH sup bound from prop 8.7(i); inherited certificate `boxes073_ok`, †) |
| zero invariance (thm 10.43) and its two corollaries | kernel |
| deletion barriers, blocks inequality, FKG counterexample, pairs lemma, several lemmas of §9 | kernel (some modulo BGK / bourgain–chang, as marked) |
| correlation barrier (prop 10.24(ii)): the real-relaxation threshold for every k ≤ 14 | kernel (necessity by christoffel–charlier certificates, sufficiency by gauss and gauss–radau quadrature) |
| periodic middles (thm 10.25, S‴) | **modulo published inputs only** (those of S′ plus rudnev's theorem, which enters through the proof step for the largest primes, repaired after the lean work found a gap) |
| unconditional failure density, ≤ 4.4029% at k = 10 (thm 8.13) | at k = 10, modulo the cited published inputs only (the Δ₁₀ cap is certified in lean, `DeltaK10_le`; `headline_k10_sharp` gives 4.4029% and 5.4691%); the Δ_k caps for k = 5..19 also certified in lean (`deltaCap5` … `deltaCap19`; 9 `native_decide` checks per k, pinned by kernel theorems; k ≤ 4 stay khalfalah–pintz inputs); other k modulo the named Δ_k caps (checked by two programs); the k = 2..30 table as exact upward roundings |
| rough remainders, theorem R (thm 9.16) | **modulo published inputs only**: BGK, bourgain–chang two-prime, polynomial BSG, brun–titchmarsh, bourgain–kim 2.3, and iwaniec–kowalski lemma 6.3 as stated (the only sieve input); the six prime classes, the conditional upper sieve and the dickman-mass step written out in full |

**every theorem in the paper has a lean status.** GRH is not a hypothesis: it is supplied by the lean proof of GRH (grh-lean), whose statement is checked to be genuine GRH for dirichlet L-functions via mathlib's `LFunction`; we have not audited that proof. the signed fixed-budget theorems (8.12, 8.14) rest on these named inputs: li–liu prop 5.2; johnston–trudgian prop 2 or selberg's interval sieve; pintz–ruzsa I cor 1/cor 2; khalfalah–pintz Δ₂–Δ₄; vaughan's minor-arc bound; the A₁ cap from the published C₀ and R₀ (other theorems list their own inputs above). GRHchar2 (the ψ(x,χ) bound for χ mod 2^K) is now derived in lean from the lean GRH theorem; **no consequence-form GRH input remains anywhere in the paper:** every GRH-conditional result (§6 including lemma 6.17, thm 6.18 and cors 6.19–6.20; prop 8.7, thm 8.8, cor 8.9, thm 8.10, prop 8.17, thms 8.12 and 8.14) takes GRH from the lean proof of GRH (grh-lean 72fead1; statement checked genuine, proof not audited by us), with lemma 6.17 proved in its restricted form, its unrestricted all-β form being a remark that is not in lean.

input audit: all 75 named literature inputs were checked against their sources. five were stated more strongly than the source and are fixed: the endpoint of (I4) in thm 6.1; the range n ≥ 8 of schinzel's lemma; the A₁ cap (now 2.5569, from the published C₀, R₀); the input of thm 8.10, a window analogue of pintz–ruzsa I lemma 13 (printed as a prefix bound), now proved in lean from the dyadic GRH bridge; and greaves's lemma 7.5, now restricted to z ≤ (log Y)^C (in the paper and in lean). the β-sieve input states iwaniec–kowalski lemma 6.3 verbatim, its dimension condition (6.34) over all sub-intervals exactly as printed. pintz–ruzsa I §7 cor 1 and cor 2 were audited against the printed paper (15 dec; faithful), and greaves's thm 1 against its source (δ₂ = 0.044560 is his numerical value, not a certified bound). the caps on Δ₂, Δ₃, Δ₄ are khalfalah–pintz's thm 2 values as quoted in johnston–trudgian §3 (primary source not re-checked); the caps for k = 5..19 are certified in lean; those for k ≥ 20 are numerical, checked by two programs.

build (all current projects are on one pin, lean 4.36 + mathlib `fc4f59e5`; the RH bridge for thm 6.6 and the GRH bridge for thm 6.14 are separate builds on lean 4.35):

```
cd lean/E1          # any of lean/E0 … lean/E7 (lake projects)
lake exe cache get  # fetch the mathlib build cache
lake build
```

the GRH bridge for thm 6.14 and cor 6.15: check out lsernau/grh-lean at 72fead1, unpack `lean/dyadic-grh` at its root, then

```
cd grh-compact && lake exe cache get && bash check-markov-carry.sh   # cor 6.15 (0.23461)
bash check-dyadic-grh.sh                                          # thm 6.14 (0.2347)
bash check-signed-grh.sh && python3 verify-signed-grh-audit.py signed-grh-audit.txt   # thm 8.12 (0.28%)
bash check-signed-witnesses.sh                                    # thm 8.14 (0.9032%, 0.1656%, 0.1954%)
bash check-e2-616.sh                                              # prop 6.16 (both parts)
bash check-weighted-moment-barrier.sh                             # prop 6.13 (standalone archive on the same commit)
bash check-pr-window.sh                                           # thm 8.10 (1.1017%, window input proved)
bash check-fixed-explicit.sh                                      # prop 8.7, thm 8.8, cor 8.9
bash check-tilt-grh.sh                                            # lemma 6.17, thm 6.18, cors 6.19–6.20
```

the older single files `lean/*.lean` were written for lean 4.10 (standard library only) and have been rebuilt on the same pin.

## repo layout

- `paper/`: the current paper (pdf and latex source).
- `phase3/`, `phase4/`, `phase5/`: agent research notes. mostly unrefereed; each claim is marked with its status.
- `restart/`: the earlier phase, including the referee reports.
- `exact/`: certificate checkers.
- `lean/`: lean projects and certificates.

## how this was made

this is an ai-assisted research program: results were found by ai agents and checked by independent ai referees and, where marked, by lean. lean status is per result.

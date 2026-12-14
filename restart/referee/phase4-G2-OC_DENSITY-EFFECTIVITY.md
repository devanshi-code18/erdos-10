# Referee verdicts: G2 phase 4, OC_DENSITY.md and EFFECTIVITY.md (Erdős #10)

**Inputs:**
- an internal note (OC_DENSITY.md, with DENSITY.md and SLL.md);
- an internal note (adds EFFECTIVITY.md).

**How I checked:**
- Every deduction was re-derived by hand.
- All numbers were recomputed with my own code (orders of 2 for all 5.76M primes ≤ 10⁸, plus brute-force checks of the per-class Cantelli step).
- G3's independent values for S(Y) agree with mine to 3 digits.

| item | verdict |
|---|---|
| Thm 1: S(Y) ≪ (log Y)⁷/Y | **SOUND** |
| Thm 2: P(D_∞^{(k)} = 0) = π_cov(k) for every k | **SOUND** |
| Thm 3: actual n | **Part 1 SOUND and unconditional. Part 2 SOUND** given the subgroup atom lemma, which is outside this bundle. |
| Thm 4: density = π_cov(k), under UHL⁺ | **SOUND as a deduction**, given F1 Thm 1 (outside this bundle) and UHL⁺ (open) |
| EFF Lemma 2.1 | **SOUND** |
| EFF Theorem E, C_E = 57 for k ≥ 10 | **SOUND**. One table entry is a looser but valid bound. |
| EFF trace claims | Bourgain–Chang unused: **SOUND**. K_univ only in the two corollaries: **GAP (wording)**, because OC_DENSITY Thm 3 part 2 assumes k ≥ max(K_univ, K_5). |

## Theorem 1. SOUND

**Lemma 1 (dyadic grouping):**
- Every t_e ≥ 2, and t_q | t_e for each q | e.
- The product ∏_{t_q<τ}(1+w(q)) is over a finite set: a tail q with t_q = s has d_q | sM, so q | 2^{sM} − 1.

**Setup facts:**
- d_q = s·g with g = gcd(d_q, M) and gcd(s, M/g) = 1 ✓.
- w(q) ≤ 3/q for q ≥ 3 ✓.
- (E1) ✓: the i-th prime of order d is ≥ id+1, and there are at most d of them.

**(i) τ ≤ Y.**
- ℓ = P⁻(s) ≤ Y forces ℓ^{v_ℓ(M)} | g, and ℓ^{v_ℓ(M)} > Y/ℓ.
- (E4) and Σ_{s<τ} P⁻(s)/s ≤ π(τ)(1+log τ) ≪ τ then give A ≪ τ(log Y)²/Y.
- This is sharper than the stated (log Y)³; G3 makes the same remark. Cosmetic only.

**(ii) Y < τ ≤ e^Y.**
- d_q ≤ X: q | N with log N ≤ X² and q > Y. (E2) gives 3·log(log X/log Y) + O(1).
- d_q > X: g > X/τ = Y^{4 log Y}. Rankin gives Z^{−1/log Y} = Y^{−4}, and with log τ ≤ Y the total is ≪ log Y/Y².
- Exponentiating gives e^A ≤ C(log τ/log Y + log Y)³ ✓.
- The bound uses only q > Y and log τ ≤ Y, so it holds for **every** τ ≥ 2, in particular down to Y/(log Y)⁴ ✓.

**(iii) τ > e^Y.**
- log N′ ≤ τ²M ≤ τ²e^{2Y} (ψ(Y) < 1.04Y).
- log(Y + τ²e^{2Y}) ≤ 4 log τ + 1.
- So e^A ≤ C(log τ)³ ✓.

**Combination:**
- For 2^{k+1} ≤ Y/(log Y)⁴: A ≤ C/log Y = o(1), and the sum is ≪ (log Y)⁴/Y.
- The O(log log Y) values of k in (Y/(log Y)⁴, Y]: Σ2^{−k} is geometric, dominated by its smallest k, so (log Y)³·(log Y)⁴/Y with **no** extra log log Y factor ✓.
- Y < 2^{k+1} ≤ e^Y: ≪ (log Y)³/Y ✓.
- 2^{k+1} > e^Y: ≪ Y³e^{−Y} ✓.

**Constants for Y ≥ 8:**
- σ = 1/log 8 gives 2^{σ−1} = 0.698 ≤ 0.72 ✓.
- ℓ^σ ≤ Y^σ = e ✓.
- ℓ^σ − 1 ≤ (e−1)σ log ℓ (convexity of e^x on [0,1]) ✓.
- So Σ_{g|M} g^{σ−1} ≪ exp(Σ1/ℓ + O(1)) ≪ log Y. The log g moment adds a factor Σ log ℓ/ℓ ≪ log Y ✓.
- (E2): log p_n ≤ log U + log(log U + log log U) ≤ 2 log U + O(1) with U = z + log N, then Mertens ✓.

**Numerics** (B = 10⁸, lcm cap T = 10⁶; S changes by ≤ 1.3·10⁻⁴ from B = 10⁷):

| Y | 8 | 10 | 15 | 20 | 30 | 40 | 60 | 80 | 100 |
|---|---|---|---|---|---|---|---|---|---|
| S(Y) | 0.08819 | 0.04953 | 0.03921 | 0.03027 | 0.02008 | 0.01552 | 0.01233 | 0.01071 | 0.00711 |
| Y·S(Y) | 0.71 | 0.50 | 0.59 | 0.61 | 0.60 | 0.62 | 0.74 | 0.86 | 0.71 |

- These match G3 (0.0880, 0.0495, 0.0303, 0.0201, 0.0155).
- "≈ 0.6/Y" is a fair summary for 10 ≤ Y ≤ 40. Over 10 ≤ Y ≤ 100, Y·S stays in [0.49, 0.86], with no visible (log Y)^c growth.
- Lemma 1's right side evaluated on the same truncated prime set is ≈ 3·S (0.149 at Y = 10, 0.089 at Y = 20, 0.020 at Y = 100), consistent with it being an upper bound.
- Truncated A_Y(τ) ≤ 1.5 for Y ≥ 10 at every τ ≤ 2⁴⁰, far below range (ii)'s bound.

## Theorem 2. SOUND

**≥ (trivial).** D_z(r) = 0 implies D_{z′}(r) = 0 for z′ ≥ z. So ∪_Q C_Q ⊂ {D_∞ = 0}, and π_cov = Pr(∪C_Q), since C_Q is monotone in Q.

**≤, per head class:**
1. **Exact factorization.** D_z = D_H(r₀)·D_tail,z, where D_tail,z is the tail density under μ_{r₀}: a Haar conditioned on head-survival of r₀, which depends only on a mod M.
2. **E D_t = 1 for every r₀.** The tail residue r_T is uniform and independent of r₀ by the CRT, so E_{r_T}D_tail,z = V_T^{−1}·E_{a∼μ}Pr_{r_T}(…) = 1. This holds for any law μ on a.
3. **Martingale.** D_tail,z is a martingale in z: a new prime q′ has an independent residue, giving the factor (1−1/q′)/(1−1/q′).
4. **Variance.** Var = Σ_{e|P_T} c_e Σ_{supp ξ=e}|ψ_e|² ≥ 0 with a, a′ i.i.d. ∼ μ. Jensen on β and Parseval on the coset 2^{β₁}⟨2^M⟩ (of size t_e) give ≤ Σ w(e)/t_e ≤ S(Y), uniformly in z.
5. **Limit.** D_tail = lim D_tail,z in L², with mean 1 and Var ≤ S(Y).
6. **Cantelli per class.** P(D_t = 0 | r₀) ≤ S/(1+S).
7. **Assembly.** P(D_∞ = 0) ≤ P(D_H = 0) + S/(1+S) ≤ π_cov + S/(1+S). Let Y → ∞.

**What is new vs Theorem F.** The covered head classes are now absorbed into P(D_H = 0). This removes DENSITY.md's hypothesis that every head class has a survivor. That hypothesis was the GAP I flagged in the DENSITY review; it is closed.

**Brute-force checks:**
- Head {3, 5, 7, 13} (M = 12), tail {11, 17, 19, 23}, k = 1 and 2:
  - every class has max|E D_t − 1| = 6·10⁻¹⁶;
  - max Var = 0.0612 and 0.0162, both ≤ S_T = 0.0817;
  - 0 violations.
- Head {3} (M = 2), tail {5, 7, 13, 17, 241}, k = 1 (this tail contains a genuine Sierpiński covering):
  - E D_t = 1.000000000000 per class;
  - Var = 0.064 / 0.167 / 0.167, all ≤ S_T = 0.294;
  - P(D_t = 0 | r₀) = 0 / 1.0·10⁻⁵ / 1.0·10⁻⁵, all ≤ Var/(1+Var).

**Corollary (k ≥ K_univ ⇒ π_cov = 0)** depends on the external finite congruence theorem.

**Definitions:** k-sums allow repeated exponents, consistent with "≤ k powers" (2^a = 2^{a−1} + 2^{a−1}).

## Theorem 3. Part 1 SOUND and unconditional; Part 2 SOUND given the atom lemma

**Part 1:**
- Head classes mod P_H: P_H is fixed, so their densities are equidistributed.
- On a non-covered class the head factor is ≥ V_H^{−1}(1/M − 1/H)^k.
  - EFFECTIVITY §1.2's c = ½M^{−k} should read ½(1/M − 1/H)^k, e.g. c = ⅓M^{−k} for large X. Cosmetic.
- Tail moments:
  - The fundamental lemma applies in dimension ≤ 2 (ν_q ∈ {1, 2}), with u = log X/(6 log log X) → ∞.
  - The remainder is ≤ X^{1/2}·(divisor terms).
  - The (1+o(1)) factor transfers, since all terms are positive.
- Box law: given β, 2^{a_i} mod e is (2^M)^j with j uniform on [0, J), J ≈ H/M. Its maximum atom is ≤ 1/t_e + 1/J. So the variance is ≤ S(Y) + (M/H)·∏_{q≤z}(1+w(q)) = S(Y) + O(M log z/H) = S(Y) + o(1) ✓.
- Chebyshev then gives ≤ (π_cov + ε)X.
- Inputs: Theorem 1, Parseval and the fundamental lemma only. No RH, GRH or UHL⁺.

**Part 2:**
- The survivor law has density ≤ 1/(cV_z) ≍ log log X relative to the box, so C′ = 1.
- SLL §2's proof needs A > C′ + 2. Its stated A > C′ + 3 is also met by A = 5. The first condition comes from (log L)^{C′}·M^A(log L)^{2−A} → 0.
- Since (log X)³ > L^{2+δ} for δ < 1, the two prime ranges overlap ✓.
- **Same wording fix as in DENSITY:** "order ≤ log₂ n" exceeds H by O(log k). For d_q > H the box law is uniform on H distinct subgroup points, dominated by (d_q/H)·uniform with d_q/H = 1 + o(1).
- Dependencies: the atom lemma (report.md, outside this bundle) and, through K₀, K_univ (see the trace item).

## Theorem 4. SOUND as a deduction

- F1 Thm 1(a): lower density ≥ π_cov (unconditional).
- F1 Thm 1(b): under UHL⁺, upper density ≤ P(D_∞ = 0) = π_cov (Theorem 2).
- So the density exists and equals π_cov(k) ✓. Even n: apply the result to n − 1 and add one power 2⁰ ✓.
- Conditional on UHL⁺ (open) and on F1 Thm 1 (not refereed here).

## EFFECTIVITY Lemma 2.1. SOUND

- If every point satisfies ‖x_j‖ < 1/4, then ‖x_{j+1}‖ = 2‖x_j‖, so ‖x₀‖ = 2^T‖x₀‖ and x₀ = 0.
- If x_j and x_{j+1} = 2x_j were both within 1/8 of θ, then ‖x_j‖ < 1/4. So one of the T terms has real part ≤ cos(π/4), giving |Σ| ≤ T − 0.29289 ✓ (T ≥ 2 because N > 1).
- **Mixing:** TV ≤ ½√N·max|μ̂|^k needs only k ≥ (T/0.2928)·log(√N/2ε) ≤ 3.42·T·log(N/ε) ✓.
- **Head bounds:** T ≤ ∏_{ℓ≤Q}ℓ^{⌊log_ℓ D⌋} ≤ D^{π(Q)} and N ≤ ∏_{d≤D}(2^d − 1) ≤ 2^{D²} ✓.
- **Numerics:** over all odd N ≤ 4000 there are 0 orbit failures. min_N(1 − max_{ξ≠0}|φ|)·T = 1.000 (at N = 3), so 0.2928 is valid with room.

## EFFECTIVITY Theorem E (C_E = 57 for k ≥ 10). SOUND

**Chain:**
- Theorem V, then Cantelli (P ≤ Δ/(1+Δ) ≤ Δ).
- Lemma P with η_e ≤ 1 − 0.2928/T_e (Lemma 2.1 for every ξ ≢ 0 mod e).
- Grouping T_e ∈ [2^j, 2^{j+1}): every q | e then has d_q < 2^{j+1} ✓.

**Ingredients:**

| ingredient | check |
|---|---|
| Σ_{p odd} 2/(p(p−2)) | 0.92709 < 0.93 ✓ |
| A₁(τ) ≤ log log P_τ + 1.2 | true slack is +0.71 (Rosser–Schoenfeld) ✓ |
| log P_τ ≤ 2 log τ + log log τ + 2 | true slack is +0.37 (p_n < n(log n + log log n) with n ≤ τ²/2 + 1) ✓ |
| 3.4(1.4j + 5) ≥ e^{1.2}(2 log τ + log log τ + 2) for j ≥ 3 | holds for every j ≥ 3, but **barely at j = 20 (margin 0.0126)**; asymptotic slopes 4.76 vs 4.60. Valid, and robust given the slack above. |
| Exact A₁ (factorizations of 2^d − 1, d < 64) | A₁(4, 8, 16, 32, 64) = 1.2000, 1.5758, 1.9489, 2.1256, 2.2939, so e^{A₁} = 3.3–9.9 against the bound's 17–39 |

**Series** (with A₁(4) = 1.2, A₁(8) = 1.576 at j ≤ 2, as stated):

| k | 10 | 100 | 1000 | 10⁴ | 10⁵ | 10⁶ |
|---|---|---|---|---|---|---|
| mine | **8.00** | 2.133 | 0.2907 | 0.03685 | 0.004464 | 0.000524 |
| G2 | 13.1 | 2.14 | 0.291 | 0.0369 | 0.00446 | 0.00052 |

- G2's 13.1 at k = 10 is reproduced (13.12) when the j ≥ 3 formula is also used at j = 1, 2. That is a valid but looser bound.
- **Fix:** 8.00, with k·bound/log k = 34.8 at k = 10.
- With the stated j ≤ 2 values, sup_{10≤k≤10⁷} k·bound/log k = **47.1, at k ≈ 60**; the limit is ≈ 34–37 as k → ∞. So C_E = 57 holds with room (with the looser j ≤ 2 terms the maximum is 56.98, at k = 10).

**Against my Δ numerics:**
- Δ₃, Δ₄, Δ₅ ≥ 0.0127, 0.0030, 0.00075 (lower bounds).
- Theorem E's series at k = 3, 4, 5 is 10.1, 9.7, 9.4, which is trivial (> 1).
- So there is no contradiction. Theorem E gives explicitness, not sharpness: the true Δ_k is ~10³ times smaller at small k.

## EFFECTIVITY trace claims

**Bourgain–Chang never used in Theorems 1–4: SOUND.**
- In the bundle, Bourgain–Chang appears only in SLL.md §3–4 (pointwise routes: G1's Q2 and the periodic-moduli remarks).
- Theorems 1–4 use (E1)–(E4), Lemma 1, Parseval, Cantelli and the fundamental lemma. Theorem 3 part 2 also uses SLL §2, i.e. the subgroup atom lemma.
- Caveat: that the atom lemma itself rests on Bourgain–Glibichuk–Konyagin and flattening, not on Bourgain–Chang, is taken from EFFECTIVITY's §2 table. report.md is not in the bundle.

**K_univ only in the two "a.s./almost all" corollaries: GAP (wording).**
- OC_DENSITY Theorem 3 part 2 is stated for k ≥ K₀ := max(K_univ, K₅), with exceptions ≤ εX. This contradicts the table row "Thm 3 part 2: K_univ? no".
- **Fix:** state part 2 for k ≥ K₅ with exceptions ≤ (π_cov(k) + ε)X. K_univ then enters only to set π_cov = 0, making this a third corollary. Alternatively, mark the row "yes".
- Everything else in the trace matches the text: Thm 1, Thm 2's identity, Thm 3 part 1 and Thm 4's identity use no K_univ.

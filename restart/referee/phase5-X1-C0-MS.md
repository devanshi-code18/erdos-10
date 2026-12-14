# Referee report: X1 on Erdős #10, phase 5 (private)

Sources:
- X1 claims (1)–(2): an internal note.
- X1 claim (3): an internal note.
- Barriers: an internal note.
- Paper v23 (source [internal]): barriers.tex, Theorems S, S′, S″ and Problem MS♮.
- Earlier referee: [internal].

I re-derived every step of each proof below. External inputs are taken as stated:
- BGK (prime field);
- Bourgain's arbitrary-modulus bound. Checked against Kim, arXiv 1509.03768, Theorem 2.3: |H| > n^ε gives max over (m,n)=1 of |Σ_{a∈H} e(ma/n)| < n^{−δ}|H|;
- Bourgain–Chang for few prime factors;
- Brun–Titchmarsh;
- the project's atom lemma and head floor (5), both refereed SOUND.

Numerical check of barrier (b): an LP in the independent benchmark (scipy).

## Verdicts

| claim | verdict |
|---|---|
| (1) Head dimension one, C₀ = 1: c_K V(P) ≤ U(G_z) ≤ C′_K V(P) | **SOUND** (complete model; transfers to the box by the S′ sandwich) |
| (2) Common-period case of MS♮ (both laws, with tail independence) | **SOUND**, but of limited scope: such families have negligible reciprocal mass. The case already follows from S″'s absolute union bound. |
| (3) Complete-model MS′ (F3's relative MS, G = head-survivor event) | **SOUND** |
| (a) Barrier: common-period gluing | **SOUND** (method barrier; quantitative form of the paper's single-modulus barrier) |
| (b) Barrier: no o(1) gap at fixed level | **SOUND**. MS♮(ii) as stated is unattainable and must be weakened to a fixed gap. |

## (1) C₀ = 1: SOUND

Structure:
- **One-step estimate.** U(G_z) = U(G₀)·V(P_new)·(1 + O((log z)^{−2})), where:
  - z₀ = exp(√log z);
  - G₀ is the old head (orders ≤ z₀);
  - P_new are the primes with orders in (z₀, z].
- **Iteration.** Apply the step along t ↦ √t, where t = log z. Then Σ t_k^{−2} converges.
- **Base.** Orders ≤ exp(t*) leave finitely many primes. U(G_base) ≥ (log 3e^{t*})^{−C₀} by (5).

Checks of the one-step estimate:
- **Lower bound** (MS′ local deletion; old head as G₀, which satisfies the hypothesis of MS′ with c′ = 1/2 by (5)):
  - Sparse new primes: hit mass O(z₀^{−2}), reciprocal mass O(z₀^{−8}).
  - Bad dense new primes (Y-smooth part > √d): Rankin gives exp(−(log z)^{1/2}/(2B log log z)), smaller than any power of log z.
  - Relative error ≪ (log z)^{2+C₀/2−B}(log log z)². This is O((log z)^{−2}) for B ≥ C₀/2 + 5.
- **Upper bound.**
  - Removing old sparse tests of order > Y enlarges the survivor event at cost O(Y^{−2}). Relative to U(G₀) ≥ (log z)^{−C₀/2} this is negligible. After the removal, every test touching I(q) is dense.
  - U(E∩B_q) ≥ U(F∩B_q) − U((F∖E)∩B_q) ≥ a_q U(E) − Σ_{p deleted} U(B_pB_q), with a_q = 1/q − C/q². This uses the two-sided BGK estimate on every outside fibre and U(F) ≥ U(E).
  - U(B_pB_q) ≪ 1/(pq) by the two-prime Fourier rule (1). Check: conductor m | pq, subgroup ⟨2⟩ mod m of order ≥ max d ≥ m^{1/20}, Bourgain at a fixed exponent, and the error Σ_m m^{1−Kν} is bounded.
  - Brun–Titchmarsh bounds the deleted sum by q^{−1}(log z)(log log z)/Y.
  - Iterating x_i ≤ (1 − a)x_{i−1} + e_i gives the same relative error.
- **Uniformity.** The constants depend only on K, B and C₀, not on z, the prime sets or the targets. The base constant depends on t* only.

Remarks:
- The constants c, C′ can be made independent of K above a fixed K₁, since the claim is uniform in targets. Condition on the extra coordinates, as the paper does for C₀.
- Box version: the S′ Bazzi–Razborov sandwich with error (log H)^{−3}, and transfer cost H^{−1+o(1)}, is o(V(P_head)), since V ≫ (log H)^{−c′} with c′ < 1/3. So the box head survival is also ≍ V(P_head).
- Consequences for the paper:
  - Theorem S's condition c < 1/C₀ becomes c < 1, i.e. any fixed c < 1.
  - Theorem S′'s c′ < min(1/3, 1/C₀) becomes c′ < 1/3.
  - MS♮(i)'s head part, the "decisive" quantitative gap 3 of the S′ report, is removed. The floor now has the same order 1/log H as the absolute big-prime loss, which is beaten by choosing L, A′ large.

## (2) Common-period case: SOUND, limited scope

- The mass bound is correct. With g = gcd(d_q, D) > √Z and u ≤ √Z: λ ≪ (1 + log H)² Σ_{g|D, g>√Z} 1/g. Rankin at σ = 1/log Y₀ (Y₀ = (log H)^{C+2}) bounds this by exp(−(log H)^{c′}/O(log log H)). The factor from the ≤ log D/log 2 primes ℓ > Y₀ is bounded.
- The weights w⁺ = 1 and w⁻ = 1 − Σ1_{B_q} have level ≤ H^{bη} < H^{1/2−ε}.
- (i) and (ii) follow from (1) and λ = o(Π).
- (iii): L(G∩A_J) = L(G)/N_J + O((log H)^{−3} + H^{−c})/N_J. This uses the head sandwich and Bourgain–Chang on each monomial cell.
- Joint bound L(B_q∩A_J) ≪ 1/(qN_J) in the box:
  - For q ≤ H^{η/2}, condition modulo d_q.
  - For q > H^{η/2}, apply Bourgain–Chang directly to qN_J, with ≤ r+1 prime factors and all local orders ≥ H^{η/20}.
  - This correctly covers tail orders dividing 2D, because the weights have degree 1.
- **But:** because λ = exp(−(log H)^{c′}/O(log log H)), these primes are removable absolutely in the box exactly as the sparse middle primes are in S″: Pr_box(B_q) ≤ (1 + d_q/E)^K·O(1/q) ≤ 2^K·O(1/q), so the total is ≪ 2^Kλ = o(δ₀η). So this case needs neither (1) nor weights. What it gives is an extension of S″: dense middle primes with d_q/gcd(d_q, D_i) ≤ √Z for one of ≤ (log H)^L periods D_i with log D_i ≤ (log H)^C are harmless. It does not touch the real case, where the dense middle has mass up to (1 − c′)log log H.

## (3) Complete-model MS′: SOUND

Each step checked:
- **Bad primes.** d = s·m with s the Y-smooth part, s > √d. This gives (1 + log T)² Σ_{s>√Z smooth} 1/s, and Rankin bounds it below every power of 1/log H.
- **CRT blocks.** These are independent, and B_p depends only on blocks with ℓ | d_p.
- **Good q.** On every fibre of the blocks outside I(q), 2^{a_j} is uniform on a coset of ⟨2^{s_Y(d_q)}⟩, which has order R_Y(d_q) ≥ √d_q > q^{1/20}. BGK then gives probability ≤ 1/q + C/q².
- **Deletion step.** E ⊆ F, F is outside-measurable, and U(F) ≤ U(E) + D_q. Hence U(E_i) ≥ (1 − b)U(E_{i−1}) − b·D_q.
- **Touching weight.** W_ℓ ≪ (1 + log log X)/(ℓ − 1) for dense primes (Brun–Titchmarsh) and ℓ^{−3} for sparse primes (atom lemma; ≤ d primes of order d). |I(q)| ≤ log T/log Y.
- **Error budget.** The total additive error ≪ (log H)(log log H)²/Y = o((log H)^{−c′C₀−1}) for B > c′C₀ + 2.

So F3's relative MS, which the earlier report called well-posed and open, is now a theorem in the complete model. X1's upper recurrence in (1) also makes it two-sided. Combined with (1): U(G ∩ avoid Q′) ≍ V(P_head ∪ Q′) for every admissible head and dense middle set, in the complete model.

## (a) Gluing barrier: SOUND

- Q* = {Z³ < q ≤ H^v, d_q > Z, q < d_q^b} has cost ≪ H^v log H = o(H).
- Its mass is (1 − c′)log log H + O(1). Failures in each dyad have mass ≪ (Z² + x^{2/b})/(x log x), from the product of primes of order ≤ D dividing Π_{d≤D}(2^d − 1).
- Each block (log L ≤ (log H)^C, near-period d/gcd(d, L) ≤ √Z) has mass ≤ exp(−(log H)^{c′}/(3(C+2)log log H)), by the same Rankin computation as in (2).
- So covering any fixed fraction of the mass needs exp(Ω((log H)^{c′}/log log H)) blocks.

This sharpens the paper's refereed single-modulus method barrier (many blocks, near-periods allowed). It is a barrier to one method, not to MS♮.

## (b) Fixed-level aperture barrier: SOUND

- **Band.** Q = dense middle primes in (H^u, H^v], v/u = 17/16. It has mass λ₀ = log(17/16), and it is admissible for v < η.
- **Degree.** Level H^a weights have degree ≤ m = ⌊a/u⌋ in x_q = 1_{B_q}.
- **Patterns occur.** Every hit pattern of weight ≤ m+1 occurs with probability ≥ p_S/2, by (5): Bourgain arbitrary-modulus mixing for ≤ m+2 primes, K large, plus a union bound with λ < 1/8.
- **Finite difference.** For every (m+1)-set T, Σ_{S⊆T}(−1)^{|S|}w(S) = 0 for degree-≤m polynomials, while the same sum is 1 for F. Since g± ≥ 0, this gives Σ_{S⊆T} g±(S) ≥ 1. Weighting by p_T gives E_U g± ≥ λ₀^{m+1}/(2(m+1)!) + o(1).
- **Contradiction.** With an empty head, MS♮(ii) would force E(w⁺ − w⁻) = o(1).

LP check, independent benchmark (60 Bernoulli coordinates, exact optimal symmetric sandwiches): the best gap at degree m is positive and above X1's bound:

| λ | m = 1 | m = 2 | m = 3 | m = 4 | m = 6 |
|---|---|---|---|---|---|
| 0.0606 | 6.0e−2 | 1.7e−3 | 3.3e−5 | 4.7e−7 | 4.7e−9 |
| 0.3 | 0.30 | 4.3e−2 | 4.1e−3 | 2.8e−4 | 7.0e−7 |

The gap decays superexponentially in m (fundamental-lemma behaviour). So a small fixed gap is possible and an o(1) gap at fixed m is not.

## Should MS♮ be weakened? Yes. Does the fixed-gap version still give NC_K? Yes, with an explicit κ.

Replace (ii) by

(ii_κ) E_U[1_G w⁺] ≤ (1 + κ)·E_U[1_G w⁻] + κ·Π, with Π = Π_{P_head ∪ Q′}(1 − 1/q),

for a fixed κ ≤ κ₀(η) := c·η²/(4(C′ + 1)). Here:
- c is the floor constant in (i);
- C′ is an upper constant with E_U[1_G w⁻] ≤ C′Π;
- both are now available independent of η and K: (i) from (1) + (3), and C′ from (1) plus the upper recurrence.

Keep (i) and (iii) as they are; allow K = K(η) as in S′.

Sufficiency (the Bonferroni step of the earlier report's §3(d), redone):
- Use odd r. Even depths use the lower bound 1_Mid ≥ w⁻; odd depths use the upper bound 1_Mid ≤ w⁺.
- With S_e, S_o the even and odd elementary symmetric sums of 1/q over the tail, S′'s own estimates give S_e − S_o ≥ (7/8)η and S_o ≤ (1 + o(1))/(2η).
- Survivors (complete model, before T2) ≥ E[1_G w⁻](S_e − S_o) − κ(E[1_G w⁻] + Π)S_o − o(Π) ≥ Π(7cη/8 − κ(C′ + 1)/(2η)) − o(Π) ≥ (3/4)cηΠ.
- Box transfer at level H^{1/2−ε} costs ≤ KD²/E, as before.
- Πη ≍ 1/(b log H). The absolute T2 loss (A/A′ + 2A/L)/log₂H is made ≤ cηΠ/4 by choosing A′, L ≥ C·A·b/c.
- S″'s sparse cost is negligible.

So MS♮ with (ii_κ), κ ≤ κ₀(η), plus S″, gives NC_K.

Barrier (b) does not block this: at level H^{1/2−ε} and middle top H^{bη}, the benchmark gap is ≈ e^{−s} with s = (1/2 − ε)/(bη). That beats η² for small η.

## What (1)–(3) give toward NC_K

- **Proved (complete model):**
  - A dimension-one head floor, C₀ = 1, two-sided and uniform in targets. Also in the box, via the S′ sandwich.
  - The relative MS′ for arbitrary admissible dense middle sets, two-sided. Together: U(G ∩ avoid Q′) ≍ V(P_head ∪ Q′). This is MS♮(i) without the weights.
- **Proved (box):** an S″ extension to dense middle primes near a polylogarithmic number of polylog-size common periods. Theorems S and S′ improve as stated in (1).
- **Still open:**
  - A box statement for general dense middle sets. The avoidance event has period lcm(d_q) ≫ H, so complete-model results do not transfer. One needs level-H^{1/2−ε} weights with a fixed small gap (ii_κ).
  - Their tail independence (iii) for weights of unbounded degree: products of up to (log H)^{1−c′} middle primes, beyond Bourgain–Chang's bounded-factor range. This is exactly the CL/HS core.

NC_K is not proved. Its only remaining input is now a fixed-gap, level-H^{1/2−ε} sieve for the dense middle primes with joint tail control. The quantitative obstruction is gone.

## Suggested paper edits

1. Replace "(i) … only numerical evidence" with X1's dimension-one theorem, citing (1) and noting this referee's pass.
2. Update the ranges of Theorems S and S′ as above.
3. Rewrite Problem MS♮(ii) as (ii_κ) with κ ≤ cη²/(4(C′+1)).
4. Add Barrier (b) as the reason for the fixed gap.
5. Add the common-period extension as a corollary of S″ (absolute removal).

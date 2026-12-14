# Hostile referee: subgroup atom lemma (paper v24, sections/congruence.tex, Lemma `lem:atom`), 14 Dec 2026

**Verdict: SOUND. I could not break it.** No gap and no counterexample. The small-d (sparse, p ≥ d^{2A+2}) branch is a correct sum-product flattening argument. Being stronger than the published subgroup-energy bounds contradicts nothing, because it lives in a different range of k and d (§3). Exact numerics in the critical middle regime agree with it (§4). Two cosmetic nits are noted (§2).

Location checked: v24 TeX, Lemma `lem:atom` and its proof (congruence.tex, lines 5–47). I did not consult lean/INVENTORY.md; the lemma has a paper proof, which is what I refereed.

## 1. What is claimed, restated
- For every A > 2 there are an even K_A and a constant C_A such that the following holds for every odd p, every subgroup H < F_p^* of order d ≥ 2, every even K ≥ K_A and all cosets: every atom of X_1 + … + X_K is ≤ 1/p + C_A·d^{−A}. If p ≥ d^{2A+2}, the 1/p term may be dropped.
- By Hölder and Parseval this reduces to ‖μ^{*m}‖_2^2 = T_m(H)/d^{2m} ≤ d^{−A} at m = m_A, with T_m the m-fold additive energy. So the sparse branch says: T_{m_A}(H) ≤ d^{2m_A − A} whenever p ≥ d^{2A+2}, with m_A = 2^{⌈(A−1)/(2δ)⌉} and δ = δ(A) tiny.

## 2. Line-by-line check of the sparse branch
- **Reduction (Hölder, permutation of F_p^* by t ↦ x_i t, monotonicity in K):** correct.
- **L ≥ d:** ‖ν‖_∞ ≤ ‖μ‖_∞ = 1/d. Correct.
- **Step 1 (truncation):** ‖ν_low‖_2^2 ≤ d^{−4δ}‖ν‖_2^2 and ‖ν_high‖_1 ≤ d^{−4δ}. Young's inequality bounds each of the 8 non-(mid,mid) terms by ≤ d^{−2δ}‖ν‖_2.
  - Nit: the text's "2d^{−2δ}‖ν‖_2 in total up to a factor 4" is loose wording. The bound is 8d^{−2δ}‖ν‖_2, so the conclusion ‖ν_mid*ν_mid‖_2 ≥ ½d^{−δ}‖ν‖_2 for large d is unaffected.
- **Step 2:** E(U) ≥ d^{−18δ}L³/4 and Ld^{−6δ}/4^{1/3} ≤ |U| ≤ Ld^{4δ}, so K′ ≤ 4d^{30δ}. Polynomial Balog–Szemerédi–Gowers then applies. Correct.
- **Step 3:** U is H-invariant (μ, hence ν, is invariant under multiplication by H). Σr = dn and Σr² = dΣ_g|B∩gB|, so by Cauchy–Schwarz at least dn/(2|U|) elements g satisfy |B∩gB| ≥ n²/(2|U|). The Ruzsa triangle inequality with intermediate set B∩gB gives |B − gB| ≤ 2|B−B|²|U|/n². Hence |S| ≥ d^{1−O(δ)}. Correct.
- **Step 4 (field operations):** Ruzsa covering gives −aB ⊂ X_a + B − B with |X_a| ≤ R. Then (a+b)B ⊂ aB + bB, Plünnecke gives |3B − 2B| ≤ D^5 n, and the product and inverse cases follow from the Ruzsa triangle inequality. Losses are polynomial. Correct.
- **Step 5 (scalar growth):**
  - Dichotomy: either R(S) = F_p, giving p ≥ n² eligible scalars since n ≤ d^{A+4δ}, or some ξ ∈ R(S) has ξ+1 ∉ R(S). The latter holds because 0 ∈ R(S) and closure under +1 would force R(S) = F_p.
  - Injectivity of (s_1, s_2) ↦ s_1 + (ξ+1)s_2 gives |S′| = |S|².
  - The number of rounds is bounded by log_2(4A+8), independent of δ and of p.
  - Nit: "three operations" should be four. Harmless.
- **Step 6:** Σ_s(collisions(s) − n²) = n^4 − n² over all s (each quadruple with y ≠ y′ fixes exactly one s). With |Λ| ≥ n², some s has ≤ 2n² collisions, hence |B − sB| ≥ n²/2 > d^{C′δ}n. The scalar s = 0 has n³ collisions, so it is never the one picked. Correct.
- **Iteration:** each doubling multiplies L by > d^{2δ}; at most (A−1)/(2δ) doublings. δ depends only on A, and small d is absorbed into C_A. Correct.
- **The only non-standard feature, also correct.** Flattening stops at L = d^A. So the scalar set S ⊂ H is always ≥ |B|^{1/(A+O(δ))}, and the number of sum-product rounds is bounded in A alone. The only arithmetic input is p ≥ n². This is why no lower bound |H| ≥ p^δ is needed, unlike Bourgain–Glibichuk–Konyagin (BGK). I agree with G1's read (an internal note).
- **Dense branch (p < d^{2A+2}):** BGK at δ = 1/(2A+2), with |μ̂(t)| ≤ Cp^{−η_A} and K_Aη_A > A. Correct.

## 3. Why it is stronger than the published bounds without contradicting anything
- **Published bounds.** Heath-Brown–Konyagin E(H) ≪ d^{5/2}, Shkredov E(H) ≪ d^{32/13}, and the higher-energy bound T_k ≪ d^{2k − 2 + 2^{1−k}} (k = 3 gives d^{4.25}).
  - These are fixed-k bounds, uniform for |H| up to about p^{1/2} (or p^{2/3}).
  - There the trivial lower bound T_k ≥ d^{2k}/p equals d^{2k−2} at d ≈ p^{1/2}, so exponent 2k − 2 cannot be beaten uniformly.
- **The lemma** asserts T_k ≤ d^{2k−A} only at the single huge k = m_A, and only for d ≤ p^{1/(2A+2)}.
- **Every known lower bound in that range is consistent:**
  - d^{2k}/p ≤ d^{2k−2A−2};
  - (2k−1)!!·d^k (± matchings, d even), which is ≤ d^{2k−A} as soon as k > A and d is large;
  - additive structure (short APs or GAPs) is impossible: a nontrivial subgroup cannot sit in an interval or AP of length < √p, and √p ≥ d^{A+1} > |B|.
- **Characteristic-0 analogue.**
  - For p > (2k)^{φ(d)}, relations among elements of H lift to vanishing sums of d-th roots of unity.
  - By Mann's theorem (minimal vanishing sums have boundedly many shapes, each with ≥ 2 terms), T_k(μ_d) ≤ C_k·d^k.
  - So the lemma holds there with K_A = 2A + 2. The flattening branch interpolates this into the middle range.
- **No exponential-sum claim.** H-invariance gives d|μ̂(t)|^{2m} ≤ p·d^{−A}, which is vacuous when p ≥ d^{A+1}. So the lemma is consistent with Lemma M (|μ̂| close to 1 at Mersenne moduli) and with every lower bound for incomplete sums.
- **Bourgain–Konyagin–Shparlinski-type bounds** for small subgroups (|H ∩ (H + a)|, product sets) are upper bounds, compatible with the lemma.

## 4. Numerics (own exact code, plus G3's survey)
- **My computation.** Exact T_3(H) for subgroups H of even order d, by sorting all d³ ordered 3-sums mod p.
  - Grid: d ∈ {20, 24, 30, 36, 40, 48, 54, 60, 72, 84, 90, 96, 120, 150, 180, 210}, four primes p ≡ 1 mod d each, with p ≈ min(d^8, 2.5·10^{18}).
  - So p ≥ d^{2A+2} for A = 3 (d = 210: p ≈ d^{7.9}). This is deep in the middle regime: e.g. d = 210 with log p ≈ 42, far below the lifting threshold 6^{48}.
  - Also d ∈ {20, …, 60} at p ≈ d^{4.5} (G3's regime).
- **Results.**
  - T_3/d³ ∈ [12.85, 15.44], tending to 15 as d grows: 14.99 at d = 120, 150, 180, 210. That is the 15 ± matchings; the maximum 15.44 is at d = 30 (extra order-3/order-5 relations).
  - The value is identical for all four primes of each d. So there are no accidental solutions at all: the energy equals its characteristic-0 value.
  - For even d, max_n r_6(n) = T_3 (at n = 0), so M_6 = T_3/d^6 ≈ 15·d^{−3}.
- **G3's survey** (81 primes p < 10^7, d ≤ 60): worst M_6·d³ = 33.6 (d = 54, p = 87211). With the 1/p term, the fitted C is 19.
- **The R′ = 6, A = 3 question:** the bound holds with C ≈ 34 on every case tested, and with C ≈ 15.5 in the p ≥ d^8 regime. It cannot hold at R′ = 6 for any A > 3 when d is even, since r_6(0) ≥ 15d³(1 − O(1/d)). This is consistent with the lemma, which needs K_A ≥ 2A + 2.
- **Caveat:** the lemma's actual K_A is astronomically larger than 6, so these numerics check the phenomenon, not the lemma at its own K_A.

## 5. Caveats (not gaps)
- **Ineffectivity in practice.** K_A = 2^{⌈(A−1)/(2δ)⌉+1}, with δ forced tiny by the BSG/Plünnecke exponents and the J_A-fold polynomial composition. Theorem R's K* is therefore astronomically large though finite and effective.
- **Novelty.** This is Bourgain-style "few scalars" flattening (cf. BGK; Bourgain–Gamburd). Stopping at L = d^A is the only twist, and it is valid. A literature version for small subgroups (e.g. Bourgain, Israel J. Math. 2009, on small multiplicative subgroups) may exist; I did not verify one.

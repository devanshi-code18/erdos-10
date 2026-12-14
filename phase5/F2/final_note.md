# Erdős #10, phase 5, agent F2. Feasibility verdict on (2c-i), the digital-Chowla HYPOTHESIS, and identity (2) for the referee

Private. Labels: PROVED, CHECKED, HYPOTHESIS.

## A. Feasibility of (2c-i): does the Sawin–Shusterman framework give O_ε? Verdict: NO.
The framework: Sawin–Shusterman, Annals 196 (2022), Theorems 1.1 and 1.3 (q a power of an odd prime p, q > 685090 p² for twin primes, q large relative to p and k for Chowla). The characteristic-2 version: Hexagon 2612.01091 (AI-assisted, Lean; q = 2^a > 4(2k)^{4k}/(2k−1)^{4k−2}; Berlekamp discriminant on fourth-power fibres).

Precise obstructions:
1. **The arguments are dilations, not shifts (main obstruction).**
   - Their mechanism restricts to fibres f = r + s^p. There the derivative is f′ = r′, independent of s, so μ(r + s^p) = χ_r(s + c_r) is a Dirichlet character in s; then come short character sums and Deligne. This needs every argument to be f + h_i with the same leading part, i.e. an additive shift (or a constant dilation).
   - O_ε needs ⟨M_S, M_T⟩ = Σ μ(h)μ(h′) over pairs with h′T^r = hS^r + u + t^L v (deg u < dh): agreement of h·S^r and h′·T^r on the middle coefficients.
   - On a fibre h = r + s^p, the second argument contains s^p·S^r/T^r. Its derivative involves s^p(S^r/T^r)′ ≠ 0 unless S^r/T^r is a p-th power. So μ(h′) is not a Dirichlet character in s and the fibre trick fails.
   - The exception, S and T supported on positions where S^r, T^r are p-th powers (in characteristic 2, squares: even positions only), is a 2^{−L} fraction of pairs and carries negligible weight.
2. **Uniformity over the family.** O_ε needs bounds uniform over about 2^{2L} pairs (S,T), with total weight Σ ε^{|S|+|T|} = (1+ε)^{2L}.
   - Their power saving is q^{−δn} with δ small (inversely proportional to p and k).
   - In a base-Q model the tilt's own ℓ¹ per digit also grows with Q (between 1 and Q; equal to Q for a tilt concentrated on one digit value). So no choice of Q is known to make a per-pair power saving beat the family weight without a new idea.
3. **Characteristic.** For q = 2 (the case that matches binary digits) no Chowla-type result exists. The characteristic-2 results need q = 2^a large and cover additive shifts only. Klurman–Mangerel–Teräväinen (2009.13497) handle fixed q but only logarithmic two-point Elliott at fixed shifts, and flag a separate low-characteristic issue for q a power of 2.

**Conclusion.** No existing F_q[t] correlation theorem applies. O_ε needs a new "Chowla along polynomial dilations, on average over the dilation family" input, even over F_q[t] with q large. So (2c-i) is not a 2–4-week job. I recommend not committing; this matches the coordinator's caution.

## B. Open problem for the paper (HYPOTHESIS): digital Chowla on average, over Z
Notation:
- N = 2^L, X ≍ N, 0 < q < 1/2, ε = 1 − 2q, s(q) = log2(1+ε²);
- w_q(n) = Π_{j<L} (2q)^{n_j}(2(1−q))^{1−n_j}, the binary tilt of mean 1 (n_j the binary digits of n < N);
- for a window J ⊂ [0, L) of digit positions, w_q^J is the tilt restricted to J (factors outside J set to 1).

**Hypothesis DC(q) (digital Chowla on average).** Fix q and δ > 0. For M N_0 ≍ X with X^{s(q)+δ} ≤ N_0 ≤ X^{1−s(q)−δ}, every middle window J = [⌈log2 M⌉ + C, L − C], and b_n = μ(n)1_{n∼N_0}:
  Σ_{n≠n′} b_n b̄_{n′} Σ_{m∼M} w_q^J(mn) w_q^J(mn′) ≪ M N_0 X^{s(q)} (log X)^{O(1)}.
- The left side is the off-diagonal after one Cauchy–Schwarz.
- The right side is the size of the diagonal: Σ_n |b_n|² Σ_m w(mn)² ≍ M N_0 2^{s(q)|J|}.
- Plain Chowla would be the case q = 1/2 (no tilt); DC asks for it on average against the middle-digit agreement kernel Σ_m w^J(mn)w^J(mn′).
- In F_2[t] the same statement is exactly O_ε of milestone 3 (identity C2 below), i.e. Möbius correlations along the Hankel relations "h S^r ≡ h′ T^r on the middle coefficients", averaged with weights ε^{|S|+|T|}.

**Hypothesis LD(q) (tilted level of distribution).** Σ_{d≤X^{1−s(q)−δ}} max_{n} |Σ_{m : dm∈(X/2,X]} w_q(n − dm) − (local main term)| ≪ X^{1−η}.

**Consequence (conditional implication; sketch in phase 3 §0.8: the GRH treatment of the structured parts and the Harman assembly are routine but not written out; Buchstab losses CHECKED numerically).** If DC(q) and LD(q) hold for some q < 0.23684, then f(n) ≤ (q + o(1)) log2 n for every n. That beats the record 0.23683776. Mechanism:
- The low-digit 2-adic and top-digit archimedean parts of w_q (excluded by the window J) are controlled by GRH for Λ/μ-type coefficients. This is the phase-3 decomposition C = G_2·G_∞·C_mid; GRH is a theorem now.
- DC gives Type II on [X^{s+δ}, X^{1−s−δ}], LD gives Type I.
- Harman's sieve then gives Σ_{p≤n} w_q(n − p) ≫ E[w_q]·n/log n. Its loss is ≈ 0.013 of the main term at q = 0.2368 and ≈ 0.19 at q = 0.22, so q ≈ 0.22 (about 78% ones) is in reach under the hypotheses.

**Evidence (CHECKED).**
- Type II with prime × μ coefficients follows the random model within ≈ 2× at q = 0.2368, for d = 12, 13, 14, in both Z and F_2[t]. There the Fourier-ℓ¹ method predicts nothing (ratio 19–37).
- Middle-window correlations C_mid match the random model (phase 3).
- The structured-point error data support the analogous H_UHL.

**Why it is not known.** Every available Type II method pays the Fourier ℓ¹ norm of the tilt, rate r*(q) ≈ 0.633 at q = 0.2368, and needs r* < 1/2. In F_2[t] the worst-case operator norm (full spaces) is within 0.03–0.06 per coefficient of the ℓ¹ bound. So DC must use the arithmetic of the coefficients (μ), not just their size.

## C. Identity (2), ready for the referee (PROVED; CHECKED numerically)
**Setting.** F_2[t]; dg, dh ≥ 1; L = dg + dh − 1; ε ∈ ℝ. For S ⊆ [0, L) put χ_S(f) = (−1)^{Σ_{i∈S} f_i} (f_i the coefficients of f, deg f < L), and w(f) = Σ_{S⊆[0,L)} ε^{|S|}χ_S(f). This is the tilt Π_{i<L}(1 + ε(−1)^{f_i}). The Hankel map H_S: F_2^{dh} → F_2^{dg} is (H_S h)_j = Σ_{l<dh} 1_S(j+l) h_l for 0 ≤ j < dg.

**Identity C2.** For every complex sequence (b_h)_{h∈F_2^{dh}}:
  Σ_{g∈F_2^{dg}} |Σ_h b_h w(gh)|² = 2^{dg} Σ_{S,T⊆[0,L)} ε^{|S|+|T|} ⟨M_S, M_T⟩,  where M_S(y) = Σ_{h : H_S h = y} b_h.

**Proof.**
1. deg(gh) ≤ L − 1, so w(gh) = Σ_S ε^{|S|}χ_S(gh) with no truncation.
2. (gh)_i = Σ_{j+l=i} g_j h_l, so Σ_{i∈S}(gh)_i = Σ_j g_j (H_S h)_j, i.e. χ_S(gh) = (−1)^{⟨g, H_S h⟩}.
3. Expand the square: Σ_g w(gh)\overline{w(gh′)} = Σ_{S,T} ε^{|S|+|T|} Σ_g (−1)^{⟨g, H_S h + H_T h′⟩} = 2^{dg} Σ_{S,T} ε^{|S|+|T|} 1[H_S h = H_T h′], by orthogonality of characters of F_2^{dg}.
4. Multiply by b_h \overline{b_{h′}} and sum over h, h′; group by the common value y = H_S h = H_T h′. ∎

**Corollary (PROVED).** For |a_g| ≤ 1 supported on g of degree < dg:
  |Σ_{g,h} a_g b_h w(gh)|² ≤ 2^{2dg} [ |Σ_h b_h|² + Σ_{S≠∅} ε^{2|S|}‖M_S‖² + Σ_{S≠T} ε^{|S|+|T|}⟨M_S, M_T⟩ ].
- The middle term is the diagonal. It is ≤ (1+ε²)^L‖b‖²·max_S(‖M_S‖²/‖b‖²), and ‖M_S‖² ≤ 2^{dh−rank H_S}‖b‖².
- The triangle inequality on the last term gives the Walsh-ℓ¹ bound (Σ_S |ε|^{|S|}‖M_S‖)².
- So random-model Type II via this route ⟺ O_ε.

**Numerical check (CHECKED).** dg = 4, dh = 5, q = 0.3 (ε = 0.4), random real b: the two sides agree to relative difference 7·10^{−15} (script in `ff/`, inline check, milestone 3).

## D. UHL⁺ variance, now through L = 30 (CHECKED, `huhl/uhl_var.py`)
| N | k | \|S_k\| | E\|r−r_w\|²/(\|S_k\|L ln 2), w = 7 / 13 / 23 | relative variance, w = 7 / 13 / 23 |
|---|---|---|---|---|
| 2^24 | 3 | 1771 | 0.77 / 0.73 / 0.65 | 0.0073 / 0.0069 / 0.0061 |
| 2^28 | 3 | 2925 | 0.93 / 0.87 / 0.78 | 0.0061 / 0.0058 / 0.0052 |
| 2^30 | 3 | 3654 | 0.98 / 0.92 / 0.80 | 0.0056 / 0.0052 / 0.0046 |
| 2^30 | 2 | 406 | 0.85 / 0.80 / 0.72 | 0.043 / 0.041 / 0.037 |
- The relative variance keeps falling, which is the density-1 mechanism.
- The slow rise of the normalized value is the expected W-model mismatch. The off-diagonal singular-series factors for primes p > w contribute ≈ c|S_k|²/w, and relative to the diagonal |S_k|L this grows like |S_k|/(wL). It decreases with w, as the columns show.
- So the data fit UHL⁺ with the full singular series (coefficient 1), the W-mismatch vanishing as w → ∞.

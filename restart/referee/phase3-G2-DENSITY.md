# Referee verdicts: G2 DENSITY.md (Erdős #10 phase 3)

**Input:** an internal note (g2/DENSITY.md, with SLL.md §2 and code/).

**How I checked:**
- Every deduction was re-derived by hand.
- I wrote independent code for every number:
  - brute-force checks of the identities on small prime sets;
  - orders ord_q(2) from my own factorisation;
  - S(Y) by a rearranged Möbius sum, validated against brute-force enumeration;
  - Δ_K by Gaussian periods (singles) and a CRT matrix-product formula (pairs), with no FFT, plus triples.

| item | verdict |
|---|---|
| 1. Theorem V, Lemma P, Lemma R | **SOUND** |
| 2. Corollary 1 (Var = Δ_K, Δ_K ↓ 0, Cantelli) | **SOUND** |
| 3. Corollary 2 for actual n | **SOUND and unconditional** for primes ≤ (log X)³. The extension to every prime of order ≤ log2 n is **SOUND given the subgroup atom lemma** (SLL §2, K_A; external to this bundle, uses no RH/GRH/UHL⁺); one small wording fix. |
| 4. Theorem F reduction and single-prime bound | **SOUND** as a conditional reduction. The single-prime bound is correct (I get the stronger (log Y)³/Y). The hypothesis is external: for K = 3 it is currently known only for Y ≤ 6. |
| 5. Numerics S(Y), Δ_2, Δ_3 | **REPRODUCED**. Δ_2 ≥ 0.054 needs the triple terms: singles plus pairs give 0.0538. |

## 1. Theorem V (exact variance identity). SOUND

Derivation:
- For fixed a, r − s(a) is uniform mod P, so E D = 1.
- E D² = V^{−2}E_{a,a′}∏_q(1 − ν_q/q), with ν_q = 1 if q | s − s′ and 2 otherwise.
- The ratio (1−ν_q/q)/(1−1/q)² equals 1 + h_q, with h_q = 1/(q−1) on q | x and −1/(q−1)² otherwise. This matches h_q = −(q−1)^{−2} + q(q−1)^{−2}·1_{q|x}.
- h_q has mean 0 and Fourier coefficient (q−1)^{−2} at every ξ ≠ 0. By the CRT, ∏_{q|e}h_q = c_e·Σ_{supp ξ=e} e(ξx/e).
- For i.i.d. a, a′ with independent coordinates, E e(ξ(s−s′)/e) = |φ_e(ξ)|^{2K} ≥ 0.

Brute-force check (r over Z/P, a over (Z/lcm)^K, against the formula):

| Q | K | E D² − 1 | formula |
|---|---|---|---|
| {3, 5, 7} | 2 | 0.048599054784 | 0.048599054784 |
| {3, 5, 7, 11} | 2 | 0.049049804687 | 0.049049804688 |
| {3, 5, 7, 13} | 3 | 0.011782722345 | 0.011782722345 |
| {5, 7, 11, 13} | 2 | 0.009690051844 | 0.009690051844 |

**Lemma P.**
- Σ_ξ|φ_e|² = e·Σ_r μ(r)² = e/T_e for μ uniform on ⟨2⟩ mod e.
- Restricting to supp ξ = e and pulling out η_e^{2K−2} gives the e-term ≤ c_e·η_e^{2K−2}·e/T_e.
- c_e·e = ∏q/(q−1)² ≤ ∏1/(q−2) = w(e), because q(q−2) ≤ (q−1)². ✓ (for K ≥ 1)

**Lemma R** (cited from report.md; I re-derived it by Erdős's proof of Romanoff's theorem):
- Every e with T_e = l divides 2^l − 1.
- So A(x) := Σ_{T_e≤x} w(e) ≤ ∏_{q | ∏_{l≤x}(2^l−1)}(1 + 1/(q−2)).
- That product has at most x² prime factors, so A(x) ≪ log x.
- Partial summation then gives Σ w(e)/T_e ≪ Σ log x/x² < ∞. ✓

## 2. Corollary 1. SOUND

- **Martingale:** D_z is a martingale in z. Refining P by new primes q, independent residues by the CRT, gives E[D_{z′} | r mod P_z] = D_z.
- **L² bounded:** E D_z² = 1 + (partial sum of nonnegative terms) ≤ 1 + Δ_K.
- Hence D_∞ exists a.s. and in L², and Var D_∞ = lim Var D_z = Δ_K.
- **Δ_K ↓ 0:** each term is nonincreasing in K. It tends to 0 because |φ_e(ξ)| = 1 forces ξ·1 ≡ ξ·2 (mod e), i.e. ξ ≡ 0. The K = 1 terms dominate, with Σ ≤ Σw(e)/T_e < ∞.
- **Cantelli:** since D_∞ ≥ 0 and E D_∞ = 1, P(D_∞ = 0) ≤ P(D_∞ − 1 ≤ −1) ≤ Δ_K/(1+Δ_K). ✓

**Caveat** (G2 states it too): Cantelli needs an upper bound on Δ_K, and the numerics give only lower bounds. The only explicit upper bound is Δ_K ≤ Δ_1 ≤ Σw(e)/T_e = S(1) ≈ 0.937, and even that is a truncated numeric value, not a proved bound. No explicit covering-density bound follows yet.

## 3. Corollary 2 (actual n). SOUND, unconditional for primes ≤ (log X)³

**Moments.**
- The fundamental lemma applies: dimension 1 for the first moment, sifting density ν_q ∈ {1, 2} (dimension ≤ 2) for the second. Here z = (log X)³ and the level is D = X^{1/2}.
- So s = log D/log z → ∞, the remainder is ≪ Σ_{d<D}2^{ω(d)} ≪ X^{1/2+ε}, and the main term is ≫ X/(log log X)².
- Both moments therefore equal the uniform-mod-P moments times (1+o(1)), uniformly in s and s′. Only sieve theory is used, no L-function input.

**Box law.**
- n − s(a) ≥ 3X/4.
- |φ^box_e − φ_e| ≤ 2T_e/H.
- Uniformly, term^box_e ≤ c_e·e·max_r μ_box(r) ≤ w(e)(1/T_e + 1/H). Σ_{e|P}w(e)/H ≪ log log X/log X = o(1).
- Dominated convergence on (term^box_e − w(e)/H)⁺ ≤ w(e)/T_e then gives limsup Var_n D_X ≤ Δ_K.
- Chebyshev: #{D_X < 1/2} ≤ (4Δ_K + o(1))X. ✓

**Unconditional:** yes. Nothing beyond the fundamental lemma and Lemma R is used.

**Extension (K ≥ K_4).**
- Conditioning on survival at primes ≤ (log X)³ gives density ≤ 2/V ≍ log L relative to the box law, so C′ = 1 in SLL §2. A > C′ + 3 = 4 then explains "K_4".
- SLL §2 covers q > L^{2+δ}; with δ < 1, L^{2+δ} < (log X)³ for large X, so the two ranges overlap.
- The bound is uniform in n, since atoms are uniform in the target.
- The result is ≥ V/2 − o(V) ≥ V/4. ✓ It uses no RH, GRH or UHL⁺, but it depends on the refereed subgroup atom lemma (report.md), which is not in this bundle; I did not re-check it.

**Wording fix:** SLL §2 is stated for orders ≤ L = ⌊log2(n/6)⌋, while the claim says "order ≤ log2 n". Orders in (L, log2 n] number O(1).
- Steps 3–4 of SLL §2 go through verbatim with L′ = ⌈log2 n⌉.
- For orders above H, the box law is uniform on H distinct points of the subgroup, so it is dominated by (d_q/H)·(uniform on the subgroup), with d_q/H ≤ 1 + o(1).
- Fix: say "SLL §2 with L′ = ⌈log2 n⌉" and "odd primes".

## 4. Theorem F (density zero ⇐ S(Y) → 0). SOUND as a reduction

**Steps:**
1. Head survival depends only on a mod M, because d_q | M for head primes. If a surviving β exists, survival has probability ≥ M^{−K}, so μ_{r₀} is well defined.
2. D_z factors exactly as (head factor) × D_tail,z, and the limit D_∞ factors the same way. E_{r_tail}D_tail = 1, because the tail residues are independent of r₀ by the CRT.
3. The variance identity holds with |ψ_e(ξ)|², where ψ_e(ξ) = E_μ e(ξs(a)/e) is the transform of the sum (not a K-th power: under μ_{r₀} the coordinates of β are dependent). It is nonnegative because a, a′ are i.i.d.
   - Notation fix: "verbatim with φ_e replaced by ψ_e" should read "with |φ_e|^{2K} replaced by |ψ_e|²".
4. Given β, 2^{a_i} mod e is uniform on 2^{β_i}⟨2^M⟩, of size t_e = lcm t_q. Then |ψ_e|² ≤ E_β|ρ₁(β₁, ξ)|² by Jensen, using |ρ_i| ≤ 1, and Σ_ξ|ρ₁|² = e/t_e by Parseval on the coset. So Var D_tail ≤ S(Y), which is finite because S(Y) ≤ M·Σw/T_e.
5. Cantelli applies for each r₀.

**Brute-force check of Var D_tail ≤ S** (every head class has a survivor in both cases):

| head (M) | tail | K | max over r₀ of Var | S |
|---|---|---|---|---|
| {3} (M = 2) | {5, 7, 11} | 2 | 0.0447 | 0.2721 |
| {3, 5} (M = 4) | {7, 11, 13} | 2 | 0.0110 | 0.1275 |

**Hypothesis (external).** The conclusion needs "every head class has a surviving tuple" at each Y used.
- For K ≥ K_univ this is "uniform congruence avoidance" (report.md; not in this bundle).
- For K = 3 it is known only for primes ≤ 10⁴ (SLL §1). Head(Y) ⊂ primes ≤ 10⁴ only for Y ≤ 6, where 2⁶⁰ − 1 has largest prime factor 1321.
- Y = 7 (M = 420) already brings in head primes 14449, 29191, 86171, 122921, ….
- So for K = 3, Theorem F currently gives only Pr(D^{(3)}_∞ = 0) ≤ S(6)/(1+S(6)) ≈ 0.117. That figure is not rigorous, because S(6) is a truncated numeric value.

**Single-prime bound. SOUND (I get (log Y)³/Y):**
- Primes q with d_q = d satisfy q ≡ 1 mod d, and there are at most d/log2 d of them, so Σ1/q ≤ (1 + log d)/d. Also w(q) ≤ 3/q.
- The term is ≪ (1 + log t)(1 + log g)/(t²g), with d = tg and g = gcd(d, M).
- Σ_{g|M}(1+log g)/g ≪ (log Y)².
- A prime ℓ ≤ Y dividing t forces ℓ^{v_ℓ(M)} | g, with ℓ^{v_ℓ(M)} > Y/ℓ. Hence (ℓ/Y)(log Y)²·(log ℓ)/ℓ², which sums over ℓ ≤ Y to ≪ (log Y)³/Y.
- Otherwise t > Y, giving (log Y)²·(log Y)/Y.
- Total: ≪ (log Y)³/Y ⊂ C(log Y)⁴/Y. ✓

**Multi-prime part:** correctly labelled HYPOTHESIS. S(Y) → 0 is not proved.

## 5. Numerics. REPRODUCED

**S(Y)** (my code: B = 2·10⁶, T = 2·10⁵; then B = 10⁷, T = 10⁶ for stability). The method was validated against brute-force DFS at B = 400, T = 60 (agreement to 10 digits).

| Y | 1 | 2 | 4 | 6 | 10 | 15 | 20 |
|---|---|---|---|---|---|---|---|
| S(Y), mine | 0.93667 | 0.39305 | 0.16718 | 0.13216 | 0.04952 | 0.03919 | 0.03022 |
| single-prime part, mine | 0.70890 | 0.33246 | 0.15124 | 0.12238 | 0.04771 | 0.03816 | 0.02956 |
| G2 | 0.937 / 0.709 | 0.393 / 0.332 | 0.167 / 0.151 | 0.132 / 0.122 | 0.0495 / 0.0477 | 0.0392 / 0.0382 | 0.0302 / 0.0296 |

At B = 10⁷, T = 10⁶ the values change by at most 4·10⁻⁵ (Y = 20: 0.03026). They are truncated sums of positive terms, i.e. lower values for the infinite S(Y), not certified upper bounds.

**Δ_K** (nonnegative terms, so these are lower bounds):

| K | singles q ≤ 2·10⁴ | pairs q_i ≤ 600, e ≤ 3·10⁵ (5723 pairs) | singles + pairs | + triples (16197, e ≤ 3·10⁵) |
|---|---|---|---|---|
| 2 | 0.043137 | 0.010666 | 0.053803 | **0.054516** |
| 3 | 0.010232 | 0.002312 | **0.012543** | 0.012686 |

- G2's table (0.04314 + 0.01067 = 0.0538; 0.01023 + 0.00231 = 0.0125) is reproduced to all digits.
- "Δ₃ ≥ 0.0125" holds from singles and pairs.
- "Δ₂ ≥ 0.054" does **not** follow from G2's singles and pairs (0.0538). It does hold once triples are added (0.0545).
- Fix: write Δ₂ ≥ 0.0538 (singles and pairs), or ≥ 0.0545 with triples.

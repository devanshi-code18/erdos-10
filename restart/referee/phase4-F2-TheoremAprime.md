# Referee verdicts: F2 final referee version, Theorem A′ (an internal note; bundle [internal])

Independent hostile referee, 2026-12-14. This version supersedes milestone 2 ([internal]); everything below refers to it. I wrote two certificates of my own:
- a float majorant with exact interval suprema and Collatz–Wielandt bounds;
- an exact one using mpmath interval arithmetic for sin with directed rounding, integer entries, and a rational check of LAM^K < 2. This is an independent route from F2's Taylor bounds.

**Overall: Theorem A′ is SOUND, given Dirichlet GRH (taken as given) and Vaughan's minor-arc bound.**
- Window: q ∈ [0.46677, 0.53323], uniformly, including complex tilts |arg z| ≤ C/√L.
- Two write-up fixes, neither affecting the theorem:
  - the LDP upper-bound sentence is false as written but trivially replaceable;
  - the endpoint slack needed by the LDP lower bound should be stated.

## (1) Lemma G: SOUND
Statement: Σ_{n≤x} Λ(n)χ(n)e(βn) = δ_χ·V(β) + O(x^{1/2}(1+|β|x)^{1/2}·log²(qx)).

- **Truncated explicit formula at T = x.** The remainder (t/T)·log² + log, integrated by parts against e(βt), costs O((1+|β|x)·log²). That is within the claim for |β| ≤ 1/2.
- **Phase.** f(t) = γ·log t + 2πβt has f′ = (γ + 2πβt)/t. f′ is monotone in t, as Kusmin–Landau needs, and the amplitude t^{−1/2} is monotone.
- **Stationary zeros,** γ ∈ [−4π|β|Y − 1, −2π|β|Y + 1]. There are ≪ (1 + |β|Y)·log of them.
  - The second-derivative test with |f″| = |γ|/t² ≍ |β|/Y gives each ≪ min(|β|^{−1/2}, Y^{1/2}). When |β|Y ≪ 1 the count is O(log) and the trivial bound applies.
  - Sum: ≪ (Y^{1/2} + |β|^{1/2}·Y)·log.
- **Other zeros.** |f′| ≥ Δ/(2Y) gives ≪ Y^{1/2}/Δ. With zero density log(q(|γ|+2)), the sum is ≪ Y^{1/2}·log².
- **Dyadic sum:** ≪ (x^{1/2} + |β|^{1/2}·x)·log² ≤ x^{1/2}(1+|β|x)^{1/2}·log².
- **Consequence for S(a/q + β):** the character expansion with τ(χ0) = μ(q) and |τ| ≤ √q gives the stated bound. Non-coprime n cost O(log q·log x).
- This is standard-type; I make no novelty claim for it.

## (2) Theorem A′ and the window: SOUND; endpoints reproduced exactly
**Step 1, with Q = N^{2/5} and Q′ = N^{3/5}.**
- Major arcs: √(q0·N)·(1 + N/(q0·Q′))^{1/2}·L² ≤ (√(QN) + N/√Q′)·L² = N^{7/10}·L².
- Other fractions in S_Q: ≪ Q·q0 + Q²·L ≤ N^{4/5}·L.
- Minor arcs (|β| ≤ 1/q0², so Vaughan applies): N/√Q + N^{4/5} + √(N·Q′) = N^{4/5}, times L^4.
- S_Q on minor arcs: separation needs Q < Q′/2, which holds; the nearest-fraction ordering then gives Q′ + Q²·L ≪ N^{4/5}·L.
- So sup|S − S_Q| ≪ N^{4/5}·L^4, and Step 2 needs r* < 1/5.

**Step 3.** Gallagher needs 2^{b1} ≤ 8·Q² = 8·N^{4/5} ≤ N. OK.

**Exact certificates, m = 14.** My mpmath-interval exact check and F2's exact_cert.py agree to 7 digits. Both pass.

| q | target | LAM | log₂ LAM | max h/min h |
|---|---|---|---|---|
| 0.53323 | 1/5 | 1.1486126 | 0.199892 | 2.236 |
| 0.52287 | 1/6 | 1.1223723 | 0.166551 | 2.675 |
| 0.55179 | 1/4 | 1.1891272 | 0.249903 | 1.826 |

- My exact check passes at q = 0.53326 and fails at 0.53328 (m = 14).
- Float bisection (m = 14) puts the crossings at:
  - r* = 1/5: q = 0.533266;
  - r* = 1/4: q = 0.551829;
  - r* = 1/2: q = 0.679646, mirror 0.320354.
- So F2's endpoints are valid and slightly conservative.

**Uniformity.** The monotonicity argument is correct: as |q − 1/2| grows, 4q(1−q) decreases, so |g_q| increases pointwise and M_q is entrywise monotone. Every other constant is monotone too: ρ4, the bound used on positions with ‖t‖ ≥ 1/5, and the prime-power exponent.

## (3) LDP consequence (written proof): SOUND, two fixable writing errors
**Upper bound: the sentence is false as written; the fix is trivial.**
- The text claims "the lower half-range contributes ≤ 2^{L−1} ≤ 2^{L·H(λ)}". But H(λ) < 1, so 2^{L−1} > 2^{L·H(λ)} for large L. (At λ = 0.53323, H = 0.99681, which fails for L > 313.)
- Fix: no primes are needed. #{n < 2^L : s₂(n) ≥ λL} ≤ z^{−λL}·(1+z)^L = 2^{L·H(λ)} by Chernoff over all integers.

**Lower bound: SOUND.**
- log((1 + z·e^η)/(1+z)) = λη + λ(1−λ)η²/2 + O(η³), since z/(1+z) = λ.
- With t = T = C1·√(L log L) and η = T/(Lλ(1−λ)):
  - the tail is ≤ L^{−C1²/(2λ(1−λ))}·(1 + o(1));
  - Lη³ → 0;
  - the ν-mean of s₂ is λL + O(1).
- Un-tilting costs z^{−T} and 1/(L log 2), giving 2^{L·H(λ) − O(√(L log L))}. The shift λ → λ + T/L is fine.

**Endpoint slack: state it.**
- The tilts z·e^{±η} and the shift λ + T/L correspond to q = λ + O(√(log L / L)). That lies beyond 0.53323 when λ = 0.53323.
- It is covered for L ≥ L0, because r* < 1/5 is certified at 0.53326 (my exact check) with the same monotonicity.
- So the claim holds on the closed window as stated, but needs this sentence, or a certificate at, e.g., 0.53326.

**Scope.** Exponent-level only, as stated. I did not check the exact extent of the Drmota–Mauduit–Rivat window it is compared with.

## (4) Complex tilts and the tilted CLT: SOUND, one accounting fix
- **Per-bit factors.** g_z(t) = (1−q) + q·e^{iφ}·e(t) = g(t + φ/2π), so |g(t + φ′)| ≤ |g(t)| + q|φ|.
- **Certificate.** The majorant for B_b^z holds with the same dyadic structure, and M′h ≤ (λ + 2qκ|φ|)h with κ = max h/min h ≈ 2.24.
- **Main term.** q′ ≤ 2 gives N·g_z(0)^{L−1}·2q·e^{iφ}. Its modulus ≍_C N, since |g_z(0)|^{L−1} = e^{−O(Lφ²)}.
- **Accounting fix.** "Gallagher part unchanged up to N^{o(1)}" is not by itself enough for an L^{−A} saving. The correct accounting is per level b1: the factor is (1 + O(|φ|))^{b1} = e^{O(C·b1/√L)}.
  - It is 1 + o(1) for D0 ≈ L^{A′}.
  - It is subexponential in b1 for larger D0, so the D0^{2r*−1} decay survives.
- **Pointwise part:** ‖2^jθ + φ′‖ ≥ 1/5 at the positions with ‖2^jθ‖ ≥ 1/4, and sup_{‖s‖≥1/5}|g| < 1.
- **CLT.** E_ν[e^{iφ·s₂}] = e^{iφ}·((1 + ρe^{iφ})/(1+ρ))^{L−1}·(1 + o(1)) for each fixed u = φ·σ_L, i.e. C = C(u). Lévy continuity then gives Φ(b) − Φ(a). The centering μ_L = Lq differs from the exact mean by O(1), which is irrelevant.
- **Unweighted local counts:** correctly left as HYPOTHESIS, with a sound description of the gap in moduli.

## (5) Obstruction claims (assessment only)
- **The r* < 1/2 wall.** My crossings are q = 0.320354 and 0.679646 (m = 14). F2's (0.32043, 0.67957) is the certified, slightly conservative version.
  - The sentence "r* < 1/2 fails already at q = 0.32043" is backwards. The certificate only fails to establish r* < 1/2 below 0.32043; the true crossing is at about 0.32035.
- **r*(0.2368).**
  - The majorant gives 0.63869 (m = 12), 0.63863 (m = 14), 0.63861 (m = 16).
  - A direct computation of B_b(0) gives local slope log₂(B_24/B_20)/4 = 0.6385.
  - So the true rate is about 0.6386, not 0.633 (0.633 is probably a finite-b average). The conclusion, well above 1/2, is unchanged.
- **"Every Type II method in the current toolbox needs r* < 1/2."**
  - Fair as a description of methods that pay the digit weight's Fourier ℓ¹ norm against at most square-root cancellation: circle method sup × ℓ¹, Maynard-type large sieve plus hybrid, and Mauduit–Rivat chains, which the tilt autocorrelation kills.
  - It is a heuristic about the toolbox, not a barrier theorem.
- The Maynard transfer (r* < 1/4 window [0.44821, 0.55179], no GRH) is correctly labelled HYPOTHESIS. Its endpoint is certified exactly (above).

## Reproduction
Scripts on the referee node:
- float majorant and bisection;
- exact mpmath-interval certificate;
- F2's exact_cert.py, rerun.

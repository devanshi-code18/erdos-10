# Referee verdicts: F2 phase 4, Theorem A (an internal note; bundle [internal])

Independent hostile referee, 2026-12-14. I wrote my own code for the certificate, the ℓ¹ growth and the L = 26 numerics.

**Overall: Theorem A is SOUND, conditional on GRH for Dirichlet L-functions.**
- In this setting GRH is reported proved: the bundle keeps the Lean FRO statement of 2026-11-21 and the MIT verification page, which lists GRH for primitive Dirichlet characters among the five checked theorems. I took this as given and did not verify it independently.
- One trivial sentence is missing: monotonicity in |q − 1/2|, which covers the whole window uniformly.
- Consequence 1 holds for λ ∈ [0.47713, 0.5). λ = 0.477 is outside.

## (1) Circle method: SOUND (given GRH)
- **Major arcs, q0 ≤ N^{1/3}.**
  - Expansion: e(an/q0) = φ(q0)^{−1}·Σ_χ χ(an)·τ(χ̄), with |τ| ≤ √q0 and τ(χ0) = μ(q0).
  - GRH gives ψ(t,χ) − δ_χ·t ≪ √t·log²(q0·t). Partial summation gives ≪ (1 + |β|N)·√N·L².
  - With |β| ≤ 1/(q0·N^{2/3}), the error is ≪ (√(q0·N) + N^{5/6}/√q0)·L² ≪ N^{5/6}·L².
  - In S_Q, the term (q0, −a) reproduces μ(q0)φ(q0)^{−1}·V(β). The nearest other fraction is at distance ≥ 1/(2q·q0), and Farey spacing handles the rest. That part is ≪ N^{2/3}·L.
- **Minor arcs.**
  - Vaughan's bound (N·q^{−1/2} + N^{4/5} + (Nq)^{1/2})·L^4 applies, since |β| ≤ 1/(q0·Q′) ≤ 1/q0². It gives ≪ N^{5/6}·L^4.
  - No fraction b/q with q ≤ Q lies within 1/(2q·Q′) of θ: otherwise Q′ ≤ q0/2 + q < Q′. So S_Q ≪ Q′·loglog + Q²·L.
- **Step 2.** The identity Σ_{n<N} f(n)·w(n) = Σ_h ŵ(−h/N)·F(h/N) is exact (inverse DFT on [0,N)). With Step 0 the total error is ≪ N^{5/6 + r*}·L^4.

## (2) ℓ¹ bound and r* certificate: SOUND (my recomputation agrees)
- Σ_h |ŵ(h/N)| = B_L(0). The identity B_b = 𝓛^b·1 holds: |g| is 1-periodic, so (k + v)/2^i mod 1 depends only on k mod 2^i.
- The majorant B_b(v) ≤ (M^b·1)_i for v ∈ I_i follows by induction: (k0 + I_i)/2 lies in a single level-m interval.
- **My certificate** (exact interval sup instead of Lipschitz: |g_q(t)|² = 1 − 4q(1−q)·sin²(πt) decreases in ‖t‖; Collatz–Wielandt bounds):

| m | r*(0.52287) ≤ | r*(0.52) ≤ | endpoint where r* = 1/6 |
|---|---|---|---|
| 14 | 0.166551 | 0.156139 | 0.522903 |
| 16 | 0.166506 | 0.156092 | 0.522916 |
| 18 | 0.166495 | 0.156081 | 0.522919 |

  - Lower and upper Collatz–Wielandt bounds coincide to 6 digits. The constant max h/min h is about 2.68.
  - F2's values (≤ 0.1666 at 0.52287, ≤ 0.1562 at 0.52) and endpoint 0.52287 are consistent with these and slightly conservative, because of the Lipschitz slack.
  - The margin at the stated endpoint is 1.2·10^{−4}.
- **The window is the true limit of this method, not slack.** Direct computation of B_b(0) at q = 0.52287 gives local slope log₂(B_24/B_20)/4 = 0.16639, matching the spectral bound.
- **Symmetry:** |g_{1−q}| = |g_q| exactly, so the window is [1 − 0.52287, 0.52287] = [0.47713, 0.52287].
- **Missing sentence (needed for "all q in the window" and for uniformity).** As |q − 1/2| grows, 4q(1−q) decreases, so |g_q(t)| increases pointwise. M_q is therefore entrywise monotone in |q − 1/2|, and the endpoint certificate (same h, λ, C) covers every q in the window uniformly.

## (3) Model term, level N^{1/3}: SOUND; saves L^{−A}
- Σ_n Λ_Q(n)·w(n) = N·Σ_{q′≤Q} μ(q′)φ(q′)^{−1}·Σ_b ŵ(b/q′). The formula ŵ(θ) = Π_j g(2^j·θ) is exact for all real θ.
- q′ = 1 and q′ = 2 give N − N·(1 − 2q) = 2qN.
- **Pointwise part.**
  - For j ≥ 1, the iterates 2^j·b/q′ have odd denominator q_o ≥ 3, so ‖·‖ ≥ 1/q_o.
  - Doubling while ‖t‖ < 1/4 reaches 1/4 within ⌈log₂ q_o⌉ steps.
  - |g| ≤ ρ4 = (q² + (1−q)²)^{1/2} when ‖t‖ ≥ 1/4.
  - Over q′ ≤ L^{A′} the total is D1·ρ4^{L/(A′·log₂L + 3)}, which is superpolynomially small.
- **Gallagher part.**
  - Spacing is 1/(4D0²), with 2^{b1} ∈ [4D0², 8D0²] ≤ N.
  - |ŵ| ≤ |F_{b1}|, and ‖F_b‖₁ = 2^{−b}·∫B_b ≤ C·2^{(r*−1)b} (substitution checked).
  - Bernstein in L¹ (degree < 2^{b1}) gives a block bound ≪ D0^{2r* − 1 + o(1)}. Summed over D0 ≥ L^{A′} this is ≪ L^{−A′(1−2r*)}. Choosing A′ large gives L^{−A}; this needs only r* < 1/2.
- **Prime powers:** N^{1/2 + log₂(2·max(q, 1−q))}·L ≈ N^{0.565}, negligible.

## (4) Large-deviation consequence: SOUND on [0.47713, 0.5)
- **Legendre transform.** The optimal tilt is z = λ/(1−λ), i.e. q = λ. Then −λ·log₂z + log₂(1+z) = H(λ) exactly, so the Chernoff upper bound gives 2^{L·H(λ) + O(log L)}.
- **Lower bound.**
  - Tilt at q slightly below λ, with η ≍ √(log L / L). The tilted log-MGF matches the binomial one up to a factor 1 + O(L^{−A}).
  - Exponential Chebyshev concentrates the measure in an O(√(L log L)) window below λL.
  - Untilting changes the exponent by O(L·η²) + O(√(L log L)·|log z|) = O(√(L log L)).
  - This needs Theorem A on a neighbourhood of q = λ. That holds because r* < 1/6 strictly at the endpoints, with uniform constants from the monotonicity note.
- **Range correction.** The range is λ ∈ [0.47713, 0.5), not [0.477, 0.5): λ = 0.477 needs r*(0.523) = 0.16695 > 1/6. The certified limit is about 0.47708.
- **What it is.** An exponent-level statement only, not an asymptotic count. I did not check the exact range of the Drmota–Mauduit–Rivat window it is compared with. Consequence 2 (window asymptotics via complex tilts) is correctly labelled HYPOTHESIS by F2.

## (5) L = 26 numerics: SOUND (reproduced)
- My sieve gives π(2^26) = 3,957,809, the known value.

| q | ratio | deviation |
|---|---|---|
| 0.45 | 0.999853 | −0.015% |
| 0.47713 | 0.999841 | −0.016% |
| 0.5 | 0.999875 | −0.012% |
| 0.52 | 0.999939 | −0.006% |
| 0.52287 | 0.999951 | −0.005% |
| 0.6 | 1.000571 | +0.057% |
| 0.742 | 1.001344 | +0.134% |

- So "within 0.13%" is right to rounding; the maximum, 0.134%, is at q = 0.742.

## Novelty
- To my knowledge, no prior statement of a tilted-digit prime number theorem of this kind exists, conditional or not. I did not do an exhaustive search.
- The method is a standard combination: GRH major arcs, Vaughan minor arcs, and a Mauduit–Rivat-style Fourier ℓ¹ bound for the digital weight, certified by a transfer operator.
- The window is tight for this sup × ℓ¹ structure with minor-arc exponent 5/6.
- Erdős #10 is unaffected: its frontier, q < 0.2368, is far outside the window.

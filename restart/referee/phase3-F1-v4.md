# Referee verdicts: F1 v4 (Dec 13, private)

Code and run output: an internal note.

| Item | Verdict |
|---|---|
| (1) Missing main terms at Q_c, and (i) not vacuous | SOUND. One added line recommended |
| (2) Lemma 3 (large sieve, 4Q² ≤ X) | SOUND |
| (3) Theorem 2(b) beats the floor X/Q_δ | SOUND. Wording nit on the factor |

## (1) Missing main terms at Q_c: SOUND
- For odd squarefree q0 > Q_c the main term is |μ(q0)v(β)/φ(q0)| ≤ 1.25X/φ(q0) ≤ (1.25X/Q_c)·(q0/φ(q0)). By Rosser–Schoenfeld, q0/φ(q0) ≤ e^γ log log X + O(1/log log X).
- X/Q_c = √X·e^{(c/2)L^{1−1/k}}, so these terms total at most √X·e^{(c/2)L^{1−1/k}}·O(log log X).
- The allowance in (i), √X·e^{cL^{1−1/k}}, exceeds this by e^{(c/2)L^{1−1/k}}/O(log log X) → ∞. Since L^{1−1/k} ≥ L^{1/2} for k ≥ 2, this beats any polylog.
- 4Q_c² ≤ X holds for large X.
- **(i) is no longer provably false.**
  - Under GRH a main term X/φ(q0) is certified only for q0 < X^{1/3−ε}: there X/q0 exceeds the GRH error √(q0X)log²X. All such q0 are now below Q_c.
  - Parseval gives only sup|S − S_{Q_c}| ≥ (X log X)^{1/2}.
  - So the v3 obstruction is gone.
- **Recommended added line: bound the model's own off-arc values.**
  - Divisor form: Λ_Q(m) = Σ_{d|m, d odd sf ≤ Q} w_d with |w_d| ≤ 2(d/φ(d))(log(Q/d) + O(1)).
  - Vinogradov's lemma: Σ_{d≤Q} min(X/d, 1/‖2dα‖) ≪ (X/q + Q + q) log(qX).
  - Together these give |S_{Q_c}(α)| ≪ (X/Q_c)·log²X·log log X off the arcs |2α − a/q| ≤ Q/(qX), q ≤ Q. That is again inside the allowance.
  - On the arcs the model's tails are not bounded in the report. The numerics below show no model artefact there.
- **Numerics (own code, X = 2^21, I′ = [3X/4, 2X]).**
  - Λ_Q is built by the divisor form and cross-checked against the Ramanujan-sum definition.
  - sup|S − S_Q| was computed by zero-padded FFT for Q = √X/64 … √X/2:

| Q | 22 | 45 | 90 | 181 | 362 | 724 |
|---|---|---|---|---|---|---|
| sup/√X | 92 | 58 | 40 | 22 | 13.4 | 10.7 |

  - The maximisers are exactly missing-arc centres q0 just above Q with small φ(q0)/q0: 25/66 (that is, −4/33 + 1/2), 11/51, 79/105, 22/195, 32/399. Their values match 1.25X/φ(q0).
  - At Q = √X/2 the sup reaches a noise floor of about 10√X.
  - So sup|S − S_Q| ≈ max(1.25X/φ(q0), noise). For c = 1, k = 2 this X already satisfies (i): at Q_c ≈ 174 the sup is about 22√X, against an allowance of 69√X.

## (2) Lemma 3: SOUND
- **Identity.** e(m(b/q + 1/2)) = (−1)^m e(bm/q), so Σ_b*[e(bm/q) − e(m(b/q + 1/2))] = (1 − (−1)^m)c_q(m) = 2·1[m odd]·c_q(m).
- **Spacing.** b/q + 1/2 = (2b + q)/(2q) is reduced: 2b + q is odd, and gcd(2b + q, q) = gcd(2b, q) = 1. So all frequencies are distinct reduced fractions with denominators ≤ 2Q, pairwise at least (4Q²)^{−1} apart mod 1.
- **Dual large sieve** (Montgomery–Vaughan): Σ_{n∈J}|Σ_r y_r e(nα_r)|² ≤ (|J| + δ^{−1})Σ|y_r|².
- **(ii).** Σ|y|² = 2Σ_{q≤Q odd sf} 1/φ(q) ≪ log Q, so ‖Λ_Q 1_{I′}‖² ≤ (1.25X + 4Q²)·2Σ 1/φ(q) ≪ X log Q. Numerically, ‖Λ_Q 1_{I′}‖²/(X log Q) = 1.96 → 1.57 for Q = 22 … 724.
- **(iii).**
  - Λ_Q − Λ_z = 2·1[m odd]·Σ_{q∈𝒬} μ(q)c_q(m)/φ(q), with 𝒬 = {odd sf q ≤ Q : P⁺(q) > z}. This uses Λ_z = 2(P_z/φ(P_z))1[(m, 2P_z) = 1] = the sum over q | P_z, and needs P_z ≤ Q (fixed z, large X). Say so.
  - Since s(a) is even, e(−s(b/q + 1/2)) = e(−sb/q), which gives the G_q(b) form.
  - Σ_b*|G_q(b)|² ≤ Σ_{b mod q}|G_q(b)|² = Σ_{a,a′} Σ_b e(−b(s − s′)/q) = q·N²·P(q | s − s′).
  - Large sieve over n ∈ (X, 2X]: ≤ 2(X + 4Q²)N² Σ_{q∈𝒬} (q/φ(q)²)P(q | s − s′) ≤ 4XN² Σ …
  - Lemma 1 with q ≤ Q < 2^L gives P ≤ C_k(log q)^{−k}. The series Σ (q/φ(q))² q^{−1}(log q)^{−k} converges for k ≥ 2 (partial summation against Σ_{q≤Y}(q/φ(q))²/q ≍ log Y). Every q ∈ 𝒬 exceeds z, so the tail tends to 0 uniformly in X and Q.
  - Numeric check of (iii) at k = 2, z = 7, L = 18, N = 324: LHS/RHS = 0.116, 0.126, 0.110, 0.087 for Q = 128, 256, 512, 724. The inequality holds.

## (3) Theorem 2(b): SOUND
- **Derivation re-done.**
  - Var(R − R_z) ≤ 2Var(R − R_Q) + 2XN²ε_k(z), so with ε_k(z) ≤ δ′ε²/4, Var(R − R_{Q_δ}) ≥ δ′ε²XN²/4.
  - The low part is ≤ η₁²‖T‖² ≤ δ′ε²X/16, using (ii) uniformly in Q.
  - Monotonicity then gives μ_T(H(η₁)) ≥ δ′ε²X/8.
  - Lemma 2 with η₁^{2/k}L = (δ′ε²/(16C₀ ln 2))^{1/k}L^{1−1/k} gives sup|T| ≥ (δ′ε²X/32)^{1/2}·exp((δ′ε²/(16C₀ ln 2))^{1/k}L^{1−1/k}/(8π²)).
  - F1's c_δ uses 64 in place of 16, so it is smaller. The stated bound is valid and conservative.
  - c_δ depends only on (δ′, ε, C₀, k), so there is no circularity with Q_δ.
- **Floor.**
  - The missing main terms are ≤ 1.25(X/Q_δ)·e^γ log log X, and the model's off-arc values (item 1) are ≪ (X/Q_δ)·log²X·log log X.
  - The conclusion exceeds both by e^{(c_δ/2)L^{1−1/k}}·(δ′ε²/32)^{1/2}/polylog → ∞.
- **Wording nit:** "exceeds it by the factor exp((c_δ/2)L^{1−1/k})" should read "by a factor ≫_{δ,ε} e^{(c_δ/2)L^{1−1/k}}/log log X". The floor is the expected size: GRH cannot certify X/φ(q0) at q0 ≈ √X.
- 2(b) is no longer provably trivial.

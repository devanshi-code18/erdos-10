# Referee verdicts: Bourgain–Chang Cor 4.5 range issue (Dec 14, private)

**Correction to my own earlier verdicts.** In my Theorem S verdict ([internal]) and my S′ full pass ([internal]) I checked the Cor 4.5 hypotheses but missed the implicit condition t ≤ ord_q θ. E3 is right. All three results survive with period reduction; their statements are unchanged and only the K thresholds change.

| Item | Verdict |
|---|---|
| (1) E3's counterexample; implicit range of Cor 4.5 | CONFIRMED: transcribed statement FALSE; preprint needs q^δ < t ≤ ord_q θ |
| (2a) Theorem S, step 2 (tail on cells) | SOUND via Korobov (valid at every length); the B–C citation there should be replaced |
| (2b) Theorem S, step 3 (big primes with d_q < H) | GAP, fixed by period reduction; statement unchanged |
| (2c) S′ Lemma T | GAP, fixed by period reduction; K threshold ×1/η |
| (2d) S′ §5(a) | GAP, fixed by period reduction; K threshold ×1/η |
| (2e) Revised K(η) | SOUND (E3's formula valid, with a 2× margin) |
| (3) G1 Theorem Q2 | Same GAP; fixed by period reduction (or by citing CRAS Thm 2.5); statement unchanged |

## (1) Counterexample and source: CONFIRMED
- **Exact counterexample.** q = 7, θ = 2, ord = 3 > 7^{1/2}. The cosets of ⟨2⟩ in F_7^* are {1,2,4} and {3,5,6}. Their Gauss periods are (−1 ± i√7)/2, of modulus √2. So for t = 3m, max over units of |Σ_{s≤t} e_7(ξ2^s)| = √2·t/3 = 0.4714t, which is not < t^{1−ε} for large t.
- **No "q large" rescue.** For every prime q and subgroup H = ⟨θ⟩ of order T < q, Parseval gives Σ_{ξ≠0} |Σ_{x∈H} e_q(ξx)|² = qT − T² > 0. So some unit ξ has a nonzero complete sum, and along t = mT the ratio |Σ|/t stays at a positive constant. The t^{−ε} form fails for every modulus once t ≫ ord.
- **Source (preprint, math.ucr.edu, §4).**
  - Cor 4.5 is derived from Theorem 4.1, which is stated for a SET A ⊂ Z_q, applied to A = {θ^s : s = 1..t}, with "the elements of A are distributed evenly among the fibers of π_p" (4.20). That requires distinct elements, i.e. t ≤ ord_q θ.
  - Remark 4.6 treats only t = ord_q θ (complete sums) and t < ord_q θ (incomplete sums).
  - So the implicit range is q^δ < t ≤ ord_q θ. E3's reading is correct.
- **CRAS 339 (2004) Theorem 2.5** (read in the numdam PDF): q = ∏ p_i^{α_i} with Σα_i < C and p_i > q^{ε0}; O_p(θ) > q^ε for all p | q; t > q^ε ⇒ max_{a∈Z_q^*} |Σ_{s≤t} e_q(aθ^s)| < C·t·q^{−δ(ε)}.
  - The saving is relative to q, not t. In that form the statement is true for all t > q^ε, including t > ord, by the period reduction below (shrink ε to ε/2 for short remainders).
  - It is the safer citation.

## Period reduction (the fix)
- Let T = ord_q θ and t = mT + ρ with 0 ≤ ρ < T.
- Each complete period is Cor 4.5 at t = T, which is allowed: |·| < T^{1−ε}.
- The remainder is in range if ρ > q^δ, giving < ρ^{1−ε}; otherwise it is trivially ≤ q^δ.
- Hence |Σ_{s≤t}| ≤ t·T^{−ε} + T^{1−ε} + q^δ. For t ≥ T this is ≤ 2t·T^{−ε} + q^δ; for t < T use Cor 4.5 directly.
- **Uniform form:** |Σ_{s≤t}|/t ≤ 2·min(T, t)^{−ε} + q^δ/t. Every per-prime hypothesis of Cor 4.5 is still used as given.

## (2) The uses
- **(2a) Theorem S, step 2** (q ≤ A′H on cells, θ = 2^Q, length H/Q). Korobov's orbit bound (J/t_q + 1 + log t_q)·√q holds for every length and every generator. It gives H^{−1/2+ε′+o(1)}, as in my verdict. Unaffected; replace F3's B–C citation in step 2 with Korobov.
- **(2b) Theorem S, step 3.**
  - Primes with A′H < q ≤ H^{2−2/K} and H^{1−ε′} ≤ d_q < H: length ≈ H > d_q, so out of range.
  - Primes with H^{2−2/K} < q ≤ H^L and d_q < H: same.
  - Period reduction gives |φ| ≤ 2·d_q^{−ε} + q^δ/E ≤ 3H^{−(1−ε′)ε}. Take δ < (1−ε′)/L (strictly) so that q^δ < d_q.
  - Primes with d_q ≥ H are in range or covered by Korobov.
  - Totals: ≤ AH·3^K·H^{−K(1−ε′)ε} = o(1/log H) once K > 1/((1−ε′)ε) + 1. Theorem S states K only as "large enough", so the statement is unchanged.
- **(2c) S′ Lemma T.**
  - θ = 2^{M_i} mod N′ with period T′ = ord_{N′}θ = lcm_{q|N′} ord_q θ ≥ H^{η−o(1)}. The length E_b ≈ H^{1−o(1)} can exceed T′.
  - Period reduction gives |φ_i| ≤ 2·min(T′, E_b)^{−ε_BC} + N′^δ/E_b ≤ 3H^{−ηε_BC+o(1)} (N′^δ ≤ (A′H)^{η/2}). Untouched exponents (M_i = 1, θ = 2, T′ ≥ H^η) are the same.
  - So |Pr(A_T | b) − 1/N_T| ≤ 3^K·H^{−Kηε_BC+o(1)}, uniformly in b.
  - The Bonferroni error (r+1)(A′H)^r·3^K·H^{−Kηε_BC+o(1)} is ≤ H^{−2+o(1)} iff Kηε_BC ≥ r + 2.
- **(2d) S′ §5(a)** (q ∈ (A′H, H³], θ = 2, δ = η/6, t = E). d_q ≥ H^η can be < E. Period reduction gives |φ| ≤ 2·min(d_q, E)^{−ε_1} + H^{η/2}/E ≤ 3H^{−ηε_1}. The total AH·3^K·H^{−Kηε_1} is ≤ H^{−2} iff Kηε_1 ≥ 3.
- **(2e) Revised K(η).** K is the least even integer ≥ max(K_univ, K_atom(3/η), (r+2)/(ηε_BC), 3/(ηε_1)).
  - E3's 2(r+2)/(ηε_BC) is valid, with a factor-2 margin.
  - K still depends only on η.
  - c′ is unaffected: C0 is independent of K, as shown in my S′ pass.
  - H0 depends on A, η and c′.
  - The statements of S, S′ and S″ are unchanged. S″'s added step uses only the atom lemma.
- **Equivalent alternative.** Cite CRAS Thm 2.5 (saving C·N′^{−δ} with N′ ≥ min tail prime > H^η, so ≤ H^{−ηδ}). Its extra hypothesis p_i > N′^{ε0} holds with ε0 = η/(2r) since N′ ≤ (A′H)^r. This gives the same 1/η scaling with no period-reduction step. Either route works.

## (3) G1 Theorem Q2: same GAP, fixable; statement unchanged
- **Gap.** The m7 proof applies Cor 4.5 to N = qq′, θ = 2, t = H, with ord_N 2 = lcm(T, T′). When lcm(T, T′) < H (e.g. T = T′ ∈ [H^η, H)), t exceeds ord, so the cited bound H^{1−ε} is not justified as written.
- The referee report ([internal], item (3), "Order and length conditions: SOUND") also missed it.
- **Fix.** Period reduction with T* = lcm(T, T′) ≥ max(T, T′) ≥ H^η, C0 = 3 (strict inequality, as that referee noted) and δ = η/3:
  |S| ≤ 2H·H^{−ηε(η/3,3)} + (AH)^{2η/3} + 1 ≤ H^{1−ε*}, with ε* = ηε(η/3, 3)/2.
  - Q2 holds with some ε(η) > 0, which is what it states.
  - Alternatively cite CRAS Thm 2.5 directly: N^{−δ} ≤ H^{−ηδ}, with p_i > N^{η/3} holding.
- **Downstream.**
  - G1's Q2_r on progressions (θ = 2^M, ord ≥ H^η/M, length H/M) gets the same fix.
  - So do F3's M3 table and NC_K(s0) step 4 ("B–C one prime, q^{1/10} ≤ d_q < H, length H"). These are not theorems, but should be patched the same way.
  - Uses that already stay in range need no change: Lemma Q2-mixed (Bourgain short orbits with K ≤ s), G2 m6 §4.2 (final piece shorter than the period), and complete-sum uses ([B3], Thm 4.7).

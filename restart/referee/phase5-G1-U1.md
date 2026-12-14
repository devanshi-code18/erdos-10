# Referee verdict: Theorem R, U1 written out (an internal note)

Independent hostile referee, 2026-12-14. This follows my end-to-end verdict on Theorem R ([internal]), where U1 was the one write-up GAP.

**Verdict: U1 is SOUND.** Proposition U1 and its corollary Σ_{U1} θ(g_p)/p ≤ C_U·ε1·e^{−1/(4ε1)} hold with no GRH. C_U is in fact absolute: B1 and B2 decrease in Q. With this, the U1 GAP is closed, and Theorem R holds at PROVED-sketch level from the inputs in my previous verdict. The small-d atom lemma is still the load-bearing input.

## U1.0 Reduction: SOUND
- g_p = gcd(d_p, M) = d_p/t_p ≥ p^{1/3−ε1} ≥ p^{1/4} (ε1 ≤ 1/12), g_p | F(p), and θ is monotone in the prime set.
- No excess forces t_p > Y, so p > Y^{1/ε1} ≥ Y^{12}.
- **Dyadic corollary:** the step in u is log 2/log Y. Σ_j e^{1−u_j/4}/log x_j ≤ (e/log 2)·∫_{1/ε1−o(1)}^∞ e^{−u/4}/u du ≤ (4e/log 2)·ε1·e^{−1/(4ε1)}. ✓

## U1.1 Canonical decomposition: SOUND
- (a)–(f) checked:
  - minimality gives g ≤ x^{1/4} < g·ℓ*^{f_ℓ*} and ℓ*^{f_ℓ*} ≤ Y;
  - f_ℓ* ≥ 1;
  - for ℓ < ℓ* ≤ Y, v_ℓ(M) ≥ 1, so f_ℓ = 0 forces p ≢ 1 mod ℓ;
  - 2 | g, because 2^{f_2} ≤ Y < x^{1/4} rules out ℓ* = 2.
- θ factors over disjoint prime sets. The h-expansion over a | rad F_> means each prime of a divides p − 1, with h supported on primes > max(Q, ℓ*). So gcd(a, q) = 1.
- **W ≤ Σ θ(g)θ(ℓ*)h(a)·N(g, ℓ*, a)** is a valid overcount: each p is counted at its own (g_p, ℓ*_p, a). Dropping the exact valuations loses nothing in an upper bound; the remark about a bounded loss is unnecessary.

## U1.2 Sieve bound: SOUND
- **Large a.**
  - h(a)/a ≤ 2^{ω(a)}·a^{−5/4}, and Rankin at exponent 9/8 gives x^{−1/24}·ζ(9/8)². N ≤ 3x/(qa), which is 0 when qa > 2x.
  - Total ≪ x^{1−1/24}·log Y·log log Y.
  - Minor bookkeeping: comparing with (x/log x)·e^{−a} = e·x^{1−1/(4 log Y)}/log x needs the 1/log x absorbed. That holds because x^{−1/48}·(log x)³ ≤ 1 for large x and log Y ≤ (log x)/12. Fine.
- **Small a.**
  - q = gℓ* ≤ x^{1/4}·Y ≤ x^{1/3}, qa ≤ x^{2/3}, and X = x/(qa) ≥ x^{1/3} ≥ w = x^{1/10}.
  - For ℓ′ ∈ L(g): ℓ′ ∤ qa, so the classes 0 and −(qa)^{−1} are distinct. ω(ℓ′) = 2 only for ℓ′ ≥ 3. ω(2) = 0 since 2 | g.
  - So (Ω1) holds, (Ω2(κ = 2)) holds with an absolute constant, and |r_d| ≤ ω(d).
  - Halberstam–Richert Theorem 2.2 (S ≪ X·W(z) for z ≤ X) applies with an absolute constant. Every counted p survives the sieve, since p > w.
  - Factorization:
    - Π_{ℓ′∤qa}(1 − 1/ℓ′) = Π_{ℓ′≤w}(1 − 1/ℓ′)·qa/φ(qa), since all primes of qa are ≤ Y < w;
    - the extra factor for ℓ ∈ L(g) is (1 − 2/ℓ)/(1 − 1/ℓ) = 1 − 1/(ℓ−1).
    - Result: N ≪ x/(φ(q)·φ(a)·log x)·Π_{L(g)}(1 − 1/(ℓ−1)). ✓
- **Σ_a h(a)/φ(a) ≤ B1 < ∞.** ✓

## U1.3 Rankin merge (the no-log-loss step): SOUND
- 1 ≤ (gY/x^{1/4})^σ by (a). Dropping the constraints g ≤ x^{1/4} and ℓ^{v} ≤ Y is fine for an upper bound.
- The Euler factor β_ℓ = (1 − 1/(ℓ−1))·[ℓ ∤ g] + θ(ℓ)·Σ_{k≥1} ℓ^{kσ}/φ(ℓ^k) is correct, and the geometric sum equals (ℓ^σ/(ℓ−1))/(1 − ℓ^{σ−1}).
- **Small primes, recomputed** (worst case ℓ* = the next prime):
  - 2^{1/log 3}/2 = 0.9397;
  - 3^{1/log 5}/3 = 0.660;
  - 5^{1/log 7}/5 = 0.457.
  - So β_2, β_3, β_5 are bounded absolutely.
- **ℓ ≥ 7.** β_ℓ ≤ 1 + (θ(ℓ)ℓ^σ − 1)/(ℓ − 1) + O(ℓ^{−2}). Here the "−1" from the sieve cancels the Rankin main term 1/(ℓ−1) prime by prime, as claimed. The error is 4e²/(ℓ(ℓ−1)) rather than 4e²/ℓ²; trivial.
- Σ_{ℓ<ℓ*} (ℓ^σ − 1)/(ℓ − 1) ≤ eσ·Σ log ℓ/(ℓ−1) = O(1), by Mertens with σ = 1/log ℓ*. The θ − 1 part converges.
- So Π β_ℓ ≤ B2, absolute. (Y/x^{1/4})^σ = e^{−a/t}. ✓

## U1.4 The ℓ*-sum: SOUND
- Main term: ∫ f(t) dt/t ≤ E₁(a) ≤ e^{−a}/a.
- Correction: ∫_0^1 (a/t³)·e^{−a/t} dt = ∫_1^∞ a·s·e^{−as} ds = e^{−a}(1 + 1/a). ✓
- The boundary term at v = 2 (omitted in the text) is e^{−a·log Y/log 2}-small.
- Total ≤ 2e^{−a} for a ≥ 1, which holds since u ≥ 12. With θ(ℓ*) ≤ 2 and 1/(ℓ*−1) ≤ 2/ℓ*, the sum is ≤ 8e^{−a}. ✓

## Remark on the atom lemma (small-d branch): no gap found; still the load-bearing input
- **Consistency check (not a flaw).** If −1 ∈ H (d even), the K-fold sum has atom μ^{*K}(0) ≥ c_K·d^{−K/2}, from pairs (h, −h). Roots of unity of order r give similar relations. So the lemma's "≤ 1/p + C_A·d^{−A} for K ≥ K_A" requires K_A ≥ 2A.
- G1's K_A ≈ 2^{O(A/δ)} is consistent with that.
- The steps that need p ≥ n² (not |H| ≥ p^δ) are the n²-scalar collision count and the ratio pivot. I re-checked both again and they look right.
- It remains stronger than published fixed-k small-subgroup energy bounds. A dedicated referee should sign it off before Theorem R is called PROVED.

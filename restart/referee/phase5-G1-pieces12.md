# Referee verdicts: G1 phase 5, pieces 1–2 (bundle [internal])

Independent hostile referee, 2026-12-14. This follows my milestone-1 verdict ([internal]). Both GAPs I raised there are repaired here:
- (M)-primes are now absorbed: since ε = ε1²/40, Lemma 2 makes every set of fewer than 40/ε1 primes spread, so non-spread pairs cannot occur.
- Non-minimal non-spread divisors are removed by stopping the tree at the first non-spread node.

**Summary**

| Item | Verdict |
|---|---|
| Piece 1, Lemmas 1–4 and the Theorem | SOUND (minor constant slips only) |
| Piece 2, vacuity | SOUND (trivial) |
| Integer-lifting remark | SOUND |
| "Roughness conditional ONLY on (E3)" | GAP: cannot be confirmed from this bundle |

## Piece 1

**Lemma 1 (spread d ≤ D): SOUND.**
- The event d | m depends on j_i mod lcm(t_p : p | d), since 2^{Mj} mod p has period t_p.
- In the complete model, a frequency with support f gives the subgroup sum over H_f = ⟨2^M⟩ mod f, of size lcm(t_p : p | f), at the unit ξ = v′·2^{β_i}.
- Spreadness gives |H_f| ≥ f^ε for every f | d, and input B gives |coefficient| < f^{−δ}. Since f > Y is large, Bourgain's "q large" proviso is met.
- So |Pr − 1/d| ≤ (1/d)·Σ φ(f)·f^{−δR} ≤ (1/d)·Σ f^{−3} for δR ≥ 4.
- Short j: total variation ≤ R·D/J. ✓

**Lemma 2: SOUND.** lcm(t_{S′}) ≥ t_{p_max} ≥ p_max^{ε1} ≥ (ΠS′)^{ε1/|S′|} ≥ (ΠS′)^ε when |S′| < 40/ε1.

**Lemma 3: SOUND.**
- For minimal non-spread S0, the violating subset is S0 itself, so 1 ≤ ((ΠS0)^ε/lcm)^{1/2}.
- The identity lcm = Π_i t_{p_i}/gcd(t_{p_i}, L_{i−1}) holds, and p_min ≤ (ΠS0)^{1/s}.
- κ = ε1/2 − ε/2 − 1/s ≥ ε1(0.475 − ε1/80), which is ≥ 0.47·ε1 for ε1 ≤ 0.4.
- **The one-prime sum, re-derived.** gcd^{1/2} ≤ Σ_{g|gcd} g^{1/2}, and g | t_p | p − 1. Brun–Titchmarsh gives Σ_{p≡1 (g), Y<p≤z} 1/p ≪ log log z/φ(g). Also Σ_{k≥1} ℓ^{k/2}/φ(ℓ^k) ≤ 4ℓ^{−1/2} for ℓ > Y. Since ω(L) ≤ s_max·W = e²·Y^{1/2}/log log E, we get exp(4ω(L)/Y^{1/2}) − 1 = O(1/log log E). So the sum is ≤ (log E)^{−κ/2}.
- Summing over decreasing sequences one prime at a time, uniformly in L, gives ≤ X^s. With κ·s0/2 ≥ 9.4, the total is ≤ 2·(log E)^{−9.4}.

**Tree and pointwise inequality: SOUND.**
- Truncated Buchstab with any stopping rule: at "+" stops drop the term (≥ 0), at "−" stops use |A_d|. This gives a valid lower-bound weight λ′.
- Interior nodes are spread (stop at the first non-spread node), d ≤ D, and ω(d) < s_max.

**Lemma 4: SOUND.**
- **Stop (ii).** d = d′·p_r with d′ spread, so Pr(d|m) ≤ Pr(d′|m) ≤ 2/d′. Lemma 1 suffices, since 2RD/J ≤ 1/D when 2RD² ≤ J.
- Every non-spread subset of d contains p_r, the smallest prime of d. So a minimal S0 ⊂ d has p_min(S0) = p_r and |S0| ≤ s_max.
- The map d ↦ (S0(d), d \ S0) is injective. So the cost is ≤ 4(log E)^{−9.4}·C·log z/log Y ≤ (log E)^{−8}.
- **Stop (iii).** ≤ 2·(e·log log E/s_max)^{s_max} = 2·(log E)^{−e²}.

**Theorem: SOUND.**
- Main term: the β-sieve fundamental lemma gives V(1 − O(e^{−σ})). Pruning the subtrees costs ≤ Σ_{stops} g(d)·Π(1 + 1/p) ≤ (log E)^{−6}. Odd stops cost ≤ (log E)^{−8}.
- Remainders: Σ_d (1/d)·Σ_{f|d} f^{−3} = Σ_f f^{−4}·Σ_{d′} 1/d′ ≪ (log E)·Y^{−3}. #supp′·RD/J ≤ R·D²/J = E^{−2/9+o(1)}.
- V ≫ log log E/log E.
- Uniform in n and β, since input B is a maximum over units and the cosets are arbitrary.
- **Minor slips (none affects the result):**
  - The text's remainder Σ_{p>Y} 2p^{−3} gives relative error O(1/log log E), not O(1/log E). Using f^{−4}, as above, recovers O(1/log E).
  - σ = log D/log z = 2/(9c), not about 1/(18c).
  - M = lcm(1..Y) = e^{ψ(Y)} with ψ(Y)/Y ∈ [0.94, 1.04] (checked), so J ≥ E^{2/3 − 0.02}, not E^{2/3}. Harmless; or take Y = (1/4)·log E.

## Piece 2 (vacuity): SOUND
- Primes with d_p ≤ Y have d_p | M, so t_p = 1: they are head primes.
- For p ≤ z = E^c: C·log₂ p ≤ C·c·log E/log 2 < Y = (1/3)·log E exactly when c < log 2/(3C).
- So no tail prime has d_p ≤ C·log₂ p.

**The integer-lifting remark is also SOUND.**
- Each integer has ≤ K_R ordered representations as a sum of R powers of 2.
- The integers ≡ n (mod p) in [R, R·2^d) number ≤ R·2^d/p + 1.
- This is useful only for d ≤ log₂ p + O(R·log₂ log₂ p). So R1″ (d_p ≥ log p/(3c)) is genuinely beyond lifting.

## Reduction to (E3): GAP (not confirmable here)
"If pieces 1–2 are sound, pointwise roughness (log n)^c with a fixed budget is conditional ONLY on (E3)": I cannot confirm this from this bundle. It also rests on:

1. **Milestone-4 pieces that are not in this bundle:**
   - the union bounds for the excluded classes (t_p < p^{ε1} with d_p ≥ p^{ε′}; small-prime-power excess; ω(t_p) > W);
   - above all, the upper-bound sieve on A_p = {p | m}. That sieve needs a joint level of distribution for d·p, with d spread and p excluded.
     - It follows from CRT when gcd(t_p, lcm(t_d)) = 1.
     - Otherwise {p} ∪ d need not be spread, and Lemma 1 does not apply.
     - This is the step that turns E3 into "loss ≤ V/16". A bare union bound subtracts a constant from V ≍ log log E/log E, so it cannot work.
2. **The head machinery** (distorted law ν and its density bounds): PROVED-sketch status from earlier milestones.
3. **The form of E3.** E3 is stated for the uniform exponent law, but the actual law is ν on the β-coordinates. Transfer costs the factor (2/ρ_Q)·θ(d_p) = O(1)·d_p^{o(1)}. So E3 must say the sum tends to 0 (true if (E*) holds: Σ_d d·d^{−2−η} over d > Y tends to 0), or be at most ρ_Q/(32·max θ). A fixed 1/16 against the uniform law is not enough.
4. **The R1′ mass bound** for t_p < p^{ε1} with large M-part (from my milestone-1 verdict): unconditional via Dickman, since p > Y^{1/ε1} gives u ≥ (1 − ε1)/ε1. It still needs to be written.

**Conclusion.** Granting milestone 4's A_p upper sieve and union bounds plus the head, (E3) in its o(1) form is the only non-standard unproved input. As stated, the "ONLY" claim overreaches until those pieces are refereed.

(E*) and (N*) as sufficient conditions are plausible; I did not check them in detail.

# Referee verdicts: G1 milestone 6, section "milestone 6" (bundle [internal])

Independent hostile referee, 2026-12-13. **Summary:**
- (1) WF′: the lemma is SOUND. The cap at level |A|^{1+o(1)} is a GAP: the correct cap is |A|^{2+o(1)}.
- (2) Q2-mixed: SOUND, given Bourgain's short-orbit theorem and Bourgain–Glibichuk–Konyagin (BGK).
- (3) Q2-complete: SOUND, provided its projection hypotheses are kept.
- (4) The "EXACT reduction" is a GAP. Without an order hypothesis, Q2 as stated in m6 is FALSE.

Milestone 7 now proves Q2 directly (Bourgain–Chang), which supersedes (2)–(4). They are refereed here for the record.

## (1) Lemma WF′

**The lemma is SOUND.**
- With #supp β ≤ |B|, the main term is ≤ C·|A|·(Σ_{D1<d≤2D1} 1/d)·|B|/D2.
- The harmonic sum is ≤ 1 for D1 < 1, and ≤ 1/2 + ln 2 < 1.2 for D1 ≥ 1. So 1.7 is a valid constant; 1.2 would do.

**The consequence "cap at level |A|^{1+o(1)}" is a GAP; the claim is too strong.**
- For well-factorable (Iwaniec) remainders, the prover chooses the factorization D = D1·D2.
- WF′ applies only when the factorization has a factor D2 ≥ 3.4·C·|A|. A prover avoids this by splitting in balance, D1 = D2 = √D, whenever D < (3.4·C·|A|)².
- So the coefficient-uniform well-factorable cap is |A|^{2+o(1)}, which was my previous verdict.
- |A|^{1+o(1)} is right in two cases only:
  - ℓ¹ / Type I remainders, where it is proved;
  - bilinear forms whose factorization is imposed with D2 ≥ 3.4·C·|A|.
- The Ford-type heuristic is unchanged: it is a heuristic, not a proof.

## (2) Lemma Q2-mixed: SOUND, given its stated inputs

**The input's hypotheses, checked.** Bourgain's prime-modulus short-orbit theorem requires the order of θ to be ≥ p^ε and the sum length to be ≥ p^ε (and ≤ the order). It gives max_{a≠0} |Σ_{k<K} e_p(aθ^k)| ≤ K·p^{−δ}, with δ = δ(ε). Sources:
- Bourgain–Chang preprint, Corollary 4.5, with q = p prime (Σν = 1 < C0 = 2).
- Bourgain–Chang, C. R. Acad. Sci. Paris 339 (2004) 463–466, Theorem 2.5 (published; same hypotheses).
- Secondary: J. Li's lecture notes, Theorem 5.10, citing GAFA 15 (2005). Its displayed statement drops the lower bound t1 ≥ p^ε on the length, which is necessary. Kurlberg's survey states both conditions.
- I could not access the primary GAFA 15 (2005) text.

G1's quoted hypotheses match these.

**The proof, re-derived.**
- Write a = r + kT; then 2^a ≡ 2^r (mod q) and 2^a ≡ 2^r·γ^k (mod q′).
- ord(γ) = T′/gcd(T, T′) ≥ H^ε ≥ q′^{ε/2}.
- Split each inner sum into complete periods (BGK) plus one tail. The tail shift is absorbed into a′ = a·γ^{k0}. If the tail is shorter than q′^{ε/2}, bound it trivially.
- Total: |S| ≤ 4H·q′^{−δ} + T·q′^{ε/2} ≤ H^{1−η}. This uses q′ > T′ ≥ H^ε and T ≤ H^{1−2ε}.
- The hypotheses needed are t′ ≢ 0 (mod q′) and q ≠ q′.

## (3) Lemma Q2-complete: SOUND as G1 states it

- G1's statement includes T ≥ q^{1/10} and T′ ≥ q′^{1/10}. The coordinator's paraphrase omits them; they are necessary, because the two-prime bound needs them.
- a ↦ 2^a mod qq′ is a bijection from Z/lcm onto ⟨2⟩. So the complete sum is a subgroup sum, with an additive character nonzero in both coordinates.
- This gives |S| ≤ H·(qq′)^{−η0} + H^{1−ε}.

## (4) "Reduces Q2 EXACTLY to the core case": GAP

- The case analysis applies Q2-complete whenever lcm ≤ H^{1−ε}, but drops its projection hypotheses.
- Residual case not covered: lcm ≤ H^{1−ε}, some order below q^{1/10}, and the mixed condition fails.
- Q2 as stated in m6 has no order hypothesis, and in that residual case it is FALSE. Counterexamples (q, q′ ≤ AH allowed, t = t′ = 1):
  - q = 3, q′ = 5: |S|/H → 0.5;
  - q = 3, q′ = 7: |S|/H → 0.236.
- With a standing hypothesis that both orders are ≥ q^{1/10} (or m7's ≥ H^η), the reduction is exact.
- Moot now: m7's Q2 adds the order hypothesis and proves Q2 directly.

## Checks
Source texts as listed above. The counterexample sums were computed exactly over one period.

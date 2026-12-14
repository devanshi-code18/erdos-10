# Referee verdicts: G1 phase 5, milestone 1 (an internal note)

Independent hostile referee, 2026-12-14.

**Summary**

| Item | Verdict |
|---|---|
| (1) Citation | SOUND |
| (2) Lemma B05 | SOUND (complete model) |
| (3a) Brun on spread divisors | SOUND as PROVED-sketch |
| (3b) R1′ union bound | GAP: one false sub-claim (fixable); the GRH input looks unnecessary |
| (3c) Rankin bound, minimal non-spread | GAP: covers (T)-primes only; (M)-primes not handled |

Pointwise roughness (log n)^c with a fixed budget is therefore not yet established. The open part (3c) is larger than G1 states.

## (1) The citation: SOUND
I read the open-access PDF myself: Bourgain, C. R. Acad. Sci. Paris Ser. I 344 (2007) 349–352, doi:10.1016/j.crma.2007.01.019.

- **Remark (2), verbatim in substance:** "The result from [2] states that if H < Z_q^* (q arbitrary) is any subgroup such that |H| > q^ε, then max_{ξ∈Z_q^*} |Σ_{x∈H} e_q(ξx)| < q^{−δ}|H| (1), where δ = δ(ε) > 0."
- **Hypotheses:**
  - H is a subgroup with |H| > q^ε.
  - q is arbitrary: no projection or non-concentration condition, no bound on the number of prime factors.
  - The maximum runs over units ξ.
  - δ depends on ε only, so it is uniform in q.
- **Status in the note.** It is stated as an established result, but it is not proved there: the note only restates it. The proof cited is [2] = J. Bourgain, "Exponential sum estimates over subgroups of Z_q^*, q arbitrary", J. Analyse Math. 97 (2005) 317–356.
- **Contrast in the same note.** For non-subgroups (Theorem 2, Corollary 3) a non-concentration hypothesis on divisors q1 > q^ε is needed. The example q = p², H = {1 + pt : t < √p} shows this, as G1 says.
- **Corroboration.** Bourgain–Chang (GAFA 16) preprint, Remark 4.8, also restates [B3] = J. Anal. 97: Theorem 4.7 holds for arbitrary q with ε depending only on δ. That is two restatements by the author.
- **Not accessed:** the J. Anal. 97 paper itself (Springer, paywalled; the abstract page shows no text). G1's label "cited theorem, statement read from Bourgain's restatement" is accurate.

## (2) Lemma B05: SOUND, in the complete model
**Algebra re-derived.**
- Pr(f | m) = (1/f)·Σ_{v mod f} e(−vn/f)·Π_i Ĝ_i(v).
- Group frequencies by support f′ | f: there are φ(f′) of each, and v·c_i is a unit mod f′ (c_i are 2-powers, units).
- Bourgain applied to G mod f′ (size lcm(t_p : p | f′) ≥ f′^ε by spreadness) gives |Ĝ_i(v)| ≤ C·f′^{−δ}. The constant is absorbed because f′ > Y is large.
- So |Pr − 1/f| ≤ (1/f)·Σ_{1<f′|f} φ(f′)·f′^{−δR} ≤ (1/f)·Σ_{1<f′|f} f′^{−2} = (1/f)·(Π_{p|f}(1 + p^{−2}) − 1), for δR ≥ 3.
- Only units ξ are needed, which matches Remark (2). "Hölder over the R draws" is just a product of R independent bounds.

**Scope caveat.** "Any size" holds in the complete model, where j is uniform mod lcm(t_S).
- In the actual tail law (j uniform on [0, J)) there is an extra total-variation error O(R·lcm(t_S)/J), so it needs lcm(t_S) ≤ J^{1−ε}.
- §3(a) handles this for d ≤ D ≤ J^{1/3}. State the lemma that way.

## (3a) Brun on spread divisors: SOUND as PROVED-sketch
- With δR ≥ 3: Σ_d |r_d| ≤ Σ_{f′>1} f′^{−3}·Σ_{d′} 1/d′ ≪ (log z/log Y)·Y^{−2}. That is better than G1's Y^{−1}, and o(V) since V ≍ log Y/log z.
- Completeness: lcm(t_S) ≤ ΠS ≤ D ≤ J^{1/3}, so the total-variation cost is ≤ R·D²/J. OK.
- A positive lower bound needs sieve level D = z^s with s above the sieve's threshold (s > 2 for the β-sieve). This holds after choosing c small.
- Uniformity in β (coset-uniform Fourier bounds): OK.
- This covers spread d only. Non-spread d are item (3c).

## (3b) R1′ union bound: GAP (fixable); the GRH input looks unnecessary
**Sub-claim "1 < t_p < p^ε ⇒ p > Y^{1/ε}" (t_p's prime factors exceed Y): FALSE for M* = lcm(1..Y).**
- With M* = lcm(1..Y), t_p can be a small prime coming from an extra prime power.
- Exact check, Y = 20, ε = 0.1: there are 103 primes p < 2·10⁶ with 1 < t_p < p^{0.1}. The smallest are 1153, 2689, 5441, 6337, …, each with t_p = 2 (e.g. ord_1153(2) = 288 = 2⁵·9). Y^{1/ε} = 1.0·10¹³.
- The claim holds only if M* contains ℓ^{⌊log_ℓ z⌋} for every ℓ ≤ Y. That forces log M* ≈ π(Y)·c·log E, which is incompatible with M* ≤ E^{1/2} once Y → ∞.
- **Fix.** If t_p has a prime factor ℓ ≤ Y, then p ≡ 1 mod Q_ℓ with Q_ℓ = ℓ^{⌊log_ℓ Y⌋+1} > Y.
  - Brun–Titchmarsh gives total reciprocal mass ≪ log log z·(π(√Y)/Y + Σ_{ℓ>√Y} ℓ^{−2}) ≪ log log z/(√Y·log Y), which tends to 0.
  - These primes then go through the same union bound: ν-density (2/ρ_Q)·θ(d_p) times the subgroup atom bound.
  - The remaining primes (all prime factors of t_p above Y) do satisfy p > Y^{1/ε}.

**"The large-index range needs GRH": the dichotomy is already exhaustive.**
- If gcd(d_p, M) ≤ p^{1/3} and t_p < p^ε, then d_p = gcd(d_p, M)·t_p < p^{1/3+ε}, which is case (ii) (the count).
- So no third range with ord_p(2) ∈ [p^{1/2−η}, p^{1−ε}) and a small M-part exists, and the GRH (index-distribution) input is not needed.
- **What does need writing:** case (i)'s mass c(ε), i.e. Σ_p (1/p)·1[gcd(p−1, M) > p^{1/3}]. Unconditionally:
  - Brun–Titchmarsh for k ≤ p^{1−η};
  - a Ψ(x, Y)·x^η count for nearly full k;
  - Dickman-type densities, giving c(ε) ≈ e^{−γ}·∫_{1/(3ε)}^∞ (1/t)∫_t^∞ ρ(s) ds dt, which tends to 0.
- Case (ii) count (primes dividing Π_{d≤y}(2^d − 1)) and its mass bound: OK.
- The ν-domination via θ(d_p) = p^{o(1)}: OK, from the uniform-congruence proof.

## (3c) Rankin bound for minimal non-spread divisors: GAP
**For (T)-primes only (t_p ≥ p^θ): SOUND as sketch.**
- A minimal non-spread S itself violates spreadness, so 1 ≤ ((ΠS)^ε/lcm)^λ.
- lcm ≥ Π t_p / Π_{p<q} gcd(t_p, t_q).
- The p_min factor from Pr(d0 | m) ≤ 2·p_min/d0 is absorbed via p_min ≤ (ΠS)^{1/s}, since s ≥ θ/ε.

**Not covered: (M)-primes (p^ε ≤ t_p < p^θ).** G1 includes them in the sieve, and they break both "minimal non-spread sets have size ≥ θ/ε" and κ = (θ − ε)λ (κ = 0 for them).
- Example: two (M)-primes with t_p = t_q = t ∈ [max(p,q)^ε, (pq)^ε) form a non-spread pair.
- With the factor p_min, the pair weight Σ_{p<q} 1/q·[non-spread] ≈ Σ_q (1/q)·#{p < q : p ≡ 1 mod g, …} is not shown small, and the Rankin computation does not apply.
- (M)-primes are not negligible: their mass is about c(θ) with θ = 1/4, which is not small.
- So (M)-primes need their own treatment, or a better bound than 2·p_min/d0 for such sets.
- Separately, the non-minimal non-spread case remains OPEN, as G1 says.

## Checks
- PDF read: Remark (2), Theorem 2, Corollary 3, the references.
- The t_p counterexamples were computed exactly (sympy multiplicative orders).

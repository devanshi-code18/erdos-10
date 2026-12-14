# Referee verdicts: G2 milestone 6, SLL.md (Dec 13, private)

Code and run output for the §4.4 check: an internal note.

| Item | Verdict |
|---|---|
| §1 SLL(3) ⇒ uniform 3-avoidance | SOUND |
| §2 large primes of order ≤ L by union bound | SOUND. It is a proof given the refereed atom lemma; upgrade to PROVED after two constant fixes |
| §4.2 one-big-prime lemma | SOUND in F3's setting (q1 ≤ A′H). As stated: GAP in the error exponent, fixable |
| §4.4 fixed head ⇒ no (log H)^{−B} remainder | SOUND |
| §4.1 use of Bourgain [B3] via Bourgain–Chang Remark 4.8 and Kim Thm 2.3 | Used correctly. Caveat: the original is not source-checked |

## §1: SOUND
- Suppose (P, r_p) covers all 3-sums. Take n odd with n ≡ r_p mod p (CRT). Once L ≥ max_{p∈P} ord_p 2, P ⊂ 𝒬_L.
- Every m = 2^a + 2^b + 2^c with exponents in [1, L) is ≡ r_p ≡ n mod some p ∈ P. Since n is odd and m even, n − m is odd. So gcd(n − m, 2∏_{𝒬_L} q) > 1 and R_3^{𝒬}(n) = 0 along a whole residue class.
- Meanwhile |F_3(n)|·V_𝒬·(log L)^{−C} ≫ L³/(log L)^{C+1} > 0. Here V_𝒬 ≫ 1/log L: primes up to L contribute log log L, and those above L with order ≤ L have Σ1/q = O(1), since Σ log q ≤ L²/2.
- A covering of positive-exponent sums is a covering of all sums, so the implication covers both forms. Requires F_3(n) to be the unrestricted family, as stated.
- Attribution nit: M_3 ≤ 1/q + O(d^{−4/3}) is Shkredov–Vyugin through R_2 (A01 Lemma 1(d), G3 C1). Heath-Brown–Konyagin's energy bound gives the 4-fold case.

## §2: SOUND; this is a proof, given the refereed atom lemma
All five steps check:
- **Domination.** Exponents in a fixed class mod M in [1, L) take J ≥ L/M − 2 values. Mod q they run over a coset of ⟨2^M⟩, of order d′ = d_q/gcd(d_q, M).
  - If J ≥ d′, each point is hit ⌊J/d′⌋ or ⌈J/d′⌉ times, so the density relative to coset-uniform is ≤ 2.
  - If J < d′, the values are distinct and the density is d′/J ≤ L/J ≤ 2M for L ≥ 4M.
  - So the domination constant is 2M, not M (constant only). The product law pushes forward with factor (2M)^K.
- **Atom lemma.** It holds for any subgroup H < F_q^* of order d′ and arbitrary cosets, giving max atom ≤ 1/q + C_A d′^{−A}.
  - It is stated for even K ≥ K_A. Odd K follows by monotonicity: convolving with a probability measure cannot raise the max atom.
  - The density ≤ (log L)^{C′} transfers it to ν.
- **1/q part.** Primes of order ≤ L divide ∏_{d≤L}(2^d − 1), so Σ log₂ q ≤ L²/2. At most L²/(2(2+δ)log₂L) of them exceed L^{2+δ}, so Σ_{q>L^{2+δ}} 1/q ≤ L^{−δ}.
- **d′^{−A} part.** q > L^{2+δ} and q < 2^{d_q} force d_q > (2+δ)log₂L, with at most d primes of order d. So Σ d′^{−A} ≤ M^A Σ_{d ≥ (2+δ)log₂L} d^{1−A} ≪ M^A (log L)^{2−A}/(A−2).
- **Total.** (log L)^{C′}(2M)^K[L^{−δ} + C_A M^A (log L)^{2−A}] = o(1) iff A > C′ + 2. The stated A > C′ + 3 is safe.
- The o(1) is uniform in n and in ν for fixed C′, M, K, δ.
- **Scope.** It covers only primes of order ≤ L. 𝒬_L excludes larger orders by definition, so F3's d ≥ H issue (my F3 M2 verdict) does not arise here.

## §4.2: SOUND in F3's setting; GAP in the stated error term (fixable)
- **Proof structure correct.**
  - ξ/e splits by CRT into u/q1 + v/m with u ≢ 0. This needs gcd(q1, m) = 1 (e squarefree, m odd); add that hypothesis.
  - Writing a = r + T_m k, the m-part becomes a unimodular weight e(v2^r/m).
  - Each inner sum runs over k < K_r on the orbit c_r⟨γ⟩, γ = 2^{T_m} of order s ≥ q1^{ε0}.
    - Full periods: BGK, giving ≤ K_r q1^{−δ}.
    - Remainder of length ρ ≥ q1^{ε0}: the short-orbit theorem, giving ≤ ρ q1^{−δ′}.
    - Remainder of length ρ < q1^{ε0}: trivial.
  - Total: |Σ_{a<H}| ≤ 2H q1^{−δ″} + T_m q1^{ε0}.
  - Nothing depends on ω(m), and q1 ≥ H^β makes q1^{−δ} a power of H.
- **Error term.**
  - The trivial piece gives T_m q1^{ε0}/H, which is O(H^{−ε/2}) only if q1^{ε0} ≤ H^{ε/2}.
  - The lemma only assumes ε0 < ε/2, with q1 up to e/m.
  - Using m > T_m and e ≤ H^{2+η}, the worst case is T_m q1^{ε0}/H ≤ H^{−ε+ε0(1+ε+η)}. This is a power saving (for ε + η < 1), but not O(H^{−ε/2}) unless ε0 ≤ ε/(2(1+ε+η)).
  - Example: ε = 0.4, η = 0.1, ε0 = 0.19, T_m = H^{0.6}, q1 ≈ H^{1.5}. The trivial term is H^{−0.115}, not O(H^{−0.2}).
- **Fix:** either
  - assume q1 ≤ H^{1+o(1)} (true for F3: q ≤ A′H), which gives O(H^{−(ε−ε0)}) ⊂ O(H^{−ε/2}); or
  - state the rate H^{−ε+ε0(1+ε+η)}.

  The conclusion "power saving uniform in ω(m)" stands either way.
- **Citation caveat:** "Bourgain's prime short-orbit theorem" (θ of order ≥ p^{ε0}, segment length N ≥ p^{ε0}, saving p^{−δ(ε0)}; Bourgain, GAFA 15 (2005)) is used in its standard form, but I could not access the source to confirm the exact hypotheses.

## §4.4: SOUND
- **Setting.** For fixed Z0 and K, and two dense primes q, q′ with orders ≥ Z0 and gcd(d_q, d_q′) > 1:
  - ν_K(qq′, ·) → the complete-model joint law as H → ∞, with error O(K·lcm/H).
  - The difference from the product of marginals is a fixed function of (q, q′, K), independent of H.
- **The difference is never zero (my proof).**
  - Its Fourier coefficient at a mixed (ξ, ξ′) is c(ξ,ξ′)^K − c(ξ)^K c(ξ′)^K.
  - If these all vanished, then |c(ξ,ξ′)| = |c(ξ)||c(ξ′)| for every mixed pair.
  - But Parseval gives Σ_mixed |c(ξ,ξ′)|² − Σ_mixed |c(ξ)c(ξ′)|² = qq′(1/lcm(d_q, d_q′) − 1/(d_q d_q′)) > 0 whenever gcd(d_q, d_q′) > 1.
  - So max_c |difference| = c(q, q′, K) > 0, and the single term d = qq′ keeps Σ_d max_c|…| ≥ c > 0. It cannot be ≤ (log H)^{−B}.
- **Existence of such pairs for every Z0:** primes q ≡ 3 mod 8 have even order, and all but O(x^{1/5}) primes up to x have ord_q 2 ≥ q^{1/10}.
- **Numeric check (exact rationals), max_c |joint − product|:**

| (q, q′) | gcd of orders | K = 2 | K = 4 | K = 6 |
|---|---|---|---|---|
| (11, 19) | 2 | 5.6e−3 | 3.7e−5 | 2.5e−7 |
| (19, 43) | 2 | | | 4.6e−7 (K = 6) |
| (59, 67) | 2 | | | 1.9e−11 (K = 6) |
| (11, 7) | 1 | 0 | 0 | 0 |

  Nonzero whenever the orders share a factor, decaying in K as the two-prime bound predicts; exactly 0 for coprime orders.
- **Relevance:** F3 M2 §4 step 1 already uses a growing head Z0 = (log H)^{2/(A′−2)}. That is G2's fix (a), and its K-threshold arithmetic is consistent: K ≥ (B/(2c) + 1)/η0 up to constants.

## §4.1: restatement used correctly (caveat: original not checked)
- Kim (arXiv 1509.03768, Theorem 2.3, citing Bourgain, J. Anal. Math. 97 (2005)), which I read in the source, states: for every n and every subgroup H < Z_n^* with |H| > n^ε, max_{(m,n)=1} |Σ_{a∈H} e(ma/n)| < n^{−δ(ε)}|H|. δ depends only on ε, so it is uniform in n and in ω(n).
- **G2's application checks:**
  - H_e = ⟨2⟩ mod e has order T.
  - With complete periods, φ_e(ξ) = (1/T)Σ_{x∈H_e} e(ξx/e) + O(T/H).
  - T ≥ H^{η/4} and e ≤ H^{2+η} give T ≥ e^{η/(8+4η)}.
  - ξ ∈ Z_e^* exactly, because F3's mixed frequencies are reduced to their exact support e. This is the unit restriction the theorem needs; non-unit frequencies would need projections, as in Kim's Cor. 2.1.
  - e ≥ T ≥ H^{η/4}, so the saving e^{−ε} is a power of H.
- **Caveats:**
  - Both G2 and I rely on secondary restatements (Bourgain–Chang Remark 4.8 per G2, Kim's preprint per me). They agree; the original is paywalled and not checked.
  - Summing the per-frequency bound over e ≤ H^{2+η} needs K ≳ 4(2+η)/(εη), the usual large-fixed-K requirement.

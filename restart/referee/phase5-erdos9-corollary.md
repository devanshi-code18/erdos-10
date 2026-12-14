# Referee verdict: the Erdős #9 corollary of OC-density Theorem 4 (G3 report [internal], §1.3)

**Verdict: SOUND, with two corrections that must go into the paper.**
1. The "trepidation" conjecture must be stated for **odd** primes, with "**not** a multiple of any prime of P". Both literal readings in circulation are false as stated (§3).
2. A is a set of odd integers, so its natural density is **½·π_cov(2)**, not π_cov(2).

**Sources read:**
- erdosproblems.com/9 (page last edited 7 Apr 2026, cites [Er80, p.96]);
- the #9 forum thread (both comments);
- erdosproblemaday.com/report/9 (§4, "≤ 4 primes cannot cover");
- Formal Conjectures `Erdos9.lean`.

I could not reach the primary scan of [Er80] p.96 (the erdosproblems.ai library card covers other pages), so the Er80 wording is reconstructed from the problem page plus the forum correction.

## 1. Theorem 4's hypotheses at k = 2. Hold

**Theorem 2 at k = 2.** P(D_∞^{(2)} = 0) = π_cov(2). Theorem 1 (S(Y) → 0) does not depend on k, and Theorem F's per-class Cantelli step holds for every k ≥ 1. My phase-4 brute-force checks included k = 2.

**F1 Theorem 1 at k = 2 (from my phase-3 F1 referee, T1 SOUND).** Every k-dependent step works at k = 2, and k = 2 is the smallest k for which they all do:

| step | what it needs at k = 2 |
|---|---|
| diagonal | O(N·X·log X) = o(X·N²) needs N = L^k ≫ log X; at k = 2, N = L² ✓ |
| singular-series tail | τ_k(z) ≍ (log z)^{1−k}/(k−1) → 0; at k = 2 this is 1/log z → 0 (slowly) ✓ |
| uniform bound | E[1_{s≠s′}·S(s−s′)] = O(1) uses P(q \| s−s′) ≤ C₂·min(L, log₂q)^{−2} (Lemma 1; I computed the max constant 2.25 at k = 2) and Σ_q 1/(q(log q)²) < ∞. At k = 1 this sum diverges. ✓ |

**(a), unconditional.** A covered class kills every p + 2^k + 2^l with k, l ≥ 0, except when the remainder is itself a prime of Q; those are O((log x)²) exceptions. Exponent 0 is ≡ T mod every order, so there is no exponent-convention issue. A covered class need not kill n itself: at k = 2, −1 ∉ ⟨2⟩ mod 7. This is harmless, since primes have density 0.

**(b).** Restricting the exponents to [1, L]² only enlarges the failure set, so the upper bound is valid for #9's unrestricted exponents.

**UHL⁺ at k = 2** is F1's averaged one-sided Hardy–Littlewood bound for the shift family s − s′ = 2^a + 2^b − 2^c − 2^d, which has about L⁴ shifts. It is open, as at every k.

## 2. E₂ vs #9's set A: equal up to density zero

Let A = {odd n ≥ 1 : n ≠ p + 2^k + 2^l, k, l ≥ 0}, and F₂ = {odd n : n ≠ p + (≤ 2 powers of 2)} = {odd n : s₂(n−p) ≥ 3 for all primes p ≤ n}.

- **F₂ ⊆ A:** immediate.
- **A ∖ F₂ ⊆ {3} ∪ {odd primes}:**
  - p + 2^a with a ≥ 1 equals p + 2^{a−1} + 2^{a−1}, so it is not in A.
  - p + 2⁰ is odd only for p = 2, i.e. n = 3.
  - n = p is the zero-power case.
- So A Δ F₂ has density 0 ✓. (Theorem 4's "≤ k powers" and #9's "exactly two powers, equal allowed" agree.)

**Normalisation.** Theorem 4's density is relative to odd n: odd n are equidistributed mod the odd modulus P_Q. So under UHL⁺, **d(A) = ½·π_cov(2)** in the natural density on ℕ. Unconditionally, the lower density of A is ≥ ½·π_cov(2).

## 3. The exact form of the trepidation conjecture

**The page's literal text is false.** erdosproblems.com/9 says "for any finite set of primes P all large integers n can be written as n = m + 2^k + 2^l where m is a multiple of one of the primes in P." Counterexample: P = {7}. The sums 2^k + 2^l mod 7 take exactly the values {1, 2, 3, 4, 5, 6}, so no n ≡ 0 (mod 7) has 7 | n − 2^k − 2^l. The forum's correction ("not a multiple of any of the primes in P"; Erdős asks whether such n are multiples and conjectures the answer is no) is the meaningful statement.

**The corrected text is still false if 2 ∈ P and even n are allowed.** Take P = {2, 3, 5, 7, 13, 17, 241} and n ≡ 7629218 (mod 11184810), so that n − 1 lies in Erdős's 1950 class r = 7629217, where r − 2^l always has a factor in {3, 5, 7, 13, 17, 241}.
- If k, l ≥ 1, or k = l = 0, then m = n − 2^k − 2^l is even.
- If exactly one exponent is 0, then m = (n−1) − 2^l is divisible by a covering prime.

Computer check: for n = 7629218 + 11184810t, t = 1..40, and all 16,154 pairs with 2^k + 2^l < n, every m shares a prime with P (0 exceptions). With only the odd primes of P, every one of these n has an admissible pair. Erdős's own phrasing, quoted in the forum ("the first n odd primes"), restricts to odd primes. That is the correct reading.

**Statement for the paper (Erdős 1980, "with some trepidation", corrected):**

> For every finite set P of **odd** primes there is N₀(P) such that every integer N > N₀(P) can be written N = m + 2^k + 2^l with k, l ≥ 0, 2^k + 2^l < N, and m divisible by no prime of P.

This is equivalent to (i) the same statement for every finite set of primes, with N restricted to odd integers, and (ii) Erdős's "first n odd primes" form.

**Lemma (no proof needed beyond this).** The conjecture is false ⟺ there is a **two-power covering**: a finite set Q of odd primes and r mod ∏Q with gcd(r − 2^k − 2^l, ∏Q) > 1 for all k, l ≥ 0 ⟺ π_cov(2) > 0.
- *(⇐)* Take P = Q and N ≡ r (mod ∏Q). Every m is ≡ r − 2^k − 2^l ≡ 0 mod some q ∈ Q. (m = q itself is still a multiple of q.)
- *(⇒)* Take a failing N > 2^{2T+2}, where T = lcm_{q∈P} ord_q 2. Every class (α, β) mod T has representatives k, l ∈ [1, 2T] with 2^k + 2^l < N, so r = N mod ∏P is covered.
- *(π_cov)* A covered class has measure ≥ 1/∏Q > 0. Conversely, π_cov(2) > 0 requires some covered class.

## 4. Statement to put in the paper

> **Corollary (Erdős #9 and Erdős's 1980 covering conjecture).** Let A be the set of odd n ≥ 1 not of the form p + 2^k + 2^l (p prime, k, l ≥ 0), and let π_cov(2) be the supremum, over finite sets Q of odd primes, of the proportion of residues r mod ∏Q such that every r − 2^k − 2^l is divisible by some q ∈ Q.
> (i) *(Unconditional; classical.)* The lower density of A is at least ½·π_cov(2). So if Erdős's 1980 conjecture (stated above for odd primes) is false, A has positive lower density and #9 has a positive answer.
> (ii) *(Assuming UHL⁺ for the two-power family.)* A has natural density exactly ½·π_cov(2). Hence #9 has a positive answer **if and only if** Erdős's 1980 conjecture is false, i.e. iff a finite two-power covering exists. In particular, under UHL⁺, Erdős's belief that #9 "cannot be proved by covering systems" is equivalent to A having density 0.

Proof pointers: (i) is F1 Thm 1(a) at k = 2. (ii) is F1 Thm 1(b) at k = 2, OC-density Theorems 1 and 2 at k = 2 (= Theorem 4), §2 above, and the Lemma of §3.

**What is new:** only the "only if" direction of (ii). The infinite-obstruction measure P(D_∞^{(2)} = 0) could in principle be positive with no finite covering; Theorem 2 (via S(Y) → 0) rules that out. The forum's "precise restatement" remark is the heuristic version.

**Context to cite:**
- No covering with ≤ 4 odd primes exists (erdosproblemaday report 9, §4.3).
- Crocker 1971, Pan 2011 and Ding–Sun–Zhao 2026 give exceptions of density zero.

**Optional unconditional companion:** OC-density Theorem 3, part 1, at k = 2. For all but (π_cov(2) + ε)X odd n ∈ [X, 2X], at least c(2, ε)·V_z·H² pairs (a, b) make n − 2^a − 2^b free of primes ≤ (log X)³. Part 2 (all primes of order ≤ log₂ n) needs k ≥ K₅ and does **not** apply at k = 2.

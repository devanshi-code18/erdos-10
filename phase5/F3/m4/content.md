# F3 phase 5, milestone 4: X1's dimension-one head proof checked; consequences; T2′ numerics

Private. Labels: PROVED / CHECKED / HYPOTHESIS.

## 1. X1 (an internal note): the head bound (2) HOLDS and supersedes my C0 = 1 + ε′
I checked the one-step argument (3) and the iteration line by line. No gap found.
- **No distortion, so no (2/ρ_Q)θ loss.** The proof is a sequential local deletion: one test q at a time, conditioning only on the CRT blocks outside I(q) = {ℓ > Y : ℓ | d_q}, with Y = (log z)^B.
  - Lower step: U(E ∩ B_q) ≤ (U(E) + U(F∖E))(1/q + O(q^{-2})). Here F ⊃ E deletes the tests touching I(q), so F is measurable outside I(q). BGK applies on those fibers because the cosets have order ≥ √d_q > q^{1/20} (dense q).
  - Upper step: U(E ∩ B_q) ≥ a_q U(E) − Σ_deleted U(B_p B_q), using two-prime Fourier bound (1).
  - Interaction cost: Brun–Titchmarsh for p ≡ 1 mod ℓ (since ℓ | d_p | p − 1) gives a deleted mass ≪ (1 + log log z)/ℓ per ℓ, and |I(q)| ≤ log z. The total additive error is (log z)^{1−B+o(1)}, which is below the crude floor (log z)^{−C0/2−1} once B > C0 + 8.
- **No index tail (SM2) needed.** Exceptions are counted on the ORDER side, with polylog smoothness Y measured against the threshold √z0 = exp(½√log z) set by the two-scale split. Rankin together with Σ_{p: d_p = d} 1/p ≤ (1 + log d)/d makes them smaller than any power of 1/log z. My SM2 arose only because I used d^ε-powersmoothness, which has positive density among orders.
- **Iteration.** t = log z ↦ √t gives errors Σ O(t_j^{−2}), which converge. The base (orders ≤ e^{t*}) is a finite set. So U(G_z) ≍_K V(P), with C0 = 1 and an absolute constant.
- **Inputs:** atom lemma [R]; (5) [E], used only crudely and at the base; BGK; Bourgain [B3] (or the report's two-prime bound) for (1); Brun–Titchmarsh; Rankin.
- **Minor:** sparse tests use the atom exponent 4 (O(Y^{−2})). Exponent 3 would also do (O(Y^{−1})).
- My Lemma W2.1 / Prop W2.2 are superseded.

## 2. Consequence (PROVED from X1's (2)): the complete-model MS holds for the whole middle
X1's (2) is stated for every z. Taking z = H^η, with P = head ∪ all middle primes, gives U(avoid P) ≍ V(P) in the complete model. So F3's MS (and the complete-model part of MS♮(i)) holds, including the middle.

**What remains is only the box transfer of the middle**, i.e. level-≤ H^{1/2−ε} sandwich weights (referee item 1). Exact obstruction:
- The local deletion conditions on all blocks outside I(q). In the box, the joint law of (a mod R_q, a mod M_F) is degenerate once M_F ≫ E. A huge-period avoidance event can correlate with a mod R_q in [0, E), so the argument does not run in the box.
- A β-sieve over the middle at level H^{1/2−ε} has ample depth: s ≈ 1/(20η), gap e^{−s}V in the multiplicative case.
- Its boundary terms need divisor-level relative bounds U(G ∩ A_d ∩ E′) ≤ C^{ω(d)} U(G ∩ E′)/d, with ω(d) up to (log H)^{1−c′}.
- Local deletion gives only ADDITIVE errors, of size (log z)^{1+o(1)}/(Yq), which is far above V/d once d ≫ polylog.
- [B3] and (1) need non-concentration or bounded ω, so concentrated divisors (small lcm of orders: G2's cliques) remain.

Precise missing piece: a fundamental lemma (level H^{1/2−ε}) for the non-multiplicative middle system, equivalently divisor-level multi-prime upper bounds for concentrated d. This is unchanged from CL.

## 3. W2d (T2′) numerics: CHECKED, strongly supportive
`atom3.py`: max over r of #{(a,b,c) ∈ [0,E)³ : 2^a + 2^b + 2^c ≡ r (mod q)}, for random primes q of the stated size with ord_q 2 ≥ E (trivial bound E²; T2′ needs E^{2−κ}).

| E | q ≈ E^{1.5} | q ≈ E² | q ≈ E³ | q ≈ E⁴ | q ≈ E⁶ |
|---|---|---|---|---|---|
| 40 | 420 | 150 | 24 | 12 | 6 |
| 64 | 654 | 288 | 30 | 12 | 6 |

Each entry is the max over 7–8 primes. Reading:
- For q ≥ E³ the atom is O(1): 6 = 3! (one unordered triple) or 12. It does not grow with E. So for q > H^L (L ≥ 3), Pr_box(A_q) ≈ K!·E^{−K}·(small), far below the 1/E used in T2(b).
- For q ≤ E² the atom is about E³/q·(const), as expected.
- Proof status: OPEN. Needed: a bound on the additive energy of short orbits {2^a : a < E} mod q, for q ≥ E^L and ord ≥ E. Counting prime divisors of the differences s(t) − s(t′) loses too much on average for an adversarial prime set. A sum-product/Stepanov-type short-orbit energy bound would close T2′. With X1's C0 = 1, T2′ is no longer needed for the head floor. It would still remove the A/(L log H) constraint on L.

## 4. Status of NC_K
- Head floor: closed (X1).
- Complete-model middle: closed (X1's (2) at z = H^η).
- Box transfer of the middle: open (CL at divisor level).
- Tail: S′.

# F3 phase 5, milestone 3: W4 (HS mass) and W2 (the dimension-one head floor)

Private. Labels: PROVED / CHECKED / HYPOTHESIS. Target per referee verdict [internal]: MS♮, a dimension-one floor including the head, sieve-certified at level ≤ H^{1/2−ε}, together with the near-middle tail interface.

## Verdict
- **W4 does not close HS.** The mass of near-head (and exposed) primes is heuristically a constant of order 1, not small. So HS can never be a union bound: those primes must join an enlarged head, which is exactly what MS♮(i) asks for. OpenAI 011 can only supply the q − 1 side; the index side, ord_q 2 = (q − 1)/i_q, needs an Artin-type tail.
- **W2: the distortion method reaches C0 = 1 + ε′ at best, not C0 = 1.**
  - The main loss in (5) is identified, and the part removable by a pointwise atom bound is PROVED.
  - What is left is the mass of dense primes with powersmooth order. Bounding it needs (SM1), provable in outline, plus (SM2), an index tail known only conditionally in the middle index range.
  - C0 = 1 exactly needs either a non-distortion argument, or (T2′), an improved big-prime loss, under which C0 = 1 + ε′ would suffice.
- **CHECKED:** a held-out numerical test of the head floor is flat in Z (§3). This is consistent with C0 = 1 for a greedy adversary.

## 1. W4: HS mass
Near-head primes are middle primes q with small relative order t_q = d_q/gcd(d_q, L_head) ≤ T. The extreme case t_q = 1 is X1's "exposed" primes, which are deterministic on head fibers.
- **Heuristic size.** The density of primes q whose order is y-powersmooth up to a factor t is about ρ(log q/log y)/t. Summed with weight 1/q:
  Σ ≈ Σ_{t≤T} (1/t)·∫_1^∞ ρ(u) du/u ≈ 0.5·log T,
  with ∫_1^2 (1 − log u) du/u = log 2 − (log 2)²/2 ≈ 0.453 plus a small tail. This is bounded for bounded T, recurs at every head scale, and is never small.
- **Exposed primes.** X1 and the referee prove this mass is a positive constant (Bombieri–Vinogradov plus Selberg; toy value 0.03).
- **Consequence (PROVED from the size):** no choice of thresholds makes the near-head conditional excess a small union bound. The excess per prime can be as large as K^{−1/2} rather than 1/q, and the mass is Θ(log T). So HS is not a separate lemma: these primes must sit inside the dimension-one floor, as an enlarged head.
- **What OpenAI 011 (Poisson–Dirichlet law for the large prime factors of q − 1) can give.**
  - It describes q − 1 for typical q. An upper bound for shifted smooth primes is already available unconditionally: an upper linear sieve for "n + 1 prime" on y-smooth n, with Harper's Bombieri–Vinogradov for smooth numbers (2012) at level x^{1/2−ε}, gives #{q ≤ x : q − 1 is y-smooth} ≤ (4 + o(1))·Ψ(x, y)/log x. This is (SM1) in outline; the details still need writing.
  - Near-head is a condition on ord_q 2 = (q − 1)/i_q. A large index i_q can absorb the rough part of q − 1. Controlling that needs Σ_{q: i_q > q^δ} 1/q = o_δ(log log x), the index tail (SM2).
  - (SM2) is known under GRH (Hooley-type). Unconditionally it is open in the index range [(log x)^c, x^{1/2}]: Chebotarev covers small indices, and counting prime divisors of 2^m − 1 covers indices ≥ x^{1/2+ε}.
- Caveat: I did not read the 011 paper itself this round. Its use above is as described by G3.

## 2. W2: the head part of MS♮(i), i.e. (5) with C0 = 1
**Loss accounting in the proof of (5)** (report, "Probability of survival in the complete residue model"):
- (L1) Head (orders Q-smooth, Q fixed): the factor ρ_Q. A constant, harmless.
- (L2) Entropy per layer, bounded there by 2α_q. Improvable to (1 + O(δ_q))·α_q, because the conditional density is 1/(1 − α_q) when α_q ≤ δ_q, and P(α_q > δ_q) ≤ E[α_q²]/δ_q².
- (L3) Final step: U(G) ≥ exp(−(D(ν‖U) + log 2)/ν(G)), and the report has ν(G) ≥ 1/2. That doubles the exponent. Fix: take Q large so the leaks are ≤ ε, so ν(G) ≥ 1 − ε.
- (L4) **Main loss.** The report bounds E_ν f_p ≤ (2/ρ_Q)·θ(d_p)·E_U f_p for every dense prime p. The constant 2/ρ_Q ≫ 1 multiplies the whole dense mass, giving C0 ≍ (2/ρ_Q)·E[θ].

**Lemma W2.1 (PROVED).** Let p be dense, with top prime power q^j ∥ d_p satisfying q^j ≥ d_p^ε. For ANY law ν on the history coordinates,
  E_ν f_p ≤ 1/p + C_A·d_p^{−εA}.
Proof: given the history, the q-coordinate is uniform and the one-draw laws are cosets of the subgroup of order q^j. The atom lemma [R] bounds f_p pointwise by 1/p + C_A q^{−jA} ≤ 1/p + C_A d_p^{−εA}. ∎
Since there are fewer than d primes of order d, Σ_p C_A d_p^{−εA} < ∞ once A > 2/ε. So these primes cost (1 + o(1))·Σ 1/p + O(1) in D(ν‖U), with no 2/ρ_Q factor.

**Proposition W2.2** (PROVED from Lemma W2.1 together with (L2) and (L3); HYPOTHESIS input (SM)). Let
  c(ε) := limsup_x (log log x)^{−1}·Σ_{p ≤ x dense, every prime power of d_p < d_p^ε} 1/p.
Then (5) holds with C0 = (1 + (2/ρ_Q)·C_θ·c(ε))/(1 − ε_Q). Hence:
- (SM) c(ε) → 0 as ε → 0 implies C0 = 1 + ε′ for every ε′ > 0. Choose Q first, then ε.
- (SM) ⇐ (SM1) + (SM2). If the order is powersmooth, then either q − 1 is nearly smooth, which (SM1) controls (density about ρ(1/ε) → 0), or i_q is large, which (SM2) controls.

**Why C0 = 1 + ε′ is not enough** (agreeing with the referee's quantitative gap):
- The big-prime loss T2(b) (q > H^L, d_q ≥ H) is ≍ A/(L log H), with L fixed by Bourgain–Chang uniformity.
- C0 = 1 + ε′ gives survival about (log H)^{−1−ε′}, which loses by (log H)^{ε′}.
- Two ways out:
  - (a) Exact C0 = 1. This needs second-moment control of the bias E_ν f_p − 1/p over the powersmooth-order primes: a covariance bound, not a pointwise one. Open.
  - (b) (T2′): show Σ_{q∈P, q>H^L, d_q≥H} Pr_box(A_q) = o((log H)^{−1−ε′}) uniformly. Each such prime currently costs 1/E, which is far above 1/q. A two-variable count, #{(a,b) ∈ [0,E)² : 2^a + 2^b ≡ r mod q} ≪ E^{2−κ} for q with d_q ≥ H (an incomplete-orbit version of Garcia–Voloch / Heath-Brown–Konyagin), would give Pr(A_q) ≤ E^{−κ}/E and T2 = o(1/log H). Then (a) is unnecessary.

## 3. CHECKED: held-out test of the head floor
`headfloor2.py` (on the phase-5 node):
- head = ALL odd primes with ord_p 2 ≤ Z;
- the complete model, sampled through independent prime-power components of the exponents mod lcm(1..Z);
- a greedy adversary (primes in increasing order, residue = most common value among current survivors), fitted on sample A and evaluated on an independent sample B (holdout), which removes overfitting.

| Z | K | primes | holdout survival | /Π(1−1/p) | /Π(1−a_p) | in-sample /Π(1−1/p) |
|---|---|---|---|---|---|---|
| 24 | 6 | 24 | 0.26831 | 0.957 | 1.000 | 0.943 |
| 48 | 6 | 64 | 0.23239 | 0.957 | 1.013 | 0.926 |
| 72 | 6 | 111 | 0.20731 | 0.951 | 1.013 | 0.907 |

- Earlier runs without holdout (K = 4 and 6, Z = 12..72) showed a slow in-sample drift: 0.845 → 0.761 at K = 4 and 0.956 → 0.900 at K = 6.
- The holdout shows that drift was overfitting by the greedy adversary. Evaluated honestly, survival relative to Π(1 − 1/p) is flat in Z, and survival is ≥ Π(1 − a_p).
- Combined with the referee's exact minima (ratio about 0.72, flat, at K = 3, Λ ≤ 96), this is evidence for C0 = 1. Limits: a greedy adversary rather than the exact minimum, and Z ≤ 72.

## 4. Updated work split
| Piece | Content | Estimate | Status |
|---|---|---|---|
| W2a | Refined distortion write-up: (L2), (L3), Lemma W2.1, Prop W2.2 | 1 day | lemma and proposition PROVED (sketch to write) |
| W2b | (SM1) via Harper's Bombieri–Vinogradov plus the upper sieve, with the precise smooth-number range | 2–3 days | outline |
| W2c | (SM2), the index tail | unconditionally open in the middle index range; GRH-conditional is standard | — |
| W2d | (T2′), incomplete-orbit pair counts mod large q, which would make C0 = 1 + ε′ enough | 2–3 days to test, numerics first | not started |
| W1, W3 | unchanged (milestone 2) | — | — |

Next: W2d numerics (cheap, and decisive for which route matters), then W2a write-up.

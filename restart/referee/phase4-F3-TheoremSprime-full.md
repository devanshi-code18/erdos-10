# Referee verdicts: F3 Theorem S′, full pass on the v2 write-up (Dec 14, private)

**Overall: Theorem S′ is SOUND.** Every step checks, with the constraint c′ < min(1/3, 1/C0). The only external inputs are:
- the report's (5);
- the report's coding and transfer;
- Bazzi–Razborov;
- the refereed atom lemma;
- Bourgain–Chang Cor 4.5, which I checked against the source.

One checklist item resolves in the theorem's favour: C0 does not depend on K, so c′ can be taken absolute. One wording fix is needed in the Corollary (parity).

| Item | Verdict |
|---|---|
| Parameters: c′ < min(1/3, 1/C0), M_i ≤ Z1^k, (N+1)^k monomials, k = O((log Z1)²), log E ≥ C1(log 3Z1)³ | SOUND |
| Two-sided sandwich (Bazzi–Razborov plus LP duality) | SOUND |
| Fixed-depth Bonferroni with r(η) | SOUND |
| Lemma T: Bourgain–Chang Cor 4.5 on progressions, C0 = r+1, t_q ≥ H^{η−o(1)} | SOUND (Cor 4.5 checked against the source) |
| Does C0 in (5) depend on K? | No: C0 := C0(K_univ) works for every K ≥ K_univ. So c′ can be absolute |
| Explicit K(η) | SOUND, complete; ineffective |
| §5 big primes, §6 conclusion | SOUND |
| Corollary | SOUND for odd n; needs a parity remark for even n (minor) |

## Parameters and transfer: SOUND
- **Monomial moduli.** A k-bit monomial touches ≤ k coordinates, each with modulus D = ℓ^v ≤ Z1. Under the lift, E[χ_S | t] depends only on the touched residues, so M_i ≤ Z1^k.
- **Counts.** There are (N+1)^k monomials, with N = O_K(Z1 log 3Z1). The CNF size is S = Z1^{O_K(1)}: Z1² primes, d^K tuples, and (2b+1)^{Kω(d)} = Z1^{O(K)} prefix terms each.
- **Degree.** ε = δ0η²/80 gives log(1/ε) = C0 log log 3Z1 + O(log 1/η), so k = O_{K,η}((log Z1)²).
- **Transfer error.** It is (1+ε)(N+1)^k·K Z1^k/E = exp(O((log H)^{3c′}))/E. This is H^{o(1)}/E iff c′ < 1/3, which matches the report's log E ≥ C1(log 3Z)³.
- **Joint TV.** The box residues mod M_i are within joint TV Σ_i M_i/E of the complete-model projection, which is uniform on ∏ Z/M_i by CRT.
- **(H1)** ρ ≥ δ0 − 2.1ε (written as −3ε; fine). Uses F − P_− ≥ 0, dR/dV ≤ (1 − 1/(8m_c))^{−m_c} ≤ 2, and (5).
- **(H2)** E(P_+ − P_−) ≤ 4ε + ε/5, so ρ − 5ε ≤ E P_− and E P_+ ≤ ρ + 5ε.
- **(H3)** M_i = H^{o(1)}.
- I did not rule on the c′ < 1/2 remark (refined block coding); it is unused.

## Sandwich: SOUND
- **Fooling statement.** Bazzi (SIAM J. Comput. 2009), simplified by Razborov: k-wise uniform bits fool m-clause CNFs of any width to error ε for k = O(log²(m/ε)).
- **LP primal.** Minimise or maximise Σ_x D(x)F(x) over D ≥ 0 with E_D χ_S = 1[S = ∅] for |S| ≤ k. This is feasible (D = V) and finite.
- **LP dual.** P = Σ c_S χ_S with P ≤ F (respectively P ≥ F), and objective c_∅ = E_V P. Strong duality gives P_− and P_+ with E_V|F − P_±| ≤ ε.
- **Coefficients.** |ĉ_S| ≤ E_V|P_±| ≤ 1 + ε, via P_+ ≥ F ≥ 0 and |P_−| ≤ F + (F − P_−).
- **Pointwise.** The sandwich P_− ≤ 1_G ≤ P_+ holds on bits, and multiplying by 1_{A_T}(t) ≥ 0 preserves it.

## Bonferroni with r(η): SOUND
- For odd r, 1_{X=0} ≥ Σ_{j≤r}(−1)^j C(X,j) pointwise. After multiplying by 1_G and taking expectations, use Lemma T's lower bound at even j and its upper bound at odd j. The j = 0 term is exactly ρ.
- **Main term.** S_r := Σ_{j≤r}(−1)^jσ_j satisfies S_r ≥ ∏(1 − 1/q) − σ_{r+1} (Bonferroni for independent events). σ_{r+1} ≤ M^{r+1}/(r+1)!, and M ≤ log(1/η) + o(1), because T1 ⊂ primes in (H^η, 2H]. Mertens gives ∏_{T1}(1 − 1/q) ≥ η(1 − o(1)) and Σσ_j ≤ (1 + o(1))/η.
- **Numbers.** δ0η[(1 − 3η²/80)(7/8) − 1/16] − o(δ0η) ≥ 0.779δ0η ≥ 0.75δ0η.
- **Error term.** (r+1)(2H)^r H^{−ε_BC K/2 + o(1)} ≤ H^{−2+o(1)} for K ≥ 2(r+2)/ε_BC.
- **Values of r (my computation):** r(1/2) = 5, r(1/10) = 11, r(1/100) = 19. In general r ≈ e·log(1/η).

## Lemma T and Bourgain–Chang: SOUND
- **Source check** (Bourgain–Chang preprint, math.ucr.edu):
  - "Few prime factors" means q = ∏ p_α^{ν_α} with Σν_α < C0.
  - Cor 4.5: if q has few prime factors, θ ∈ Z_q^* and ord_p(θ) > q^δ for all p | q, then for t > q^δ, max_{ξ∈Z_q^*} |Σ_{s=1}^{t} e_q(ξθ^s)| < t^{1−ε(δ,C0)}.
  - The write-up uses exactly this.
- **Application:**
  - N′ = N_T/gcd(ξ, N_T) is squarefree with ≤ r primes (Σν ≤ r < r+1), and ξ′ is a unit.
  - The progression a = b_i + M_i j becomes a Cor 4.5 sum with θ = 2^{M_i} and unit coefficient ξ′2^{b_i}θ^{−1}.
  - **t_q:** ord_q θ = d_q/gcd(d_q, M_i) ≥ H^η/H^{o(1)} > (2H)^{η/2} ≥ N′^δ, with δ = η/(2r).
  - Length E_{b_i} ≥ H^{1−o(1)} > N′^δ.
  - Untouched exponents have M_i = 1 and θ = 2.
  - So |φ_i| ≤ H^{−ε_BC/2} uniformly in b, and |Pr(A_T | b) − 1/N_T| ≤ H^{−ε_BC K/2}.
  - Summing over the H^{o(1)} monomials with coefficients ≤ 1 + ε, and applying (H2), gives Lemma T.
- **§5(a)** (one prime: C0 = 2, θ = 2, δ = η/6) also fits Cor 4.5: q ≤ H³ gives q^{η/6} ≤ H^{η/2} < d_q.

## Does C0 depend on K? No (resolves F3's checklist item 1)
- (5) holds at K_univ for all residue choices.
- For K > K_univ, condition the complete model on the coordinates of a_{K_univ+1}, …, a_K. These fix c_q = Σ_{i>K_univ} 2^{a_i} mod q for every q. The event becomes avoidance at budget K_univ with residues r_q − c_q, which has probability ≥ (log 3Z)^{−C0(K_univ)}. Averaging gives U(G_K) ≥ (log 3Z)^{−C0(K_univ)}.
- So C0 := C0(K_univ) is absolute and works for every K ≥ K_univ, odd K included.
- Consequence: c′ can be any absolute number in (0, min(1/3, 1/C0)), independent of η. Only K and H0 depend on η. This is a mild strengthening of the stated theorem.
- Status of (5): it is [E] (the earlier report's paper proof). Its standalone re-derivation, A02's LOWER_TAIL (4), was refereed SOUND in this project (M6).

## K(η): SOUND
K = the least even integer ≥ max(K_univ, K_atom(3/η), 2(r+2)/ε_BC, 3/ε_1). Each term traces to exactly one use:

| Term | Used in | What it gives |
|---|---|---|
| K_univ | (5) | head survival |
| K_atom(3/η) | §5(c) | M_K ≤ 1/q + C d^{−3/η} ≤ (1 + C)H^{−3} |
| 2(r+2)/ε_BC | Lemma T / Bonferroni | error H^{−2} |
| 3/ε_1 | §5(a) | AH·E^{−3} |

- Nothing else needs K, and K does not depend on A.
- K is ineffective, because ε_BC = ε(η/(2r), r+1), ε_1 = ε(η/6, 2), K_univ and K_atom all come from sum-product theory.
- K(η) → ∞ as η → 0, as stated in §8.

## §5 and §6: SOUND
- **(a) A′H < q ≤ H³.** Fourier gives Pr(A_q) ≤ 1/q + max|φ|^K. With |T2 ∩ (2H, H³]| ≤ AH/log2(2H), Σ1/q ≤ A/(2 log2 2H).
- **(b) q > H³, d_q ≥ H > E.** For fixed a_2, …, a_K at most one a_1 works, so Pr(A_q) ≤ 1/E. There are ≤ AH/(3 log2 H) such q.
- **(c) q > H³, H^η ≤ d_q < H.** (1 + d_q/E)^K M_K(q) ≤ 3^K(1 + C)H^{−3}.
- **Total.** (7A/6)/log2 H + O(H^{−2}). This is ≤ 0.25δ0η once (log H)^{1−c′C0} ≫ A/η, i.e. for H ≥ H0. Every prime of P lies in P_h, T1 or T2, so survival ≥ 0.5δ0η·E^K.

## Corollary: parity wording (minor)
- As stated (values n − s(t) coprime to every odd q ∈ P) it is correct. The bookkeeping checks: s(t) ≤ K 2^{E−1} < n/2, repeats ≤ K²E^{K−1}, ≤ K! tuples per value.
- For the covering interpretation with 2 allowed in W:
  - **Odd n:** restrict to exponents ≥ 1, so s is even and n − s is odd. This costs O(K/E) = o(δ0η).
  - **Even n:** 2 kills every even-s value, and odd-s tuples are only an O(K/E) fraction, so the theorem gives nothing directly. Use n − 1 plus one unit, i.e. budget K + 1, as in the earlier report.
- Say this in the Corollary.

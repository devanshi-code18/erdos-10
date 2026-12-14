# Referee note: F3 Theorem S′ (milestone 2), the t_q claim (Dec 14, private)

This is a targeted check of the milestone-2 text, not a full referee of S′. The full write-up is still to come.

| Point | Verdict |
|---|---|
| t_q claim ("t_q ≥ H^{η−o(1)} for tail primes") | SOUND if c′ < 1/3 |
| Head transfer parameters as written in S′ (step 1) | GAP (misquoted from the report; fixable): the constraint must be c′ < min(1/3, 1/C0), not min(1/2, 1/C0) |

## Why the parameters are off
- **S′ step 1 states three things:**
  - monomials depend on a_i mod M_i with Σ_i log₂M_i ≤ k = O_K((log Z1)²);
  - there are 2^{O(k)} monomials;
  - the box transfer is valid when log H ≥ C1(log 3Z1)², i.e. c′ < 1/2.
- **The report's own transfer (report.md, after the Bazzi–Razborov step) says otherwise:**
  - "A monomial in at most k bits touches coordinates whose combined modulus for any one exponent is at most Z^k."
  - There are at most (N+1)^k monomials, with N = O_K(Z log 3Z) bits.
  - The error is ≪ (N+1)^k Z^k/E, which is ≤ ε only if log E ≥ C1(log 3Z)³.
  - That is why the report's pointwise sieve stops at Z = exp(c(log log n)^{1/3}).
- **The reason** is the block coding. A coordinate mod D = q^v (D ≤ Z) is encoded by b bits through ⌊Dt/2^b⌋ = reversed q-adic digits. Bit j of t depends on the coordinate modulo roughly 2^j, so one deep bit can require the full residue mod D. So k bits spread over k blocks give a modulus up to Z^k, not 2^k:
  - Σ log₂M_i ≤ k·log₂Z = O((log Z1)³);
  - the monomial count is exp(O(k log Z1)) = exp(O((log Z1)³)).

## t_q claim
- t_q = d_q/gcd(d_q, M_i) ≥ d_q/M_i ≥ H^η·exp(−O((log Z1)³)) = H^η·exp(−O((log H)^{3c′})).
- **c′ < 1/3:** M_i = H^{o(1)}, so t_q ≥ H^{η−o(1)}. The step-2 Bourgain–Chang hypotheses then hold: per-prime order of θ = 2^{M_i} is ≥ H^{η−o(1)} > N^{η/(3r)} for N ≤ (A′H)^r, and progression length H/M_i ≥ H^{1−o(1)}. The step-3 one-prime hypotheses hold too.
- **c′ ∈ [1/3, 1/2):** M_i can exceed H. Then gcd(d_q, M_i) can be ≍ d_q (for example d_q = 2g with g | lcm of the head orders), the t_q lower bound is vacuous, and the box transfer fails as well. This is exactly the NC_K head/tail (HS) problem.
- **Error terms** in steps 1–2 change from 2^{O(k)} to exp(O((log Z1)³)) = H^{o(1)} for c′ < 1/3. That is harmless for "K − 2 > (r+1)/ε″ + o(1)".

## Fix
- Replace c′ < min(1/2, 1/C0) by c′ < min(1/3, 1/C0).
- Replace "Σ log₂M_i ≤ k" by "log M_i ≤ k log Z1".
- Replace "2^{O(k)} monomials" by "(N+1)^k".

With these changes the t_q claim and the rest of steps 1–4 go through on the points I checked: the sandwich P_− ≤ 1_G ≤ P_+ using Razborov's J (J = 0 where B = 0), the odd-depth Bonferroni with main term ρ(∏(1−1/q) − M^{r+1}/(r+1)!), and the absolute losses for q > H^L against ρ·η, which need c′C0 < 1. The head class becomes orders ≤ exp((log H)^{c′}) with c′ < 1/3.

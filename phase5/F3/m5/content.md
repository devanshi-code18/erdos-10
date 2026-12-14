# F3 phase 5, milestone 5: box local deletion

Private. Labels: PROVED / CHECKED / HYPOTHESIS. Notation follows S′/S″ and X1 (an internal note).

## Verdict
- A box local deletion with additive error (log z)^{1−B} does NOT survive. The error is no longer driven by the deleted tests: in the box it involves all of F. Handling the larger blocks with incomplete sums cannot repair this (§1–2).
- PROVED reduction (§3): box deletion is equivalent to one-sided small-period brackets of the prefix events. These are the same objects as X1's MS♮ weights, so box deletion is not an easier route.
- New positive result, Theorem S‴ (§4): NC_K holds whenever the middle orders have a common period P_mid ≤ H^{1−ε}, with any middle mass. This complements X1's pure-clique case, which allows a larger period but needs negligible mass.

## 1. Where the deletion breaks in the box (PROVED)
**Complete model.** F (the prefix tests not touching I(q)) is measurable with respect to the blocks outside I(q). So Cov_U(1_F, 1_{B_q}) = 0 exactly, and the only error comes from the deleted tests, of mass ≪ (log z)^{1+o(1)}/(Yq).

**Box.** Write φ_q := 1_{B_q} − \hat B(0) on each g_q-fiber. Then

  Cov_box(1_F, 1_{B_q}) = Σ_{h : h_{R_q} ≠ 0} \hat{1}_{B_q}(h) · E_box[1_F e(−h·a/d_q)].

- The term E_box[1_F e(−h·a/d_q)] is the discrepancy between box and complete model for F twisted by a character of period d_q. It vanishes in the complete model.
- The period M_F of F exceeds E^{1−ε}/d_q as soon as the prefix contains a few middle primes. Every test in F then contributes, not just the deleted ones.
- So the deletion's additive error is replaced by the full box-transfer discrepancy of F on residue cells mod d_q. That is the problem being solved, and the argument is circular.

## 2. Why incomplete sums and period reduction cannot help (PROVED)
- Expanding 1_F (a CNF over unboundedly many tests) into characters gives conductors m·d_q, with m up to the full product of the prefix primes.
- The box has only E^K points. For m > E^K the box law of s(a) mod m is supported on at most E^K residues, so P_box(A_m) ∈ {0} ∪ [E^{−K}, 1], against 1/m in the complete model. No incomplete or complete sum bound makes these terms individually small.
- Any cancellation must therefore be aggregate (a sieve).
- Available exponential-sum inputs:
  - Bourgain–Chang short-orbit bounds need a bounded number C0 of prime factors.
  - [B3] (CRAS 2007 Remark (2)) covers complete sums only, i.e. period ≤ E. It also excludes cliques.
  - Period reduction cannot create periodicity below E for an event of period ≫ E.
- Cliques make the absolute remainder sum diverge. An adversary can make the H^{10η−o(1)} middle primes sharing a large ℓ > Y all hit at one point of an ℓ-fiber. Then Σ_{clique d ≤ D} P(A_d) is astronomically large. Only a positivity-exploiting argument (deletion, Janson/FKG-type) can absorb this, and deletion needs exact CRT independence, which the box lacks above period E.

## 3. Reduction (PROVED): box deletion is equivalent to small-period brackets
**(⇐)** Suppose every prefix event F has brackets w^− ≤ 1_F ≤ w^+ built from sieve monomials of period ≤ D, with E[w^+ − w^−] ≤ δ. Then:
- E_box[w^− φ_q] = E_U[w^− φ_q] + O(K D d_q/E) = O(KDd_q/E). Here E_U[w^− φ_q] = 0, because w^− is a combination of products of tests not touching I(q).
- |E_box[(1_F − w^−)φ_q]| ≤ E_box[(w^+ − w^−)|φ_q|] ≤ (2/q + o(1/q))·δ, by periodicity, since D·d_q ≤ E^{1−ε}.
- So each box deletion step has error ≪ δ/q + KDd_q/E. The total over the middle is ≪ δ log log H.
- This needs δ ≪ V/log log H (a relative gap o(1/log log H)) and level D ≤ (E/d_q)^{1/2−ε}, by the referee's Σ_{d≤D}|λ_d|·d/E accounting.

**(⇒)** Brackets of that quality already give the box transfer directly, with no deletion step.

**Consequence:** box deletion is equivalent to MS♮ weights (X1's assignment), at level H^{1/2−η/2−ε}.

## 4. Theorem S‴ (PROVED, sketch at referee level): middle with polynomial common period
**Statement.** Let A ≥ 1, η, c′ be as in S′, and ε > 0. Let P = head ∪ middle ∪ tail with:
- ΠP ≤ 2^{AH};
- head orders ≤ Z1;
- tail orders ≥ H^η;
- every middle prime (Z1 < d_q < H^η) having d_q | P_mid for one integer P_mid ≤ H^{1−ε}. Any number of middle primes and any reciprocal mass are allowed.

Then for even K ≥ K(η, ε) there are ≫ E^K/log H surviving tuples.

**Proof.**
1. **Middle is periodic.** Mid := ∩_{middle} B_q^c has period P_mid ≤ H^{1−ε}. The S′ sandwich P_− ≤ 1_G ≤ P_+ has monomial moduli M_i ≤ H^{o(1)} and coefficient mass H^{o(1)}. So each P_± ·1_Mid is a combination of functions of period ≤ H^{1−ε+o(1)}. Box versus complete total variation is ≤ K·H^{1−ε+o(1)}/E per monomial, H^{−ε+o(1)} in total. The sandwich gap is E[(P_+ − P_−)1_Mid] ≤ E[P_+ − P_−] = O((log H)^{−3}).
2. **Complete-model floor.** X1's (2) at z = max middle order gives U(G ∩ Mid) ≍_K V(head ∪ middle) ≫ 1/log(H^{10η}) ≫ 1/log H. Sparse middle primes are absolute, as in S″.
3. **Tail primes q ≤ A′H with t_q := d_q/gcd(d_q, P_mid) ≥ H^{η/2}.** Run S′'s Lemma T on cells mod M_i·P_mid ≤ H^{1−ε+o(1)}.
   - Progression length ≥ H^{ε−o(1)}.
   - ord_q(2^{M_i P_mid}) ≥ t_q/M_i ≥ H^{η/2−o(1)}.
   - Bourgain–Chang Cor 4.5 applies with C0 = r+1 and δ < min(ε, η/2)/(4r), since N_T ≤ (A′H)^r.
   - The fixed-depth Bonferroni r(η) runs relative to the nonnegative weight P_± ·1_Mid, exactly as in S′ §4. Result ≥ (7η/8)·c/log H minus errors.
4. **Tail primes with t_q < H^{η/2}** ("near-middle", the referee's HS one level up). Then d_q = t·g with g | P_mid, t < H^{η/2} and g ≥ H^{η/2}. Their reciprocal mass is
   Σ_{t<H^{η/2}} Σ_{g | P_mid, g ≥ H^{η/2}} (1 + log tg)/(tg) ≤ (log H)²·τ(P_mid)·H^{−η/2} = H^{−η/2+o(1)},
   using τ(m) = m^{o(1)}. Each such q ≤ A′H has Pr_box(A_q) ≤ 1/q + E^{−ε_1 K} (Bourgain–Chang with one prime, order ≥ H^η ≥ q^{η/2}). So their total cost is H^{−η/2+o(1)} + A′H·E^{−ε_1 K}, which is negligible against 1/log H. These primes need no independence at all.
5. **Primes above A′H.** S′ §5 bounds, absolute: (A/A′ + 2A/L)/log₂H. Choose A′, L large.
6. Summing gives ≫ E^K/log H. ∎

**Scope.**
- Covers polynomial-period middles of arbitrary mass, e.g. all dense primes whose orders divide one P_mid ≤ H^{1−ε}, including heavy cliques of polynomial period.
- X1's pure clique allows period exp((log H)^C) but needs negligible mass.
- Neither covers middles whose orders have lcm ≫ H with mass ≫ (log H)^{−L}: that is the general case, MS♮ / CL.

## 5. Status of NC_K
| Part | Status |
|---|---|
| Head | closed (X1) |
| Complete-model middle | closed (X1) |
| Box: middle with polynomial common period | closed (S‴) |
| Box: pure clique, negligible mass | closed (X1) |
| Box: general middle | open; equivalent to MS♮ brackets (§3), obstructed by aggregate clique positivity (§2) |
| Tail | S′ |

# Referee verdicts: F3 phase 5 milestone 5, Theorem S‴ and the box-deletion reduction (Dec 14, private)

Source: an internal note. Input: X1's result (2), an internal note.

| Item | Verdict |
|---|---|
| Step 1: periodic middle, box = complete model through the S′ sandwich | SOUND (sandwich error must be ≤ (log H)^{−3}; harmless) |
| Step 2: dimension-one floor from X1 (2) | SOUND as an application. I checked (2)'s proof structure; it is the one non-elementary new input |
| Step 3: tail with t_q ≥ H^{η/2}, Lemma T on cells mod lcm(M_i, P_mid) | SOUND with the period-reduced Bourgain–Chang; K threshold is explicit |
| Step 4: near-middle tail (t_q < H^{η/2}) | Mass bound SOUND. The cost uses the unreduced Bourgain–Chang: GAP, fixed by period reduction (K threshold ×1/η) |
| Step 5: primes above A′H | SOUND (S′ §5 with period reduction) |
| **Theorem S‴ overall** | **SOUND**, given X1 (2) and the fix in step 4 |
| §3 "box deletion ⇔ MS♮ brackets" | (⇐) SOUND after an accounting fix to the level. "⇔" is overstated: only (⇐) is proved |
| §1–2 (deletion error = box discrepancy of F; no single-sum repair) | SOUND as identities and observations; necessity for brackets is not proved |

## Theorem S‴

### Step 1: SOUND
- Mid = ∩_{middle} B_q^c depends on each a_i mod P_mid, because every middle order divides P_mid.
- With c′ < 1/3, each S′ sandwich monomial depends on a_i mod M_i ≤ H^{o(1)}, and the coefficient mass is H^{o(1)} ((N+1)^k = exp(O((log Z1)³))). So each term of P_±·1_Mid depends only on a_i mod lcm(M_i, P_mid) ≤ H^{1−ε+o(1)}.
- Box vs complete differs by TV ≤ K·H^{1−ε+o(1)}/E per term, H^{−ε+o(1)} in total.
- **Sandwich bounds.** Since F − P_− ≥ 0 and 1_Mid ≤ 1:
  - E[(1_G − P_−)1_Mid] ≤ E_R(F − P_−) ≤ 2ε_sand, with the joint law "exponents uniform, bits lifted from head coordinates";
  - the same holds for P_+.
- **Parameter.** Choose ε_sand = (log H)^{−3}, not S′'s δ0η²/80, because the floor is now 1/log H. This gives log(1/ε_sand) = O(log log H) ≪ (log H)^{c′}, so k = O((log H)^{2c′}) is unchanged.

### Step 2: SOUND as an application
- X1's (2) holds for every z, every finite P with all orders ≤ z, and all targets, with c_K, C′_K independent of z.
- With P = head ∪ middle and z = H^η: U(G ∩ Mid) ≥ c_K·V(head ∪ middle) ≫_K 1/(10η·log H). Dense primes are < H^{10η}, and sparse primes have product bounded below.
- **What I checked in (2) itself:**
  - Splitting at z0 = exp(√log z) and Y = (log z)^B, "good" dense q have I(q)-blocks of order ≥ √d_q > q^{1/20}. BGK then gives 1/q + O(q^{−2}) on fibres outside I(q).
  - F is measurable outside I(q). Deleted tests have mass ≪ |I(q)|·(log log z)/Y by Brun–Titchmarsh through ℓ | d_p | p − 1, plus sparse atom mass O(ℓ^{−3}).
  - Both recurrences accumulate O((log z)(log log z)²/Y), against the relative scale U(G0)V(Pnew) ≫ (log z)^{−C0/2−1/2} from (5) at z0.
  - The iteration log z ↦ √log z has summable errors and a bounded base.
  - I found no error. I re-checked the argument but did not do a line-by-line referee pass. S‴ is conditional on (2).

### Step 3: SOUND (with period reduction)
- **Cells.** Condition on a_i mod L_i := lcm(M_i, P_mid) for every i. This fixes 1_Mid and each monomial. Each a_i then runs over a progression of length E/L_i ≥ H^{ε−o(1)}, with step θ_i = 2^{L_i}.
- **Relative order.** gcd(d_q, L_i) ≤ M_i·gcd(d_q, P_mid), so ord_q θ_i ≥ t_q/M_i ≥ H^{η/2−o(1)}.
- **Bourgain–Chang hypotheses** (preprint Cor 4.5 / CRAS Thm 2.5): conductors N′ | N_T ≤ (A′H)^r, C0 = r + 1, δ := min(ε, η/2)/(4r). Then:
  - order ≥ H^{η/2−o(1)} > N′^δ;
  - length ≥ H^{ε−o(1)} > N′^δ;
  - each prime > H^η ≥ N′^{δ}.
- **Range.** The length can exceed the order, so the period-reduced form is needed: |φ_i| ≤ 2·min(ord, length)^{−ε_BC} + N′^δ/length ≤ 3H^{−min(ε,η/2)·ε_BC+o(1)}, with ε_BC = ε(δ, r+1).
- **Equidistribution.** Pr(A_T | cell) = 1/N_T + O(3^K H^{−K·min(ε,η/2)·ε_BC+o(1)}), uniformly in the cell.
- **Bonferroni.** Run against the nonnegative weights P_±·1_Mid; the j = 0 term is ρ′ = Pr_box(G ∩ Mid).
  - Mass: M = Σ_{T1′} 1/q ≤ log(1/η) + o(1), so r = r(η) as in S′.
  - The main term is ≥ ρ′η(7/8 − o(1)) − O((log H)^{−3}/η) − H^{−2+o(1)}.
  - This needs K·min(ε, η/2)·ε_BC ≥ r + 2.

### Step 4: mass SOUND; cost needs period reduction
- **Mass.** d_q = t·g with g = gcd(d_q, P_mid) and t = t_q < H^{η/2}, so g > H^{η/2}. Using Σ_{p: d_p = d} 1/p ≤ (1 + log d)/d:
  Σ ≤ O(log H)·Σ_{t<H^{η/2}} 1/t·Σ_{g|P_mid, g>H^{η/2}} 1/g ≤ (log H)²·τ(P_mid)·H^{−η/2} = H^{−η/2+o(1)}.
- **Cost (GAP, fixed).** The write-up bounds Pr_box(A_q) ≤ 1/q + E^{−ε_1 K} using Bourgain–Chang with θ = 2 and length E. But d_q ≥ H^η can be < E, which is the range issue fixed earlier.
  - The period-reduced form gives Pr_box(A_q) ≤ 1/q + 3^K H^{−Kηε_1}.
  - The total is H^{−η/2+o(1)} + A′H·3^K H^{−Kηε_1}. This is negligible against η/log H once Kηε_1 ≥ 3.
- **Absolute accounting.** These primes need no independence, so the HS issue does not arise.

### Step 5: SOUND
- S′ §5 bounds apply, with period reduction in (a) (Kηε_1 ≥ 3); (b) and (c) are unchanged.
- The loss (A/A′ + 2A/L)/log₂H is below the floor once A′, L ≥ C·A/(c_Kη). Enlarging A′ does not change M = log(1/η) + o(1).

### K(η, ε)
K = the least even integer ≥ max(K_univ, K_X1, K_atom(3/η), (r+2)/(min(ε, η/2)·ε(δ, r+1)), 3/(ηε_1)), with δ = min(ε, η/2)/(4r) and r = r(η).
- K_X1 is X1's threshold for (1) and (2).
- K depends on (η, ε) only. c′ < min(1/3, 1/C0) is unaffected, and the conclusion is ≫_{η,K} E^K/log H.

### Scope
- **Covered:** every middle whose orders all divide one P_mid ≤ H^{1−ε}, with any mass, including heavy polynomial-period cliques.
- **Not covered:** middles whose order-lcm is ≫ H with mass ≫ (log H)^{−L}.
- The status table matches, with one caveat: "head closed" and "complete-model middle closed" both rest on X1 (2).

## §3 reduction: (⇐) SOUND after an accounting fix; "⇔" overstated
- **(⇐), direction correct.**
  - If the prefix brackets w^± are built from tests not touching I(q), then E_U[w^−φ_q] = 0, because on fibres outside I(q) the mean of φ_q is O(q^{−2}).
  - E[(w^+ − w^−)|φ_q|] ≤ (2/q + O(q^{−2}))·E[w^+ − w^−] in the complete model, because w^+ − w^− ≥ 0 and is measurable outside I(q).
- **Accounting fix 1 (coefficient sum).**
  - The box–complete error per step is not O(KDd_q/E). TV is applied to each sieve monomial (period ≤ D·d_q), and the coefficients sum to ≤ D.
  - So the error is O(K·D²·d_q/E). This is the source of the level (E/d_q)^{1/2−ε}.
- **Accounting fix 2 (unweighted sum).**
  - That error is absolute, not proportional to 1/q. Summed over the middle it counts primes, up to ~H^{10η} of them, not reciprocal mass.
  - So one needs Σ_{q∈mid} K·D_q²·d_q/E = o(V), e.g. D ≤ H^{1/2−6η−ε}, rather than H^{1/2−η/2−ε}.
  - This is a constant-factor change in the level exponent and has no qualitative effect.
- **(⇒) is not what is shown.** The text proves "brackets ⇒ transfer". The converse "deletion ⇒ brackets" is not proved.
  - §1's identity (deletion error = Σ_h \hat{1}_{B_q}(h)·E_box[1_F e(−h·a/d_q)]) proves that a deletion argument must control the box discrepancy of every prefix F twisted at period d_q.
  - It does not show that this control requires brackets.
  - Restate as: "box deletion reduces to, and adds nothing beyond, MS♮-type brackets". Label the converse HEURISTIC.
- **§2 is SOUND as observations.** P_box(A_m) ∈ {0} ∪ [E^{−K}, 1] is trivially true. That the clique-positivity mass makes absolute remainder sums diverge is correct. "Any cancellation must be aggregate" is a fair description, not a theorem.

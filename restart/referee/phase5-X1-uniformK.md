# Referee report: X1's uniform-budget upgrade, one fixed K_* for every A (Erdős #10, private)

Source: an internal note, §§1–9. §§1–8 repeat the fixed-gap proof I passed in 1156288570503840, which F3 also passed; [agent] is checking (6) and the two-cutoff estimate. This report covers the new §9 and the fixes.

Rudnev's theorem was checked against arXiv 1407.0426v5, Theorem 3, and de Zeeuw's short proof, arXiv 1612.02719, Theorem 1.1. I also ran a numeric sanity check of the energy bound.

**Overall: SOUND.** One absolute K_* works for every fixed A, with only H₀(A) depending on A. As before, the result is modular noncovering only.

| item | verdict |
|---|---|
| (1) Four-term concentration bound, and why a fixed cutoff H⁴ suffices | SOUND |
| (2) Big-prime loss for arbitrary A against a survivor floor ≍ 1/log H | SOUND |
| (3) Requested fixes (mine and F3's) present | YES, all |

## (1) Four-term concentration: SOUND

Setting: p > H⁴ and d_p ≥ H. Then S = {2^j mod p : j < E} has E distinct elements, because E ≤ H ≤ d_p. T = SS = {2^m : m ≤ 2E−2} has |T| ≤ 2E−1.

**Injection.** Map (s₁,s₂,s₃,s₄,u,u′), with s₁+s₂ = s₃+s₄ and u,u′ ∈ S, to:
- the point (t, v′, y) = (s₁u, 1/u′, s₂) ∈ T × S⁻¹ × S;
- the plane vX − t′Y + Z = y′, with (v, t′, y′) = (1/u, s₃u′, s₄).

Incidence holds: s₁ − s₃ + s₂ = s₄. The map is injective, since u, s₁, s₂, u′, s₃, s₄ are recovered in turn. Hence E²·𝓔⁺(S) ≤ I(P, Π), with |P| = |Π| = |T|E² ≤ 2E³.

**Rudnev's theorem, hypotheses checked against the source.** Theorem 3: m points, n planes in P³, m ≥ n, p ≠ 2, n = O(p²), k = maximum number of collinear planes; then I = O(m√n + km).
- m = n, which is allowed.
- p is odd.
- n ≤ 2E³ ≤ 2H³ < p², since p > H⁴. Only p ≫ H^{3/2} is needed here.
- The planes form the Cartesian grid S⁻¹ × (−T) × (−S) in the dual chart. A line in a Cartesian grid has a nonconstant coordinate that is injective along it, so k ≤ 2E−1. The point set is also a grid, so de Zeeuw's version, with k collinear points, applies equally.
- Result: I = O(E^{9/2} + E·E³), so 𝓔⁺(S) ≪ E^{5/2} with an absolute constant.

**From energy to atoms.** μ^{*4}(c) = Σ_x μ*μ(x)·μ*μ(c−x) ≤ ‖μ*μ‖₂² = 𝓔⁺/E⁴ ≪ E^{−3/2}. Further convolutions cannot raise the maximum atom. In the box each 2^{a_j} mod p is uniform on S, so P(B_p) ≪ H^{−3/2} for K ≥ 4, uniformly in the target.

**Numeric sanity check** (p prime in (E⁴, 4E⁴), E = 200…2000):
- 𝓔⁺(S) = 2E² − E exactly in all 8 cases, i.e. only trivial solutions.
- 𝓔⁺/E^{5/2} ranges from 0.14 down to 0.045.
- The atom bound 𝓔⁺/E⁴ ≈ 2/E² is far below E^{−3/2}.

The bound is very loose, but only its direction matters.

**Why a fixed cutoff gives a fixed K.**
- The incidence step works for every p > H⁴, so no A-dependent cutoff L₁ is needed above H⁴.
- Below H⁴, the one-prime Bourgain–Chang range (A′H, H⁴] has p ≤ H⁴, d_p ≥ p^{η/4} and length E ≥ p^{1/4}. These are fixed exponents, so one fixed K suffices.
- In the old argument the per-prime cost above H^{L₁} was 1/E. The total AH/(L₁E log₂H) ≍ A/(L₁ log H) had the same order as the survivor floor, which forced L₁ ≫ A. With the per-prime cost H^{−3/2}, the total becomes O(A·H^{−1/2}/log H) = o_A(1/log H), absorbed by H₀(A).

## (2) Big-prime loss for arbitrary A: SOUND

The survivor floor before big primes is c₁/log H, where c₁ depends only on the fixed sieve parameters. It does not depend on A or A′: Π ≫ 1/(bη log H), and c, C′, κ_* and r(η) are absolute.

| range | per-prime bound | total | depends on A? |
|---|---|---|---|
| p > H⁴, d_p ≥ H | ≪ H^{−3/2} (§9) | ≤ (AH/(4 log₂H))·CH^{−3/2} = O(A H^{−1/2}/log H) | o_A(1/log H): only H₀(A) |
| p > H⁴, H^η ≤ d_p < H | 3^K(1/p + C_D d_p^{−D}), D > 2/η | Σ_d d(H^{−4} + d^{−D}) = o(1), no budget used | no |
| A′H < p ≤ H⁴, d_p ≥ H^η | 1/p + O(H^{−D′}), D′ > 2, fixed K | ≤ A/(A′ log₂H) + o_A(1/log H) | fixed fraction once A′ = C·max(1,A) |
| p > A′H, d_p < H^η | sparse middle (p > X ≥ d_p^b) or head | sparse-middle O(Z^{2−b}); head primes inside G | no |

- With A′ = C·max(1,A), the intermediate loss is ≤ (ln 2)/(C ln H). This is below c₁/(4 log H) once C ≥ 4 ln 2/c₁, which is absolute.
- A′ enters elsewhere only through thresholds:
  - The tail mass is log(1/η) + log(1 + log A′/(η log H)) → log(1/η) for H ≥ H₀(A′), so the depth r = r(η) is unchanged.
  - In (6), the conductor m_j ≤ H^a(A′H)^r ≤ H^{a+r+1} for large H, so the Bourgain–Chang exponents, and hence K, do not depend on A′.
  - The sum Σ_J H^{a−L₀} ≤ (A′H)^r H^{a−L₀} = o(1/log H) holds for L₀ > a + r + 1 and H ≥ H₀(A′).
- Head primes of any size, including large sparse primes of order ≤ Z, are part of G. The head floor and the S′ sandwich depend only on the orders, not on A.
- Exponent tuples with repeated entries number O(K²H^{K−1}) = o(H^{K_*}/log H).

Conclusion: survivors ≫ H^{K_*}/log H with an absolute constant, for every fixed A and H ≥ H₀(A).

## (3) Requested fixes: all present

- Period-reduced Cor 4.5 or C. R. Thm 2.5 cited, with the period split written out (§6). Both checked against the sources in my previous report.
- Bourgain–Chang hypotheses (1)–(2) explicit (§6). The remaining conductor's primes are middle primes > x = H^ω and tail primes ≥ H^η. Small middle primes are frozen, so every prime is ≥ H^ω, a fixed power of m_j.
- The original K = K(A) statement is kept (§8). The upgrade is in §9.
- Uniformity over J explicit (§§6–7): L₀ > a + r + 1, Σ_{|J|≤r} 1/N_J = O_η(1).
- κ below target for the box aperture (§2: 2C_hδ ≤ κ_*/8; complete-model aperture κ_*Π/4; box aperture κ_*Π/2).
- F3's points: "at most three" strong tests (§5); Opera de Cribro Cor 6.10 cited (§2); per-exponent absorption with M_j* (§6); per-S sandwich uniformity (§7).
- Noncovering-only disclaimer in §§1, 8 and 9.

## Minor (optional)

1. In §8 the intermediate atom error O(H^{−D′}) is summed using the budget count, which makes it o_A(1/log H). Taking D′ > 4 makes it A-free without the budget. Cosmetic.
2. §9 needs only p ≫ H^{3/2+ε} for the incidence hypothesis. H⁴ is fine, and it also bounds the intermediate range.
3. Name the dependency chain for K_* explicitly: (6) exponents, atom exponents D_h and D > 2/η, the intermediate Bourgain–Chang saving, K ≥ 4 for §9, and K_univ. None of these depend on A.

## Status

With [agent]'s check of (6) and the two-cutoff estimate pending, the conclusion holds given the inputs used: the refereed dimension-one head bound, the atom lemma, BGK, Kim/Bourgain, Bourgain–Chang, Rudnev, the S′ sandwich and the fundamental lemma. That conclusion is the uniform statement: there is an absolute K_* such that for every A and H ≥ H₀(A), no set of odd primes with product ≤ 2^{AH} covers all sums of K_* powers of two below 2^H. It does not give primality of any remainder.

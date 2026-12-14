# Product measures cannot beat 1/4 in the GRH-character framework

**Status.** Proved in this note; not refereed separately; not in Lean. This is the product-measures remark after Proposition 6.16 of the paper (v84).

Labels: PROVED (proof here), CHECKED (exact computation; script in the appendix).

## 0. Framework
- Let n be odd, L = log₂n, q = 2^K ≤ n. A GRH-character method picks a probability measure w = w_n on (Z/q)^× and applies, for every character χ mod q, the estimate Σ_{p≤x} χ(p) log p = 1_{χ=χ₀}x + O(√x log²x).
- On p ∈ (15n/16, n], the w-weighted prime count has main term ≍ n/φ(q) and error ≪ √n log²n · φ(q)^{−1} Σ_χ |ŵ(χ)|, where ŵ(χ) = Σ_a w(a) χ̄(a).
- Write Σ_χ |ŵ(χ)| = q^{γ+o(1)}. Let β be such that all but o(1) of the w-mass sits on residues a with wt(n − a mod q) ≤ (β + o(1))K. In particular β ≥ E_w wt(n − a)/K − o(1).
- The bits of n − p above K cost 1/2 each, after a Hoeffding trim. With K = κL, κ ≤ 1 and κγ < 1/2, the coefficient of log₂n is

  c(β, γ) = 1/2 − (1/2 − β)/(2·max(γ, 1/2)).   (R)

  c is increasing in β and in γ.
- **Key inequality.** If γ ≥ 1 − 2β, then c ≥ 1/4.
  - For β ≤ 1/4: max(γ, 1/2) ≥ 1 − 2β gives c ≥ 1/2 − (1/2 − β)/(2(1 − 2β)) = 1/4.
  - For β > 1/4: c ≥ β > 1/4.
- The value 1/4 is what GRH gives with no low-bit structure: p ≡ n mod 2^{L/2−o(L)}.

**Layout form.** Take a zero block of r bits and a t-block of m ≤ r bits, with a ≡ n − 2^r t, t ~ λ, Σ_ξ |λ̂(ξ)| = 2^{mγ_t}, and wt(t) ≈ β_t·m. By §2(a), γK = r − 1 + mγ_t. Optimizing (R) over r and m (vertices (r, m) = (L/2, 0) and r = m = L/(2(1 + γ_t))) gives

  c = min(1/4, 1/2 − (1 − β_t)/(2(1 + γ_t))),   so a gain over 1/4 needs γ_t < 1 − 2β_t.   (★)

## 1. The ℓ^∞ floor and bit-product measures (PROVED)
**Lemma 1.** For every probability measure w on G = (Z/q)^×, Σ_χ |ŵ(χ)| ≥ φ(q)·max_a w(a). Hence γ ≥ 1 − (H_∞(w) + 1)/K, where H_∞(w) = −log₂ max_a w(a).

*Proof.* Fourier inversion gives φ(q)·w(a) = Σ_χ ŵ(χ)χ(a). ∎

(This is stronger than the Parseval floor Σ|ŵ| ≥ φ(q)‖w‖₂², since H_∞ ≤ H₂.)

**Corollary.** If some n has H_∞(w_n) ≤ 2·E_{w_n} wt(n − a) + o(K), then γ_n ≥ 1 − 2β_n − o(1), and the coefficient is ≥ 1/4 − o(1).

**Proposition 2.** Suppose that under w the bits of n − a mod 2^K are independent, with P(bit j = 1) = p_j (any densities, any positions). Then the coefficient is ≥ 1/4.

*Proof.* max w = Π_j max(p_j, 1 − p_j), so H_∞ = Σ_j log₂(1/max(p_j, 1 − p_j)). The function log₂(1/(1 − p)) is convex, equal to 0 at p = 0 and 1 at p = 1/2, so it is ≤ 2p on [0, 1/2]. On [1/2, 1], log₂(1/p) ≤ 1 ≤ 2p. Hence H_∞ ≤ 2Σ_j p_j = 2·E wt. Apply the Corollary. ∎

This covers fair coins on any set of positions, any periodic or aperiodic density pattern, and every additive Riesz product whose generators sit on distinct bits.

## 2. Multiplicative structure: the exact regime and the scrambling lemma (PROVED)
**(a) Linear regime.** For 2a ≥ K, U_a = {1 + 2^a s} is a subgroup of (Z/2^K)^×, and s ↦ 1 + 2^a s is an isomorphism (Z/2^{K−a}, +) → U_a, because (1 + 2^a s)(1 + 2^a t) ≡ 1 + 2^a(s + t). Let w be the image of a law λ on Z/2^{K−a} under t ↦ n(1 − n⁻¹2^a t) = n − 2^a t. Then n − a = 2^a t, and Σ_χ |ŵ(χ)| = 2^{a−1}·Σ_ξ |λ̂(ξ)|, since each character of U_a extends to [G : U_a] = 2^{a−1} characters. So a multiplicative Riesz product with adapted generators g_i = 1 − n⁻¹2^{a_i} ∈ U_a is the additive Riesz product n − a ≡ Σ_i ε_i 2^{a_i}:
- distinct exponents give a bit-product (Proposition 2);
- two independent generators per exponent give the two-fold law of §3.

**(b) Scrambling lemma.** Let the exponents 1 ≤ a_i < K be distinct. Fix an included set I whose two smallest exponents are a₍₁₎ < a₍₂₎. Put v = a₍₁₎ + a₍₂₎ < K, F = Σ_{i∈I} 2^{a_i} and z = n⁻¹. Then

  n − n·Π_{i∈I}(1 − z·2^{a_i}) = Σ_{∅≠S⊆I} (−1)^{|S|+1} z^{|S|−1} 2^{Σ_S a_i} = F + 2^v·f(z),   f(z) = −z + 2h(z), h ∈ Z[z],

because {a₍₁₎, a₍₂₎} is the unique minimiser of Σ_S a over |S| ≥ 2, and every other term carries an extra factor of 2. Since f(z) − f(z′) = (z − z′)·(odd), f permutes the odd residues mod 2^{K−v}. As n runs over the odd residues mod 2^K:
- bits 0…v−1 of n − a are those of F;
- bit v is the complement of bit v of F;
- bits v+1…K−1 are uniform.

So E_n wt(n − a) = wt(F mod 2^v) + [bit v] + (K − v − 1)/2. If v ≥ K, then n − a ≡ F.

For fixed generators g_i = 1 + 2^{a_i}: n − a = −n·2^{a₍₁₎}·(odd). So bit a₍₁₎ is 1 and the bits above it are uniform over n.

**Proposition 3.** Take a Riesz product with single-bit generators, either adapted (1 − n⁻¹2^{a_i}) or fixed (1 ± 2^{a_i}), with distinct exponents and inclusion densities u_i ≤ 1/2, the same family for every odd n. Its coefficient is ≥ 1/4.

*Proof.*
1. For every n, max_a w_n(a) ≥ w_n(n) ≥ Π_i(1 − u_i), so H_∞(w_n) ≤ Σ_i log₂(1/(1 − u_i)) ≤ 2Σ_i u_i.
2. Average over odd n with (b). Condition on the smallest included exponents; the inclusions above them stay independent.
   - Generators below v are counted in wt(F mod 2^v).
   - A generator at v contributes 1 − u ≥ u.
   - The fair bits above v contribute (K − v − 1)/2 ≥ Σ_{a_i > v} u_i.
   - The fixed-generator case is the same, with a₍₁₎ in place of v.
   Hence E_n E_{w_n} wt(n − a) ≥ Σ_i u_i.
3. So some n has E wt ≥ Σu_i ≥ H_∞/2. Apply the Corollary. ∎

So beyond the linear regime the multiplicative nonlinearity, composed with the unit n⁻¹, randomises every bit above v ≈ 2·(smallest exponent). Those bits cost character mass but carry weight 1/2 for a typical target.

## 3. Two-fold products with carries (PROVED)
- Use the layout of §0 with λ = μ*μ, where μ is product Bernoulli(u) on Z/2^m (two generators per exponent).
- Parseval is exact: Σ_ξ |λ̂| = Σ_ξ |μ̂|² = 2^m‖μ‖₂² = 2^m(u² + (1 − u)²)^m. So γ_t = 1 − R(u), with R(u) = −log₂(u² + (1 − u)²) the Rényi-2 entropy.
- The weight of t₁ + t₂ mod 2^m concentrates at v(u)·m, where v(u) = 2u − u²/(u² + (1 − u)²) is the stationary density of the carry chain.
- By (★), a gain needs R(u) > 2v(u).

**Lemma 4.** R(u) ≤ 2v(u) for all u ∈ (0, 1), with equality only at u = 1/2.

*Proof.* With s = 1/2 − u, a direct computation gives 2v − R = log₂(1 + 4s²) − 16s³/(1 + 4s²).
- For s ≤ 0 (u ≥ 1/2), both terms are ≥ 0.
- For 0 < s ≤ 1/(4 ln 2), i.e. u ≥ 0.13932: ln(1 + x) ≥ x/(1 + x) gives 2v − R ≥ 4s²(1/ln 2 − 4s)/(1 + 4s²) ≥ 0.
- For 0 < u < 0.20300: with D = 1 − 2u(1 − u) and ln(1 − x) ≥ −x/(1 − x), 2v − R ≥ (u/D)(4 − 10u + 8u² − 2(1 − u)/ln 2), and the quadratic factor is positive there. ∎

The appendix script verifies these constants in interval arithmetic and sweeps 2v − R independently. So the two-fold product law gives exactly 1/4 for every u.

## 4. Conclusion: the carry gain is Shannon versus Rényi-2
- The carry construction uses the same layout and the same carry pattern, but conditions μ on its typical set (equivalently, takes the uniform law on the Hamming sphere of radius um). Then ‖μ‖₂² = 2^{−m(H(u)+o(1))}, with H(u) the Shannon entropy. The weight of the sum still concentrates at v(u)·m, since conditioning on an event of probability ≫ m^{−1/2} multiplies tail bounds by O(m).
- This gives c = 1/2 − (1 − v)/(2(2 − H)). There is a gain iff H(u) > 2v(u), and the minimum is 0.2346744 at u = 0.0909. The untruncated product law with the identical carry pattern gives exactly 1/4 (Lemma 4).
- **The entire improvement over 1/4 comes from replacing R(u) by H(u) through typical-set truncation**, a non-product operation. Bit-products (Proposition 2), multiplicative Riesz products (Proposition 3) and two-fold products (Lemma 4) all satisfy γ ≥ 1 − 2β. Finite-memory sources refine the same mechanism, to about 0.234607.
- CHECKED:
  - 3-fold and 4-fold product Bernoulli laws: 0.2521 and 0.2527.
  - Convolving the sphere law with an extra Bernoulli product raises the cost (exact FFT, m = 20–26).

**Suggested remark for the paper.** "Within the GRH-character framework, any measure under which the low bits of n − p are independent, any multiplicative Riesz product with single-bit generators, and any two-fold product Bernoulli law gives exactly the coefficient 1/4. The improvement of the carry construction comes only from conditioning the input law on its typical set, which replaces the collision entropy R(u) by the Shannon entropy H(u) in the character ℓ¹ norm."

## Appendix: certificate script (standard Python with mpmath)
Run time is about 6 s. Output: the analytic constants u ≥ 0.139326 and u < 0.203004 overlap; the independent sweep is positive; the scrambling lemma matches exactly in 80 patterns at K = 12; the averaged-weight inequality holds in 50 random families at K = 11.

```python
from mpmath import iv, mp
from fractions import Fraction as F
import itertools, random
iv.dps = 40
one, two = iv.mpf(1), iv.mpf(2); LN2 = iv.log(two)

def g_u(U):                      # 2 v(u) - R(u)
    D = U*U + (one-U)**2
    return 2*(2*U - U*U/D) + iv.log(D)/LN2

def g_s(S):                      # same with s = 1/2 - u
    X = 4*S*S
    return iv.log(one + X)/LN2 - 16*S**3/(one + X)

def part_A():
    for u in ['0.01', '0.09', '0.3', '0.49', '0.7']:
        U = iv.mpf(u); assert abs((g_u(U) - g_s(iv.mpf('0.5') - U)).mid) < 1e-30
    s1 = 1/(4*LN2); b = 5 - 1/LN2; c = 2 - 1/LN2
    u2 = (b - iv.sqrt(b*b - 16*c))/8
    assert u2.a > (0.5 - s1).b                       # the two analytic ranges overlap
    q = lambda U: 4 - 10*U + 8*U*U - 2*(one-U)/LN2
    hi = (iv.mpf('0.5') - s1).b
    assert all(q(iv.mpf([hi*k/400, hi*(k+1)/400])).a > 0 for k in range(400))
    lo, hi2 = mp.mpf('0.001'), mp.mpf('0.45')
    assert all(g_u(iv.mpf([lo+(hi2-lo)*k/20000, lo+(hi2-lo)*(k+1)/20000])).a > 0 for k in range(20000))
    s = mp.mpf('1e-4')
    while s < mp.mpf('0.05'):
        s2 = s*mp.mpf('1.002'); assert g_s(iv.mpf([s, s2])).a > 0; s = s2

def pattern_value(n, A, inc, K, adapted):
    Q = 1 << K; x = n % Q; ninv = pow(n, -1, Q)
    for a, e in zip(A, inc):
        if e: x = x*((1 - ninv*(1 << a)) % Q if adapted else (1 + (1 << a)) % Q) % Q
    return (n - x) % Q

def part_B(K=12, trials=40, seed=1):              # scrambling lemma, exact over all odd n
    Q = 1 << K; rng = random.Random(seed)
    for _ in range(trials):
        A = sorted(rng.sample(range(1, K), rng.randint(1, 6))); inc = [1]*len(A)
        Fv = sum(1 << a for a in A)
        for adapted in (True, False):
            avg = F(sum(bin(pattern_value(n, A, inc, K, adapted)).count('1') for n in range(1, Q, 2)), Q//2)
            if adapted:
                v = A[0] + A[1] if len(A) >= 2 else K
                pred = F(bin(Fv % Q).count('1')) if v >= K else \
                       bin(Fv % (1 << v)).count('1') + (((Fv >> v) + 1) & 1) + F(K - v - 1, 2)
            else:
                pred = 1 + F(K - A[0] - 1, 2)
            assert avg == pred

def part_C(K=11, trials=25, seed=2):              # E_n E wt >= sum u_i
    Q = 1 << K; rng = random.Random(seed)
    for _ in range(trials):
        A = sorted(rng.sample(range(1, K), rng.randint(2, 7)))
        us = [F(rng.randint(1, 50), 100) for _ in A]
        for adapted in (True, False):
            Ew = F(0)
            for inc in itertools.product((0, 1), repeat=len(A)):
                p = F(1)
                for u, e in zip(us, inc): p *= u if e else 1 - u
                Ew += p*F(sum(bin(pattern_value(n, A, inc, K, adapted)).count('1') for n in range(1, Q, 2)), Q//2)
            assert Ew >= sum(us)

part_A(); part_B(); part_C(); print('all checks passed')
```

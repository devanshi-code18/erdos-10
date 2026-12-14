import E3.Complete
import E3.NCKDefs

/-!
# Paper v26, Theorem 10.20 ("the head has dimension one"): inputs and target statements

Literature inputs (named hypotheses, stated as in their sources):
* `BGKPrime`: Bourgain–Glibichuk–Konyagin, prime-field subgroup sums (as Theorem 1.1 of
  E. Kowalski, *Exponential sums over small subgroups, revisited*, arXiv:2401.04756).
* `BourgainArbitrary`: Bourgain's subgroup bound for arbitrary moduli (J. Bourgain, J. Anal. Math.
  97 (2005); as stated in S. Kim, arXiv:1509.03768, Theorem 2.3).
* `BrunTitchmarsh`: Montgomery–Vaughan, Mathematika 20 (1973), Theorem 2.

Targets:
* `HeadDimOne` (Theorem 10.20, complete-model part);
* `OneStepLower K`, `OneStepUpper K` (the one-step recurrence `U(G_z) = U(G_0) V(P_new)(1 + O((log z)^{-2}))`,
  lower and upper halves);
* `FibreHit` (shared): BGK on fibres of the blocks outside `I(q)`.
-/

namespace E3

open Finset Real

open Classical in
/-- **Bourgain–Glibichuk–Konyagin** (as stated in Kowalski, arXiv:2401.04756, Theorem 1.1):
"Let `γ > 0` be a real number. There exists a real number `ν > 0`, depending only on `γ`, such
that for any prime number `p` and any subgroup `H ⊂ 𝔽_p^×` with `|H| ≥ p^γ`, we have
`∑_{x∈H} e(ax/p) ≪ |H| p^{-ν}` for any `a ∈ 𝔽_p^×`, where the implied constant depends only on
`γ`." -/
def BGKPrime : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ ν C : ℝ, 0 < ν ∧ ∀ (p : ℕ) [NeZero p], p.Prime → ∀ (H : Subgroup (ZMod p)ˣ),
    (p : ℝ) ^ γ ≤ Nat.card H → ∀ a : ZMod p, a ≠ 0 →
      ‖∑ x ∈ (univ.filter (fun x : (ZMod p)ˣ => x ∈ H)), eN p ((a.val * (x : ZMod p).val : ℕ) : ℤ)‖
        ≤ C * Nat.card H * (p : ℝ) ^ (-ν)

open Classical in
/-- **Bourgain's bound for arbitrary moduli** (as stated in Kim, arXiv:1509.03768, Theorem 2.3):
"Let `n ≥ 1`. For any `ε > 0`, there exist a constant `δ = δ(ε) > 0` such that for any subgroup
`H` of `ℤ_n^*` with `|H| > n^ε`, `max_{(m,n)=1} |∑_{a∈H} e^{2πi m a/n}| < n^{-δ} |H|`."
(`δ` depends only on `ε`.) -/
def BourgainArbitrary : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) [NeZero n], ∀ (H : Subgroup (ZMod n)ˣ),
    (n : ℝ) ^ ε < Nat.card H → ∀ m : ℕ, Nat.Coprime m n →
      ‖∑ x ∈ (univ.filter (fun x : (ZMod n)ˣ => x ∈ H)), eN n ((m * (x : ZMod n).val : ℕ) : ℤ)‖
        < (n : ℝ) ^ (-δ) * Nat.card H

/-- **Brun–Titchmarsh** (Montgomery–Vaughan, *The large sieve*, Mathematika 20 (1973),
Theorem 2): for `1 ≤ m < x` and `gcd(a, m) = 1`, `π(x; m, a) ≤ 2x / (φ(m) log(x/m))`. -/
def BrunTitchmarsh : Prop :=
  ∀ (m a : ℕ) (x : ℝ), 1 ≤ m → (m : ℝ) < x → Nat.Coprime a m →
    (((Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % m = a % m)).card : ℝ)
      ≤ 2 * x / (Nat.totient m * Real.log (x / m))

/-- The complete-model head survival probability `U(G_P)` (exponents uniform modulo
`lcm_{p∈P} ord_p 2`). -/
noncomputable def headProb (K : ℕ) (P : Finset ℕ) (t : ℕ → ℕ) : ℝ :=
  (completeAvoid K (lcmOrd P) P t : ℝ) / (lcmOrd P : ℝ) ^ K

/-- **Theorem 10.20, complete-model part** ("the head has dimension one", paper v26): "For every
sufficiently large fixed even `K` there are `c_K, C_K' > 0` such that for every `z ≥ 2`, every
finite set `P` of odd primes with `ord_p(2) ≤ z` for all `p ∈ P`, and every choice of targets, the
avoidance event `G_z` satisfies `c_K V(P) ≤ U(G_z) ≤ C_K' V(P)`, `V(P) = ∏_{p∈P}(1-1/p)`, in the
complete model `U`." -/
def HeadDimOne : Prop :=
  ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → Even K → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ z : ℝ, 2 ≤ z → ∀ (P : Finset ℕ) (t : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z) →
      c * Vprod P ≤ headProb K P t ∧ headProb K P t ≤ C * Vprod P

/-- The old primes of the one-step recurrence: orders at most `z₀ = exp(√(log z))`. -/
noncomputable def oldPart (P : Finset ℕ) (z : ℝ) : Finset ℕ :=
  P.filter (fun p => (ord2 p : ℝ) ≤ Real.exp (Real.sqrt (Real.log z)))

/-- The new primes: orders in `(z₀, z]`. -/
noncomputable def newPart (P : Finset ℕ) (z : ℝ) : Finset ℕ :=
  P.filter (fun p => ¬ (ord2 p : ℝ) ≤ Real.exp (Real.sqrt (Real.log z)))

/-- **One step, lower half** (X1, equation (3)): `U(G_z) ≥ U(G_0) V(P_new) (1 - C (log z)^{-2})`. -/
def OneStepLower (K : ℕ) : Prop :=
  ∃ C z₁ : ℝ, 0 ≤ C ∧ ∀ z : ℝ, z₁ ≤ z → ∀ (P : Finset ℕ) (t : ℕ → ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z) →
    (1 - C / Real.log z ^ 2) * (headProb K (oldPart P z) t * Vprod (newPart P z)) ≤ headProb K P t

/-- **One step, upper half** (X1, equation (3)): `U(G_z) ≤ U(G_0) V(P_new) (1 + C (log z)^{-2})`. -/
def OneStepUpper (K : ℕ) : Prop :=
  ∃ C z₁ : ℝ, 0 ≤ C ∧ ∀ z : ℝ, z₁ ≤ z → ∀ (P : Finset ℕ) (t : ℕ → ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z) →
    headProb K P t ≤ (1 + C / Real.log z ^ 2) * (headProb K (oldPart P z) t * Vprod (newPart P z))

/-- **Fibre hit bound** (shared lemma; owner E3): BGK on the fibres of the blocks outside `I(q)`.
For `M = m n` with `gcd(m,n) = 1`, a prime `q` with `ord_q 2 = s R`, `s ∣ m`, `R ∣ n` and
`R ≥ q^{1/20}`: on every fibre `o` of the first block, the number of `i` with `B_q` is
`n^K/q + O(n^K/q²)`. -/
def FibreHit : Prop :=
  ∃ K₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, K₀ ≤ K → ∀ (m n : ℕ) (h : Nat.Coprime m n) [NeZero m] [NeZero n]
    (q s R : ℕ) (t : ℕ → ℕ), q.Prime → q ≠ 2 → ord2 q = s * R → s ∣ m → R ∣ n →
    (q : ℝ) ^ (1 / 20 : ℝ) ≤ R → ∀ o : Cplx K m,
      |((univ.filter (fun i : Cplx K n => hitC q t ((crtEquiv K m n h).symm (o, i)))).card : ℝ)
        - (n : ℝ) ^ K / q| ≤ C * (n : ℝ) ^ K / (q : ℝ) ^ 2

/-- **Touching weight** (shared lemma; owner E3; from Brun–Titchmarsh and partial summation):
`∑_{p ≤ X, p ≡ 1 (mod ℓ)} 1/p ≤ C (1 + log log X)/(ℓ - 1)` for primes `ℓ` and `X ≥ 3`. -/
def TouchWeight : Prop :=
  ∃ C : ℝ, ∀ (ℓ : ℕ) (X : ℝ), ℓ.Prime → 3 ≤ X →
    ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % ℓ = 1), (1 : ℝ) / p
      ≤ C * (1 + Real.log (Real.log X)) / ((ℓ : ℝ) - 1)

/-- The `Y`-rough part of `d`: the product of its prime-power factors `ℓ^v ∥ d` with `ℓ > Y`. -/
noncomputable def roughPart (Y : ℝ) (d : ℕ) : ℕ :=
  ∏ ℓ ∈ d.primeFactors.filter (fun ℓ : ℕ => Y < (ℓ : ℝ)), ℓ ^ d.factorization ℓ

/-- A new prime `q` is *good* at level `z` (with `Y = (log z)^B`): it is dense (`q < d_q^{10}`)
and the `Y`-rough part of `d_q = ord_q 2` is at least `√d_q`. -/
def GoodNew (B z : ℝ) (q : ℕ) : Prop :=
  (q : ℝ) < (ord2 q : ℝ) ^ 10 ∧ Real.sqrt (ord2 q) ≤ roughPart (Real.log z ^ B) (ord2 q)

/-- The new primes that are not good (sparse, or dense with a large `Y`-smooth part). -/
noncomputable def badPart (B z : ℝ) (P : Finset ℕ) : Finset ℕ :=
  open Classical in P.filter (fun q => ¬ GoodNew B z q)

/-- Complete-model hit probability of one test: `U(B_q)` with exponents uniform mod `ord_q 2`. -/
noncomputable def hitProb (K q : ℕ) (t : ℕ → ℕ) : ℝ :=
  ((Finset.univ.filter (fun c : Fin K → Fin (ord2 q) => (∑ i, 2 ^ (c i : ℕ)) % q = t q % q)).card : ℝ)
    / (ord2 q : ℝ) ^ K

/-- **New-prime exclusion** (shared lemma; owner E3; X1's one-step, first paragraph): the new
primes that are not good have reciprocal mass and complete-model hit mass below every fixed power
of `1/log z` (Rankin on the `Y`-smooth part with `∑_{d_p = d} 1/p ≤ (1 + log d)/d`; atom lemma and
`#{p : d_p = d} ≤ d` for sparse primes; BGK for the dense ones). -/
def NewPrimeExclusion : Prop :=
  ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → Even K → ∀ B D : ℝ, 0 < B → 0 < D → ∃ C z₁ : ℝ, ∀ z : ℝ, z₁ ≤ z →
    ∀ (P : Finset ℕ) (t : ℕ → ℕ),
      (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ Real.exp (Real.sqrt (Real.log z)) < ord2 q ∧ (ord2 q : ℝ) ≤ z) →
      ∑ q ∈ badPart B z P, (1 : ℝ) / q ≤ C / Real.log z ^ D ∧
      ∑ q ∈ badPart B z P, hitProb K q t ≤ C / Real.log z ^ D

end E3

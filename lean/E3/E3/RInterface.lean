import E3.MSnatPieces
import E3.HUAnalytic
import E3.Discharged

/-!
# Theorem R (paper v61, Theorem 9.16 `thm:cong-rough`): statement and interface for the pieces

"There are a fixed `K*` and `c > 0` such that every sufficiently large odd `n` can be written
`n = m + ∑_{i≤K*} 2^{a_i}` with `a_i ≥ 1`, `∑_i 2^{a_i} ≤ n/2`, and `m` free of prime factors up to
`(log n)^c`."

Proof architecture (write-up of the sketch, refereed): `E = ⌊log₂(n/(4K))⌋`, `Y = ⌊(log E)/4⌋`,
`M = lcm(1..Y)`, `J = ⌊E/M⌋`, `z = E^c`; exponents `a_i = β_i + 1 + M j_i` with `β` drawn from the
head law `ν` on `[0,M)^K` and `j` uniform on `[0,J)^K`. Primes `p ≤ z` split into head primes
(`ord_p 2 ∣ M`, seen by `β` only), tail-sieve primes `P` (`Ptail`) and union-bound primes (`UB`).

| piece | owner | statement |
|---|---|---|
| head law `ν`: `ν(G) ≥ 1/2`, density `≤ (2/ρ_Q) θ_Q(g)` for functions of `β mod g` | E0 | `HeadLawR` |
| tail sieve over `j` (level from Bourgain, pruned β-sieve tree) | E6 | `TailSieveR` |
| conditional upper sieve on `p ∣ m` over `P'_p` | E6 | `CondUpperR` |
| averaged one-prime bound (density + atom lemma) | X1 | `UBAtomR` |
| mass of `P ∖ P'_p` is `O(c)` (Brun–Titchmarsh) | X1 | `CompMassR` |
| U2–U6 (excess, many factors, small order, atom and TV parts) | X1 | `URestR` |
| U1 (Dickman mass; dimension-2 upper sieve and Rankin) | E3 | `U1MassR` |
| assembly | E3 | `TheoremR` from the pieces |

Named published input for U1: `SieveUpperHR` (Halberstam–Richert, *Sieve Methods*, Theorem 2.2; the
same bound follows from Selberg's upper bound sieve, ibid. Theorem 4.1).
-/

namespace E3

namespace R

open Finset Real

/-! ### Parameters -/

/-- `Y = ⌊(log E)/4⌋`. -/
noncomputable def Ypar (E : ℕ) : ℕ := ⌊Real.log E / 4⌋₊

/-- `M = lcm(1, …, Y)`. -/
def Mlcm (Y : ℕ) : ℕ := (Finset.Icc 1 Y).lcm id

/-- `J = ⌊E/M⌋`. -/
noncomputable def Jlen (E : ℕ) : ℕ := E / Mlcm (Ypar E)

/-- `W = Y^{1/2}/(log log E)²`, the cap on `ω(t_p)` for tail-sieve primes. -/
noncomputable def Wcap (E : ℕ) : ℝ := Real.sqrt (Ypar E) / Real.log (Real.log E) ^ 2

/-- Relative order `t_p = ord_p(2)/gcd(ord_p(2), M)`. -/
noncomputable def tR (M p : ℕ) : ℕ := ord2 p / Nat.gcd (ord2 p) M

/-- `F(p) = gcd(p − 1, M)`. -/
def Fp (M p : ℕ) : ℕ := Nat.gcd (p - 1) M

/-- `θ_Q(g) = ∏_{ℓ ∣ g, ℓ > Q} (1 − ℓ^{-1/4})^{-1}`. -/
noncomputable def thetaR (Q g : ℕ) : ℝ :=
  ∏ ℓ ∈ g.primeFactors, if Q < ℓ then (1 - (ℓ : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ else 1

/-- The event `p ∣ m`, `m = n − ∑ 2^{a_i}`, `a_i = β_i + 1 + M j_i`, as a congruence. -/
def hitR {K : ℕ} (p n M : ℕ) (β j : Fin K → ℕ) : Prop :=
  (∑ i, 2 ^ (β i + 1 + M * j i)) % p = n % p

/-- Head event: `β` avoids every odd prime whose order divides `M` (target `n`). -/
def headGood {K : ℕ} (M n : ℕ) (β : Fin K → ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ord2 q ∣ M → (∑ i, 2 ^ (β i + 1)) % q ≠ n % q

open Classical in
/-- Tail-sieve primes: `Y < p ≤ z`, `t_p ≥ p^{ε₁}`, every prime factor of `t_p` exceeds `Y`,
`ω(t_p) ≤ W`. -/
noncomputable def Ptail (E : ℕ) (ε₁ c : ℝ) : Finset ℕ :=
  (Finset.range (⌊(E : ℝ) ^ c⌋₊ + 1)).filter (fun p => p.Prime ∧ Ypar E < p ∧
    (p : ℝ) ^ ε₁ ≤ tR (Mlcm (Ypar E)) p ∧
    (∀ ℓ ∈ (tR (Mlcm (Ypar E)) p).primeFactors, Ypar E < ℓ) ∧
    ((tR (Mlcm (Ypar E)) p).primeFactors.card : ℝ) ≤ Wcap E)

open Classical in
/-- Union-bound primes: odd `p ≤ z`, not head (`ord_p 2 ∤ M`), not in `Ptail`. -/
noncomputable def UB (E : ℕ) (ε₁ c : ℝ) : Finset ℕ :=
  (Finset.range (⌊(E : ℝ) ^ c⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧
    ¬ ord2 p ∣ Mlcm (Ypar E) ∧ p ∉ Ptail E ε₁ c)

open Classical in
/-- `P'_p = {q ∈ P : gcd(t_q, t_p) = 1}`. -/
noncomputable def Pprime (E : ℕ) (ε₁ c : ℝ) (p : ℕ) : Finset ℕ :=
  (Ptail E ε₁ c).filter (fun q => Nat.Coprime (tR (Mlcm (Ypar E)) q) (tR (Mlcm (Ypar E)) p))

open Classical in
/-- U1 class: `1 < t_p < p^{ε₁}`, no excess (`ℓ^{v_ℓ(M)+1} ∤ p − 1` for primes `ℓ ≤ Y`),
`ord_p 2 ≥ p^{1/3}`. -/
noncomputable def U1set (E : ℕ) (ε₁ c : ℝ) : Finset ℕ :=
  (UB E ε₁ c).filter (fun p => 1 < tR (Mlcm (Ypar E)) p ∧ (tR (Mlcm (Ypar E)) p : ℝ) < (p : ℝ) ^ ε₁ ∧
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ Ypar E → ¬ ℓ ^ ((Mlcm (Ypar E)).factorization ℓ + 1) ∣ p - 1) ∧
    (p : ℝ) ^ (1 / 3 : ℝ) ≤ ord2 p)

/-- Probability over `j ∈ [0,J)^K` (uniform) of an event. -/
noncomputable def probJ {K : ℕ} (J : ℕ) (ev : (Fin K → ℕ) → Prop) [DecidablePred ev] : ℝ :=
  (((box K J).filter ev).card : ℝ) / (J : ℝ) ^ K

/-! ### Pieces -/

open Classical in
/-- **(E0) Head law.** For every even `K ≥ K₀`, modulus `M ≥ 1` and target `n` there is a law `ν` on
`[0,M)^K` with `ν(G) ≥ 1/2` (G: `β` avoids every odd prime of order dividing `M`), and density at most
`(2/ρ) θ_Q(g)` against the uniform law for every nonnegative function of `β mod g`, `g ∣ M`. -/
def HeadLawR : Prop :=
  ∃ (Q : ℕ) (ρ : ℝ) (K₀ : ℕ), 16 ≤ Q ∧ 0 < ρ ∧ ∀ K : ℕ, K₀ ≤ K → Even K → ∀ M n : ℕ, 1 ≤ M →
    ∃ ν : (Fin K → Fin M) → ℝ, (∀ β, 0 ≤ ν β) ∧ ∑ β, ν β = 1 ∧
      1 / 2 ≤ ∑ β, (if headGood M n (fun i => (β i : ℕ)) then ν β else 0) ∧
      ∀ g : ℕ, g ∣ M → ∀ f : (Fin K → Fin M) → ℝ, (∀ β, 0 ≤ f β) →
        (∀ β β' : Fin K → Fin M, (∀ i, (β i : ℕ) % g = (β' i : ℕ) % g) → f β = f β') →
        ∑ β, ν β * f β ≤ 2 / ρ * thetaR Q g * ((∑ β, f β) / (M : ℝ) ^ K)

open Classical in
/-- **(E6) Tail sieve.** Uniformly in the target `n` and in `β`, the `j`-probability of avoiding every
tail-sieve prime is at least `0.99 V(P)`. -/
def TailSieveR : Prop :=
  ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 12 → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → Even K →
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ → ∃ E₀ : ℝ, ∀ E : ℕ, E₀ ≤ E →
  ∀ (n : ℕ) (β : Fin K → ℕ),
    99 / 100 * Vprod (Ptail E ε₁ c) ≤
      probJ (Jlen E) (fun j => ∀ p ∈ Ptail E ε₁ c, ¬ hitR p n (Mlcm (Ypar E)) β j)

open Classical in
/-- **(E6) Conditional upper sieve.** For a union-bound prime `p`, uniformly in `n` and `β`:
`Pr_j(p ∣ m, (m, P'_p) = 1) ≤ 1.01 V(P'_p) Pr_j(p ∣ m) + E^{-1/5}`. -/
def CondUpperR : Prop :=
  ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 12 → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → Even K →
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ → ∃ E₀ : ℝ, ∀ E : ℕ, E₀ ≤ E →
  ∀ (n : ℕ) (β : Fin K → ℕ), ∀ p ∈ UB E ε₁ c,
    probJ (Jlen E) (fun j => hitR p n (Mlcm (Ypar E)) β j ∧
        ∀ q ∈ Pprime E ε₁ c p, ¬ hitR q n (Mlcm (Ypar E)) β j)
      ≤ 101 / 100 * Vprod (Pprime E ε₁ c p) * probJ (Jlen E) (fun j => hitR p n (Mlcm (Ypar E)) β j)
        + (E : ℝ) ^ (-(1 / 5 : ℝ))

open Classical in
/-- **(X1) Averaged one-prime bound.** For any probability law `ν` on `[0,M)^K` with the density
property of `HeadLawR` (constants `Q`, `ρ`), and any odd prime `p` whose order does not divide `M`:
`E_ν Pr_j(p ∣ m) ≤ (2/ρ) θ_Q(gcd(ord_p 2, M)) (1/p + C_A ord^{-6} + 2K ord/(MJ)) + 2K ord/J`.
(Atom lemma at `A = 6`, averaged over `β`. The finite-`j` probability depends on `β mod gcd(ord, M)`
only up to the period transport `J → t⌈J/t⌉`, `t = ord/gcd(ord, M)`, whose cost `≤ 2K t/J` is the last
term; the density hypothesis is applied to the period-`t` function.) -/
def UBAtomR : Prop :=
  ∃ (K_A : ℕ) (C_A : ℝ), 0 ≤ C_A ∧ ∀ K : ℕ, K_A ≤ K → Even K →
  ∀ (Q : ℕ) (ρ : ℝ) (M J n : ℕ) (ν : (Fin K → Fin M) → ℝ), 0 < ρ → 1 ≤ M → 1 ≤ J →
    (∀ β, 0 ≤ ν β) → ∑ β, ν β = 1 →
    (∀ g : ℕ, g ∣ M → ∀ f : (Fin K → Fin M) → ℝ, (∀ β, 0 ≤ f β) →
        (∀ β β' : Fin K → Fin M, (∀ i, (β i : ℕ) % g = (β' i : ℕ) % g) → f β = f β') →
        ∑ β, ν β * f β ≤ 2 / ρ * thetaR Q g * ((∑ β, f β) / (M : ℝ) ^ K)) →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ ord2 p ∣ M →
      ∑ β, ν β * probJ J (fun j => hitR p n M (fun i => (β i : ℕ)) j)
        ≤ 2 / ρ * thetaR Q (Nat.gcd (ord2 p) M) *
          (1 / p + C_A * (ord2 p : ℝ) ^ (-(6 : ℝ)) + 2 * K * ord2 p / ((M : ℝ) * J))
          + 2 * K * ord2 p / (J : ℝ)

/-- **(X1) Mass of `P ∖ P'_p`.** `V(P'_p) ≤ e^{C c} V(P)` for union-bound primes. -/
def CompMassR : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 12 → ∀ c : ℝ, 0 < c → c ≤ 1 / 100 →
  ∃ E₀ : ℝ, ∀ E : ℕ, E₀ ≤ E → ∀ p ∈ UB E ε₁ c,
    Vprod (Pprime E ε₁ c p) ≤ Real.exp (C * c) * Vprod (Ptail E ε₁ c)

open Classical in
/-- **(X1) U2–U6.** The weighted mass `θ_Q(F(p))/p` of the union-bound primes outside U1, the atom
and total-variation parts over all union-bound primes (weighted by `θ_Q(gcd(ord_p 2, M))`, as in
`UBAtomR`), and the period-transport part, tend to `0`. -/
def URestR : Prop :=
  ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 12 → ∀ (Q K : ℕ) (C_A c η : ℝ), 0 ≤ C_A → 0 < c → c ≤ 1 / 100 → 0 < η →
  ∃ E₀ : ℝ, ∀ E : ℕ, E₀ ≤ E →
    ∑ p ∈ UB E ε₁ c \ U1set E ε₁ c, thetaR Q (Fp (Mlcm (Ypar E)) p) / p
      + ∑ p ∈ UB E ε₁ c, thetaR Q (Nat.gcd (ord2 p) (Mlcm (Ypar E))) *
          (C_A * (ord2 p : ℝ) ^ (-(6 : ℝ)) + 2 * K * ord2 p / ((Mlcm (Ypar E) : ℝ) * Jlen E))
      + ∑ p ∈ UB E ε₁ c, 2 * K * (ord2 p : ℝ) / Jlen E ≤ η

/-- **(E3) U1, the Dickman mass.** `∑_{p ∈ U1} θ_Q(F(p))/p ≤ C_U ε₁ e^{-1/(4ε₁)}`, `C_U` absolute. -/
def U1MassR : Prop :=
  ∃ C_U : ℝ, 0 ≤ C_U ∧ ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 12 → ∀ Q : ℕ, 16 ≤ Q → ∀ c : ℝ, 0 < c → c ≤ 1 / 100 →
  ∃ E₀ : ℝ, ∀ E : ℕ, E₀ ≤ E →
    ∑ p ∈ U1set E ε₁ c, thetaR Q (Fp (Mlcm (Ypar E)) p) / p ≤ C_U * ε₁ * Real.exp (-(1 / (4 * ε₁)))

/-! ### Theorem R -/

/-- **Theorem R** (v61 Theorem 9.16, rough remainders). -/
def TheoremR : Prop :=
  ∃ (K : ℕ) (c : ℝ), 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Odd n →
    ∃ a : Fin K → ℕ, (∀ i, 1 ≤ a i) ∧ 2 * (∑ i, 2 ^ a i) ≤ n ∧
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.log n ^ c → ¬ p ∣ n - ∑ i, 2 ^ a i

end R

end E3

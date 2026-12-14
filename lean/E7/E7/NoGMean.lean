import E7.DyadicMass
import E7.FL2Final
import E7.LS85c
import E7.ScaleP3
import E7.P2Core

/-!
# E7 / `GMean` removed

`DyadicMass` (the only consequence of `GMean` used by 8.1's consequences) is proved unconditionally in
E7/DyadicMass.lean. Instantiating it:
* Lemma 8.1 consequences: `expect_bound_uncond`, `tau_tendsto_uncond` (kernel);
* Theorem 8.3: `fixedLocal83_uncond : PNT_AP → FixedLocal83Interface`;
* Lemma 8.5 (iii): `ls_iii_uncond` (mod `DualLargeSieve`);
* Theorem 8.6 (a): `fixed_scale_a_uncond` (mod `DualLargeSieve`, `McDiarmid`).
-/

open Finset

namespace E7.NoGMean

open E7.CollisionCons E7.Collision

theorem expect_bound_uncond (k : ℕ) (hk : 2 ≤ k) : ∃ C' : ℝ, ∀ L : ℕ, 1 ≤ L →
    (∑ p ∈ (tup k (Ico 1 (L + 1)) ×ˢ tup k (Ico 1 (L + 1))).filter (fun p => sh p.1 ≠ sh p.2),
        S0 ((sh p.1 : ℤ) - sh p.2).natAbs) / (L : ℝ) ^ (2 * k) ≤ C' :=
  expect_bound dyadic_mass k hk

theorem tau_tendsto_uncond (k : ℕ) (hk : 2 ≤ k) : ∀ ε : ℝ, 0 < ε → ∃ z₀ : ℕ, ∀ z : ℕ, z₀ ≤ z →
    ∀ L : ℕ, 1 ≤ L →
      ∑ q ∈ (Icc 1 (k * 2 ^ L)).filter (fun q => oddSqfree q ∧ z < Pplus q),
        g q / (min (L : ℝ) (Real.log q)) ^ k ≤ ε :=
  tau_tendsto dyadic_mass k hk

/-- **Theorem 8.3** modulo `PNT_AP` only -/
theorem fixedLocal83_uncond (hPNT : E7.FL2.PNT_AP) : Erdos10.E1.FixedLocal83Interface :=
  E7.FL2.fixedLocal83 hPNT dyadic_mass

/-- **Lemma 8.5 (iii)** modulo `DualLargeSieve` only -/
theorem ls_iii_uncond (hLS : E7.LS.DualLargeSieve) (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ z₀ : ℕ, ∀ z ≥ z₀, ∀ X Q : ℕ, 64 * k ^ 2 ≤ X → 4 * Q ^ 2 ≤ X → Erdos10.Variance.PP (E7.FL2.Qz z) ≤ Q →
      ∑ n ∈ Ioc X (2 * X), (E7.LS.RS k (Erdos10.E1.exponentBoxLength k X) ((Icc 1 Q).filter Odd) n -
          E7.LS.RS k (Erdos10.E1.exponentBoxLength k X) (Erdos10.Variance.PP (E7.FL2.Qz z)).divisors n) ^ 2 ≤
        ε * X * ((Erdos10.E1.exponentBoxLength k X : ℝ) ^ k) ^ 2 :=
  E7.LS.ls_iii hLS dyadic_mass k hk ε hε

/-- **Theorem 8.6 (a)** modulo `DualLargeSieve` and `McDiarmid` only -/
theorem fixed_scale_a_uncond (hLS : E7.LS.DualLargeSieve) (hMc : E7.Level.McDiarmid) (k : ℕ) (hk : 2 ≤ k)
    (c : ℝ) (hc : 0 < c) : E7.Scale.FixedScaleA k c :=
  E7.P2.fixed_scale_a hLS hMc dyadic_mass k hk c hc

end E7.NoGMean

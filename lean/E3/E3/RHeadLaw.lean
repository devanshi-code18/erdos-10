import E3.RInterface
import ErdosE0.HeadLawZM

/-!
# Theorem R: the head law (`HeadLawR`), from cluster E0

`headLawR_of : BGK → BourgainChangTwoPrime → PolyBSG → HeadLawR` (E0's named inputs; Mertens is
proved inside E0). The law is Theorem 9.4's distorted law on the block space of
`L = lcm_{p ∈ H ∪ F} ord_p 2 ∣ M`, pushed to `(ℤ/L)^K` and lifted uniformly to `(ℤ/M)^K`
(`Erdos10.E0.Avoid.headLaw`).
-/

namespace E3.R

theorem thetaR_eq (Q g : ℕ) : thetaR Q g = Erdos10.E0.Avoid.theta Q g := by
  unfold thetaR Erdos10.E0.Avoid.theta
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]

/-- **`HeadLawR`** (E3's statement, verbatim), from E0's named inputs. -/
theorem headLawR_of (hBGK : Erdos10.E0.BGK) (hBC : Erdos10.E0.BourgainChangTwoPrime)
    (hBSG : Erdos10.E0.PolyBSG) : HeadLawR := by
  obtain ⟨Q, ρ, K₀, hQ, hρ, h⟩ := Erdos10.E0.Avoid.headLaw hBGK hBC hBSG
  refine ⟨Q, ρ, K₀, hQ, hρ, fun K hK hKe M n hM => ?_⟩
  obtain ⟨ν, h0, h1, h2, h3⟩ := h K hK hKe M n hM
  refine ⟨ν, h0, h1, ?_, ?_⟩
  · convert h2 using 3
    exact Iff.rfl
  · intro g hg f hf hfg
    rw [thetaR_eq]
    exact h3 g hg f hf hfg

end E3.R

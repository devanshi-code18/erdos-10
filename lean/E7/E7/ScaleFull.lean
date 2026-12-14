import E7.ScaleP5b
import E7.NoGMean

/-!
# E7 / Theorem 8.6, all parts

`fixed_scale_full`: (a) sufficiency, (b) necessity, and the floor estimates P5, modulo the named inputs
`DualLargeSieve` (Montgomery–Vaughan/Selberg), `McDiarmid` (1989, Lemma 1.2), `MertensIII`
(Mertens 1874 with error term) and `Vinogradov` (Vaughan, The Hardy–Littlewood method, Lemma 2.2).
-/

namespace E7.Scale

theorem fixed_scale_full (hLS : E7.LS.DualLargeSieve) (hMc : E7.Level.McDiarmid) (hM : MertensIII)
    (hV : Vinogradov) (k : ℕ) (hk : 2 ≤ k) (c : ℝ) (hc : 0 < c) :
    FixedScaleA k c ∧ FixedScaleB k ∧ P5Floor k :=
  ⟨E7.NoGMean.fixed_scale_a_uncond hLS hMc k hk c hc, fixedScaleB hLS hMc k hk, p5Floor hM hV k (by omega)⟩

end E7.Scale

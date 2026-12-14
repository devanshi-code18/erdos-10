import E7.MaskC6

/-!
# E7 / Proposition `prop:barriers-maskedprimes` (c), restated for the masked set, modulo McDiarmid

`masked_c : McDiarmidProd → … → MaskedCS w k`: almost surely, for every `ε > 0` and all large `x`,
* `M ⊆ E_k^{𝒫'}(x)`, where `M = ⋃_c (c + B_{r−k}) ∩ I` is the masked set (inner-ball points of the top interval
  `I` of the largest scale `N_{k,j} ≤ x`);
* `M` is equidistributed modulo every `q ≤ x^{1/2}` (all `q`, in particular odd `q` and `2^j`):
  `Σ_{q ≤ √x} max_a |#(M ∩ (a mod q)) − |M|/q| ≤ x^{3/4+5/32+ε}`;
* `η_k(E_k^{𝒫'}(x)) ≥ (1/5) ω 2^{−3k−7} e^{−14(k+2)}`.
The paper states (c) for "the masked exceptional set"; its proof shows equidistribution for `M` (the full
exceptional set also contains the primes' own exceptions, about which nothing is claimed). `D = 14`, `α₀ = 5/32`:
the discrepancy exponent `3/4 + α₀ + ε` is the paper's `X^{3/4+ξ}` with McDiarmid in place of Freedman.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace E7.Mask

/-- **(c)**, as proved -/
def MaskedCS (w : ℝ) (k : ℕ) : Prop :=
  ∀ᵐ ω ∂(Pm w), ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    Mset ω k x ⊆ Eset (Psurv ω) k x ∧
    (∑ q ∈ Icc 1 (Nat.sqrt x), ⨆ a : Fin q,
        |(((Mset ω k x).filter (fun n => n % q = a)).card : ℝ) - (Mset ω k x).card / q|) ≤
      (x : ℝ) ^ ((3 : ℝ) / 4 + 5 / 32 + ε) ∧
    1 / 5 * w / 2 ^ (3 * k + 7) * Real.exp (-(14 * ((k : ℝ) + 2))) ≤ etak (Eset (Psurv ω) k x) x

variable (k : ℕ)

lemma E2_ge (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (hk : 1 ≤ k) :
    ∀ᶠ x : ℕ in atTop, cM2 k w * x ≤ (Tp k x).card * pIn w (mX k x) (rm (mX k x) - k - 2) := by
  filter_upwards [scale_facts k, eventually_ge_atTop (1000 * 2 ^ (2 * k + 5))] with x hsc hxb
  obtain ⟨_, hN, hnext, hr, hL⟩ := hsc
  have hxr : (1000 * 2 ^ (2 * k + 5) : ℝ) ≤ x := by exact_mod_cast hxb
  have hIbig := Itop_big k x (le_trans (Nat.le_succ _) hL) hnext
  have hI1000 : 1000 ≤ (Itop (mX k x)).card := by
    have : (1000 : ℝ) ≤ (Itop (mX k x)).card := by
      refine le_trans ?_ hIbig
      rw [le_div_iff₀ (by positivity)]; linarith
    exact_mod_cast this
  have hTp := Tp_card_ge k x (le_trans (Nat.le_succ _) hL) hI1000
  have hp := pIn2_ge k w hw0.le hw1 hk x hr.le
  unfold cM2
  have h1 : (12 / 25 : ℝ) * (x / 2 ^ (2 * k + 5)) ≤ (Tp k x).card := le_trans (by gcongr) hTp
  have hq : 0 ≤ 4 / 5 * (muk w k * Real.exp (-(14 * (k + 2 : ℕ)))) := by unfold muk; positivity
  calc 12 / 25 * (1 / 2 ^ (2 * k + 5)) * (4 / 5 * (muk w k * Real.exp (-(14 * (k + 2 : ℕ))))) * x
      = (12 / 25 * (x / 2 ^ (2 * k + 5))) * (4 / 5 * (muk w k * Real.exp (-(14 * (k + 2 : ℕ))))) := by ring
    _ ≤ (Tp k x).card * pIn w (mX k x) (rm (mX k x) - k - 2) := mul_le_mul h1 hp hq (Nat.cast_nonneg _)

/-- **Proposition `prop:barriers-maskedprimes` (c)**, modulo McDiarmid -/
theorem masked_c (hMc : McDiarmidProd) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (hk : 1 ≤ k) : MaskedCS w k := by
  filter_upwards [ae_goodC k hMc w hw0 hw1 hk] with ω hω
  intro ε hε
  set n := ⌈2 / ε⌉₊
  set ε' := 1 / (n + 2 : ℝ)
  have hε'0 : 0 < ε' := by positivity
  have hε' : ε' ≤ ε / 2 := by
    have h1 := Nat.le_ceil (2 / ε)
    simp only [ε']
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ hε] at h1
    have : (n : ℝ) = ⌈2 / ε⌉₊ := rfl
    nlinarith
  have ht : Tendsto (fun x : ℕ => (x : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hlogev : ∀ᶠ x : ℕ in atTop, 40 * (2 * k + 11) ≤ Nat.log 2 x := by
    filter_upwards [eventually_ge_atTop (2 ^ (40 * (2 * k + 11)))] with x hx
    exact Nat.le_log_of_pow_le (by norm_num) hx
  filter_upwards [hω n, scale_facts k, E2_ge k w hw0 hw1 hk, hlogev, ht.eventually (eventually_ge_atTop 9),
    eventually_ge_atTop 1] with x hgood hsc hE2 hlog h9 hx1
  obtain ⟨hj, hN, hnext, hr, hL⟩ := hsc
  unfold badC at hgood
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hgood
  obtain ⟨hA, hB⟩ := hgood
  refine ⟨Mset_sub_Eset ω k x hk (by unfold j1 at hj; omega) hN (le_trans (by omega : k ≤ k + 2) hr.le) hL, ?_,
    eta_bound k w hw0 hw1 hk ω x hj hN hnext hr hL hlog hE2 hB⟩
  -- the summed discrepancy
  have hdisc := disc_bound k w hw0.le ω x hx1 ε' hε'0.le (fun q hq a ha => hA q hq a ha)
  refine hdisc.trans ?_
  have hx1r : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hx0 : (0 : ℝ) < x := by linarith
  have h2 : (x : ℝ) ^ ((3 : ℝ) / 4 + 5 / 32 + ε') ≤ (x : ℝ) ^ ((3 : ℝ) / 4 + 5 / 32 + ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le hx1r (by linarith)
  have h3 : (x : ℝ) ^ ((3 : ℝ) / 4 + 5 / 32 + ε) = (x : ℝ) ^ ((3 : ℝ) / 4 + 5 / 32 + ε / 2) * (x : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have h4 : 0 ≤ (x : ℝ) ^ ((3 : ℝ) / 4 + 5 / 32 + ε / 2) := Real.rpow_nonneg hx0.le _
  rw [h3]
  nlinarith

end E7.Mask

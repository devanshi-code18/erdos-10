import E3.Discharged
import E3.Bound5E0
import E3.AtomE0
import E3.MSprime

/-!
# Main theorems from literature inputs only

With E0's bridges (`bound5_of_E0`, `atomLemma_of_E0`) the remaining hypotheses are published results:
BGK (Bourgain–Glibichuk–Konyagin), Bourgain–Chang (two-prime balanced case, and the period-reduced
Corollary 4.5 for Theorem S and NC_K), polynomial Balog–Szemerédi–Gowers, Brun–Titchmarsh
(Montgomery–Vaughan), Rudnev's point–plane theorem (NC_K), Bourgain's arbitrary-modulus bound
(Theorem 10.20), and MS♮ (box law; hypothesis of NC_K).
-/

namespace E3

open Classical in
/-- E0's statement of BGK implies the one used here (same exponential sums). -/
theorem bgkPrime_of_E0 (h : Erdos10.E0.BGK) : BGKPrime := by
  intro γ hγ
  obtain ⟨η, hη, C, hC⟩ := h γ hγ
  refine ⟨η, C, hη, fun p _ hp H hH a ha => ?_⟩
  have h1 := hC p hp H hH a ha
  unfold Erdos10.E0.expSum Erdos10.E0.subFinset at h1
  have hsum : ∑ x ∈ (Finset.univ.filter (fun x : (ZMod p)ˣ => x ∈ H)),
        eN p ((a.val * (x : ZMod p).val : ℕ) : ℤ)
      = ∑ x ∈ Finset.univ.filter (· ∈ H), ((ZMod.stdAddChar (a * (x : ZMod p)) : ℂ)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have e : a * (x : ZMod p) = (((a.val * (x : ZMod p).val : ℕ)) : ZMod p) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [e, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    unfold eN
    push_cast
    ring_nf
  rw [hsum]
  exact h1

/-- **Theorem S** from literature inputs. -/
theorem thmS_lit (hBGK : Erdos10.E0.BGK) (hBC2 : Erdos10.E0.BourgainChangTwoPrime)
    (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh) (hBC : BourgainChangCor45) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ TheoremS C₀ := by
  obtain ⟨K, C₀, -, hC₀, h5⟩ := bound5_of_E0 hBGK hBC2 hBSG hBT
  exact ⟨C₀, hC₀, thmS' K C₀ hC₀ h5 (atomLemma_of_E0 hBGK hBSG) hBC⟩

/-- **NC_K** (Theorem 10.32) from MS♮ and literature inputs. -/
theorem thmNC_lit (hMS : MSnatBox) (hBGK : Erdos10.E0.BGK) (hBSG : Erdos10.E0.PolyBSG)
    (hBC : BourgainChangCor45) (hR : RudnevPointPlane) : NCK :=
  thmNC' hMS (atomLemma_of_E0 hBGK hBSG) hBC hR

/-- **Theorem 10.20 (complete model)** from literature inputs. -/
theorem headDimOne_lit (hBGK : Erdos10.E0.BGK) (hB : BourgainArbitrary)
    (hBC2 : Erdos10.E0.BourgainChangTwoPrime) (hBSG : Erdos10.E0.PolyBSG)
    (hBT : Erdos10.BrunTitchmarsh) : HeadDimOne := by
  obtain ⟨K, C₀, -, hC₀, h5⟩ := bound5_of_E0 hBGK hBC2 hBSG hBT
  exact headDimOne'' (bgkPrime_of_E0 hBGK) hB (atomLemma_of_E0 hBGK hBSG) hBT K C₀ hC₀ h5

/-- **Theorem 10.28 (MS′, complete model)** from literature inputs. -/
theorem msPrime_lit (hBGK : Erdos10.E0.BGK) (hB : BourgainArbitrary)
    (hBC2 : Erdos10.E0.BourgainChangTwoPrime) (hBSG : Erdos10.E0.PolyBSG)
    (hBT : Erdos10.BrunTitchmarsh) : MSprimeComplete :=
  msPrime_of_headDimOne (headDimOne_lit hBGK hB hBC2 hBSG hBT)

end E3

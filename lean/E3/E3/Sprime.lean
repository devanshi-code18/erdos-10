import E3.SprimeCore
import E3.MSPMoments

/-!
# Theorem S′ (`thm:barriers-Sprime`) and Theorem S″ (`thm:barriers-Sdouble`)

Paper v26, §10: "Fix `c' ∈ (0, 1/3)`. For every `A ≥ 1` and `η ∈ (0,1)` there are an even `K = K(η)`,
independent of `A`, and `H₀ = H₀(A, η, c')` such that for `H ≥ H₀`, with `Z₁ = exp((log H)^{c'})` and
`E = H − 3 − ⌈log₂ K⌉`: if `P` is a set of odd primes with `∏_{q∈P} q ≤ 2^{AH}`, each of order
`ord_q(2) ≤ Z₁` or `ord_q(2) ≥ H^η`, then for every choice of residues at least `(η/2) δ₀ E^K` tuples
`t ∈ [0,E)^K` satisfy `∑ 2^{a_i} ≢ r_q (mod q)` for every `q ∈ P`, where `δ₀ = c_K/log(3Z₁)`."
S″: "Theorem S′ remains true, with `η/2` replaced by `0.45η`, if `P` may also contain sparse middle
primes: primes `q` with `Z₁ < ord_q(2) < H^η` and `q ≥ ord_q(2)^{10}`."

Here `c_K` is a positive constant depending only on `K` (`c₀` below; in the paper it comes from the
head bound of Theorem 10.20 together with Mertens). We prove S″ with the constant `η/2` (stronger) and
deduce S′.
-/

namespace E3

open Finset Real

/-- `E = H − 3 − ⌈log₂ K⌉`. -/
def boxLenE (H K : ℕ) : ℕ := H - 3 - Nat.clog 2 K

def TheoremSdouble (c' : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∃ K : ℕ, Even K ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℝ, 1 ≤ A → ∃ H₀ : ℝ,
    ∀ H : ℕ, H₀ ≤ H → ∀ (P : Finset ℕ) (r : ℕ → ℕ), (∀ q ∈ P, q.Prime ∧ q ≠ 2) →
      (∏ q ∈ P, (q : ℝ)) ≤ 2 ^ (A * H) →
      (∀ q ∈ P, (ord2 q : ℝ) ≤ Real.exp (Real.log H ^ c') ∨ (H : ℝ) ^ η ≤ ord2 q ∨
        (Real.exp (Real.log H ^ c') < ord2 q ∧ (ord2 q : ℝ) < (H : ℝ) ^ η ∧ (ord2 q : ℝ) ^ (10 : ℝ) ≤ q)) →
      45 / 100 * η * (c₀ / Real.log (3 * Real.exp (Real.log H ^ c'))) * (boxLenE H K : ℝ) ^ K
        ≤ boxSurvivors K (boxLenE H K) P r

def TheoremSprime (c' : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∃ K : ℕ, Even K ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℝ, 1 ≤ A → ∃ H₀ : ℝ,
    ∀ H : ℕ, H₀ ≤ H → ∀ (P : Finset ℕ) (r : ℕ → ℕ), (∀ q ∈ P, q.Prime ∧ q ≠ 2) →
      (∏ q ∈ P, (q : ℝ)) ≤ 2 ^ (A * H) →
      (∀ q ∈ P, (ord2 q : ℝ) ≤ Real.exp (Real.log H ^ c') ∨ (H : ℝ) ^ η ≤ ord2 q) →
      η / 2 * (c₀ / Real.log (3 * Real.exp (Real.log H ^ c'))) * (boxLenE H K : ℝ) ^ K
        ≤ boxSurvivors K (boxLenE H K) P r

/-- Scales: for large `H`, `E ≥ H/2`, `(log E)² ≤ Z₁(H) ≤ exp((log E)^δ)` for `c' < δ`. -/
lemma sprime_scales (c' δ : ℝ) (hc' : 0 < c') (hcδ : c' < δ) (K : ℕ) :
    ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H →
      (H : ℝ) / 2 ≤ boxLenE H K ∧
      Real.log (boxLenE H K) ^ 2 ≤ Real.exp (Real.log H ^ c') ∧
      Real.exp (Real.log H ^ c') ≤ Real.exp (Real.log (boxLenE H K) ^ δ) := by
  have hδ : 0 < δ := lt_trans hc' hcδ
  set k := 3 + Nat.clog 2 K with hk
  set u₀ : ℝ := 4 / c' ^ 2 + 2 / c' + 10 with hu₀
  set L₀ : ℝ := max (max (Real.exp u₀) ((2 : ℝ) ^ (δ / (δ - c')) * 2 + 2)) (2 * Real.log 2 + 2) with hL₀
  refine ⟨max (2 * (k : ℝ) + 2) (Real.exp L₀), fun H hH => ?_⟩
  have hHk : 2 * (k : ℝ) + 2 ≤ H := le_trans (le_max_left _ _) hH
  have hHL : Real.exp L₀ ≤ H := le_trans (le_max_right _ _) hH
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (Real.exp_pos _) hHL
  have hE : (H : ℝ) / 2 ≤ boxLenE H K := by
    unfold boxLenE
    have hkH : k ≤ H := by
      have : (k : ℝ) ≤ H := by linarith [show (0 : ℝ) ≤ k by positivity]
      exact_mod_cast this
    have : (H - 3 - Nat.clog 2 K : ℕ) = H - k := by omega
    rw [this, Nat.cast_sub hkH]
    linarith
  refine ⟨hE, ?_, ?_⟩
  · set L := Real.log H with hL
    have hLL₀ : L₀ ≤ L := by rw [hL, ← Real.exp_le_exp, Real.exp_log hHpos]; exact hHL
    have hLu : Real.exp u₀ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL₀
    have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hLu
    have hEpos : (0 : ℝ) < boxLenE H K := by linarith
    have hlogE : Real.log (boxLenE H K) ≤ L := Real.log_le_log hEpos (by
      unfold boxLenE; exact_mod_cast Nat.sub_le _ _ |>.trans (Nat.sub_le _ _))
    have hlogE0 : 0 ≤ Real.log (boxLenE H K) := Real.log_nonneg (by linarith)
    -- L² ≤ exp(L^{c'})
    set u := Real.log L with hu
    have huu : u₀ ≤ u := by rw [hu, ← Real.exp_le_exp, Real.exp_log hLpos]; exact hLu
    have hu₀10 : 10 ≤ u₀ := by
      have : 0 ≤ 4 / c' ^ 2 + 2 / c' := by positivity
      rw [hu₀]; linarith
    have hu0 : 0 < u := by linarith
    have hLc : L ^ c' = Real.exp (c' * u) := by rw [Real.rpow_def_of_pos hLpos, hu, mul_comm]
    have h2u : 2 * u ≤ Real.exp (c' * u) := by
      have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ c' * u by positivity)
      have : 2 * u ≤ (c' * u) ^ 2 / 2 := by
        have h1 : 4 / c' ^ 2 ≤ u := by
          have : 0 ≤ 2 / c' := by positivity
          rw [hu₀] at huu; linarith
        rw [div_le_iff₀ (by positivity)] at h1
        have e : (c' * u) ^ 2 / 2 = (u * c' ^ 2) * u / 2 := by ring
        rw [e]
        have := mul_le_mul_of_nonneg_right h1 hu0.le
        linarith
      have hcu : 0 ≤ c' * u := by positivity
      linarith
    have hL2 : L ^ 2 ≤ Real.exp (L ^ c') := by
      rw [hLc]
      calc L ^ 2 = Real.exp (2 * u) := by rw [hu, show (2 : ℝ) * Real.log L = Real.log (L ^ 2) by
            rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
        _ ≤ _ := Real.exp_le_exp.2 h2u
    calc Real.log (boxLenE H K) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlogE0 hlogE 2
      _ ≤ _ := hL2
  · apply Real.exp_le_exp.2
    set L := Real.log H with hL
    have hLL₀ : L₀ ≤ L := by rw [hL, ← Real.exp_le_exp, Real.exp_log hHpos]; exact hHL
    have hL2 : (2 : ℝ) ^ (δ / (δ - c')) * 2 + 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL₀
    have hLlog2 : 2 * Real.log 2 + 2 ≤ L := le_trans (le_max_right _ _) hLL₀
    have hEpos : (0 : ℝ) < boxLenE H K := by linarith
    have hlogE : L / 2 ≤ Real.log (boxLenE H K) := by
      have h1 : Real.log ((H : ℝ) / 2) ≤ Real.log (boxLenE H K) := Real.log_le_log (by positivity) hE
      rw [Real.log_div hHpos.ne' (by norm_num)] at h1
      linarith
    have hLpos : 0 < L := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
    have h1 : (L / 2) ^ δ ≤ Real.log (boxLenE H K) ^ δ := Real.rpow_le_rpow (by positivity) hlogE hδ.le
    have h2 : L ^ c' ≤ (L / 2) ^ δ := by
      rw [Real.div_rpow hLpos.le (by norm_num)]
      rw [le_div_iff₀ (by positivity)]
      have h3 : (2 : ℝ) ^ δ ≤ L ^ (δ - c') := by
        have h4 : (2 : ℝ) ^ (δ / (δ - c')) ≤ L := by linarith [show (0 : ℝ) < 2 ^ (δ / (δ - c')) by positivity]
        have h5 := Real.rpow_le_rpow (by positivity) h4 (show 0 ≤ δ - c' by linarith)
        rwa [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ (by linarith)] at h5
      calc L ^ c' * 2 ^ δ ≤ L ^ c' * L ^ (δ - c') := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = L ^ δ := by rw [← Real.rpow_add hLpos]; ring_nf
    linarith

/-- The core estimate transported to the box `[0,E)^K`, `E = H − 3 − ⌈log₂ K⌉`. -/
theorem sprime_E_of_core (hcore : SprimeCore) (c' : ℝ) (hc' : 0 < c') (hc'3 : c' < 1 / 3) :
    ∀ η : ℝ, 0 < η → η < 1 → ∃ K : ℕ, Even K ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℝ, 1 ≤ A → ∃ H₀ : ℝ,
    ∀ H : ℕ, H₀ ≤ H → ∀ (P : Finset ℕ) (r : ℕ → ℕ), (∀ q ∈ P, q.Prime ∧ q ≠ 2) →
      (∏ q ∈ P, (q : ℝ)) ≤ 2 ^ (A * H) →
      (∀ q ∈ P, (ord2 q : ℝ) ≤ Real.exp (Real.log H ^ c') ∨ (H : ℝ) ^ η ≤ ord2 q ∨
        (ord2 q : ℝ) ^ (10 : ℝ) ≤ q) →
      η / 2 * (c₀ / Real.log (3 * Real.exp (Real.log H ^ c'))) * (boxLenE H K : ℝ) ^ K
        ≤ boxSurvivors K (boxLenE H K) P r := by
  intro η hη hη1
  set δ : ℝ := (c' + 1 / 3) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hδ3 : δ < 1 / 3 := by rw [hδdef]; linarith
  have hcδ : c' < δ := by rw [hδdef]; linarith
  obtain ⟨K, hKe, c₀, hc₀, hA⟩ := hcore δ η hδ hδ3 hη hη1
  refine ⟨K, hKe, c₀, hc₀, fun A hA1 => ?_⟩
  obtain ⟨N₀, hN⟩ := hA (2 * A) (by linarith)
  obtain ⟨Hs, hS⟩ := sprime_scales c' δ hc' hcδ K
  refine ⟨max (max Hs (2 * N₀ + 2)) 1, fun H hH P r hP hprod hcls => ?_⟩
  have hHs : Hs ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hHN : 2 * N₀ + 2 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hH1 : (1 : ℝ) ≤ H := le_trans (le_max_right _ _) hH
  obtain ⟨hE2, hlogE, hZE⟩ := hS H hHs
  have hEH : (boxLenE H K : ℝ) ≤ H := by
    unfold boxLenE; exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hEN : N₀ ≤ (boxLenE H K : ℝ) := by linarith
  have hEpos : (0 : ℝ) < boxLenE H K := by linarith
  have hprodE : (∏ q ∈ P, (q : ℝ)) ≤ 2 ^ (2 * A * (boxLenE H K : ℝ)) := by
    refine le_trans hprod (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    nlinarith
  refine hN (boxLenE H K) hEN (Real.exp (Real.log H ^ c')) hlogE hZE P r hP hprodE (fun q hq => ?_)
  rcases hcls q hq with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (le_trans (Real.rpow_le_rpow (by positivity) hEH hη.le) h))
  · exact Or.inr (Or.inr h)

lemma log3Z_pos (c' : ℝ) (H : ℕ) (hH : (1 : ℝ) ≤ H) : 0 < Real.log (3 * Real.exp (Real.log H ^ c')) := by
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have h1 : 0 ≤ Real.log H := Real.log_nonneg hH
  have h2 : 0 ≤ Real.log H ^ c' := Real.rpow_nonneg h1 _
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- **Theorem S″** (sparse middle primes are harmless). -/
theorem thmSdouble (hcore : SprimeCore) (c' : ℝ) (hc' : 0 < c') (hc'3 : c' < 1 / 3) : TheoremSdouble c' := by
  intro η hη hη1
  obtain ⟨K, hKe, c₀, hc₀, hA⟩ := sprime_E_of_core hcore c' hc' hc'3 η hη hη1
  refine ⟨K, hKe, c₀, hc₀, fun A hA1 => ?_⟩
  obtain ⟨H₀, hH⟩ := hA A hA1
  refine ⟨max H₀ 1, fun H hH0 P r hP hprod hcls => ?_⟩
  have h := hH H (le_trans (le_max_left _ _) hH0) P r hP hprod (fun q hq => by
    rcases hcls q hq with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.2.2))
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hlog := log3Z_pos c' H (le_trans (le_max_right _ _) hH0)
  have : 0 ≤ c₀ / Real.log (3 * Real.exp (Real.log H ^ c')) := by positivity
  nlinarith

/-- **Theorem S′** (small-order heads and large-order tails). -/
theorem thmSprime (hcore : SprimeCore) (c' : ℝ) (hc' : 0 < c') (hc'3 : c' < 1 / 3) : TheoremSprime c' := by
  intro η hη hη1
  obtain ⟨K, hKe, c₀, hc₀, hA⟩ := sprime_E_of_core hcore c' hc' hc'3 η hη hη1
  refine ⟨K, hKe, c₀, hc₀, fun A hA1 => ?_⟩
  obtain ⟨H₀, hH⟩ := hA A hA1
  exact ⟨H₀, fun H hH0 P r hP hprod hcls => hH H hH0 P r hP hprod (fun q hq => by
    rcases hcls q hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h))⟩

end E3

namespace E3

/-- The core estimate from published inputs. -/
theorem sprimeCore_lit (hBR : HeadSandwich.BazziRazborov) (hBGK : Erdos10.E0.BGK) (hB : BourgainArbitrary)
    (hBC2 : Erdos10.E0.BourgainChangTwoPrime) (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh)
    (hBC : BourgainChangCor45) : SprimeCore :=
  sprimeCore (headDimOneBoxComparable_of_bazzi hBR (headDimOne_lit hBGK hB hBC2 hBSG hBT))
    (MS.headBox_of_inputs hBR (bgkPrime_of_E0 hBGK) hBT (E3.MSP.mixedTail_of_BC hBC)
      (E3.MSP.completeMoments_lit hBGK hB hBSG hBT))
    (atomLemma_of_E0 hBGK hBSG) hBC

/-- **Theorem S′** from published inputs. -/
theorem thmSprime_lit (hBR : HeadSandwich.BazziRazborov) (hBGK : Erdos10.E0.BGK) (hB : BourgainArbitrary)
    (hBC2 : Erdos10.E0.BourgainChangTwoPrime) (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh)
    (hBC : BourgainChangCor45) (c' : ℝ) (hc' : 0 < c') (hc'3 : c' < 1 / 3) : TheoremSprime c' :=
  thmSprime (sprimeCore_lit hBR hBGK hB hBC2 hBSG hBT hBC) c' hc' hc'3

/-- **Theorem S″** from published inputs. -/
theorem thmSdouble_lit (hBR : HeadSandwich.BazziRazborov) (hBGK : Erdos10.E0.BGK) (hB : BourgainArbitrary)
    (hBC2 : Erdos10.E0.BourgainChangTwoPrime) (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh)
    (hBC : BourgainChangCor45) (c' : ℝ) (hc' : 0 < c') (hc'3 : c' < 1 / 3) : TheoremSdouble c' :=
  thmSdouble (sprimeCore_lit hBR hBGK hB hBC2 hBSG hBT hBC) c' hc' hc'3

end E3

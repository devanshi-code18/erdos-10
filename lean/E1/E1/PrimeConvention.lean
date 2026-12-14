module
public import E1.CongruenceConsequences
@[expose] public section

open Finset Filter Topology Asymptotics
open scoped BigOperators Classical
noncomputable section
namespace Erdos10.E1

/-- Representability allowing every prime, including 2. -/
def primeRepresented (k n : ℕ) : Prop := ∃ p j : ℕ, p.Prime ∧ j≤k ∧
  ∃ a : Fin j→ℕ, n=p+∑ i,2^(a i)

def primeFailureDensity (k X : ℕ) : ℝ :=
  2*((((Finset.Ioc 0 X).filter (fun n => Odd n ∧ ¬primeRepresented k n)).card:ℕ):ℝ)/(X:ℝ)

private def twoRepresented (k n : ℕ) : Prop := ∃ j≤k, ∃ a : Fin j→ℕ, n=2+∑ i,2^(a i)

private lemma twoRepresented_count (k X : ℕ) :
    ((Finset.Ioc 0 X).filter (twoRepresented k)).card ≤ (k+1)*(Nat.log 2 X+1)^k := by
  let L := Nat.log 2 X+1
  let S := Σ j : Fin (k+1),Fin j.val→Fin L
  let f (a : S) : ℕ := 2+∑ i,(2:ℕ)^((a.2 i).val)
  have hIncl : (Finset.Ioc 0 X).filter (twoRepresented k) ⊆ (univ:Finset S).image f := by
    intro n hn
    obtain ⟨hn,⟨j,hj,a,he⟩⟩ := Finset.mem_filter.mp hn
    have hX := (Finset.mem_Ioc.mp hn).2
    have hb (i : Fin j) : a i < L := by
      have hP := Finset.single_le_sum (f := fun i : Fin j => (2:ℕ)^(a i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hPow : (2:ℕ)^(a i)≤X := by omega
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hPow)
    let a' : S := ⟨⟨j,Nat.lt_succ_of_le hj⟩,fun i => ⟨a i,hb i⟩⟩
    exact Finset.mem_image.mpr ⟨a',Finset.mem_univ _,he.symm⟩
  refine (Finset.card_le_card hIncl).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ,Fintype.card_sigma]
  have hCard (j : Fin (k+1)) : Fintype.card (Fin j.val→Fin L) ≤ L^k := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    apply Nat.pow_le_pow_right (show 0 < L by dsimp [L]; omega)
    exact Nat.le_of_lt_succ j.isLt
  refine (Finset.sum_le_sum (fun j _ => hCard j)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  rfl

private lemma logTwoLength_le (X : ℕ) (hX : 2≤X) :
    ((Nat.log 2 X+1:ℕ):ℝ)≤(2/Real.log 2)*Real.log X := by
  have hX' : (2:ℝ)≤X := by exact_mod_cast hX
  have hP : (2:ℝ)^Nat.log 2 X≤X := by exact_mod_cast Nat.pow_log_le_self 2 (show X≠0 by omega)
  have h := Real.log_le_log (by positivity) hP
  rw [Real.log_pow] at h
  have h₁ := Real.log_le_log (by norm_num : (0:ℝ)<2) hX'
  have h₂ : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  rw [Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div]
  exact (le_div_iff₀ h₂).mpr (by nlinarith only [h,h₁])

/-- Replacing the odd-prime convention by all primes changes the prefix
failure density by a function tending to zero. -/
theorem fixed_density_all_primes (hm : MertensReciprocal) (hl : MertensLogPrime)
    (hLocal : FixedLocal83Interface) (hHL : AveragedHardyLittlewood) (k : ℕ) (hk : 2≤k) :
    Tendsto (primeFailureDensity k) atTop (𝓝 (piCov k)) := by
  let B (X : ℕ) := 2*((k+1:ℕ):ℝ)*((2/Real.log 2)*Real.log X)^k/(X:ℝ)
  have hB : Tendsto B atTop (𝓝 0) := by
    have hO : (fun x : ℝ => (Real.log x)^k) =o[atTop] fun x => x := by
      simpa only [Real.rpow_natCast,Real.rpow_one] using isLittleO_log_rpow_rpow_atTop (s:=1) (k:ℝ) (by norm_num)
    have h := ((hO.const_mul_left (2*((k+1:ℕ):ℝ)*(2/Real.log 2)^k)).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    apply h.congr'
    exact Eventually.of_forall (fun X => by simp only [Function.comp_def,B,mul_pow]; ring)
  have hD := fixed_density hm hl hLocal hHL k hk
  have hLo : Tendsto (fun X => oddFailureDensity k X-B X) atTop (𝓝 (piCov k)) := by simpa using hD.sub hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hD ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with X hX
    let F := (Finset.Ioc 0 X).filter (fun n => Odd n ∧ ¬oddPrimeRepresented k n)
    let G := (Finset.Ioc 0 X).filter (fun n => Odd n ∧ ¬primeRepresented k n)
    let S := (Finset.Ioc 0 X).filter (twoRepresented k)
    have hFG : F⊆G∪S := by
      intro n hn
      obtain ⟨hn,ho,hf⟩ := Finset.mem_filter.mp hn
      by_cases h : primeRepresented k n
      · obtain ⟨p,j,hp,hj,a,he⟩ := h
        have h2 : p=2 := by
          by_contra hd
          exact hf ⟨p,j,hp,hp.odd_of_ne_two hd,hj,a,he⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn,j,hj,a,by rwa [h2] at he⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,ho,h⟩)
    have hn : (F.card:ℝ)≤(G.card:ℝ)+(S.card:ℝ) := by exact_mod_cast (Finset.card_le_card hFG).trans (Finset.card_union_le _ _)
    have hSC := twoRepresented_count k X
    have hBound : (S.card:ℝ)≤((k+1:ℕ):ℝ)*((2/Real.log 2)*Real.log X)^k := by
      refine (show (S.card:ℝ)≤((k+1:ℕ):ℝ)*((Nat.log 2 X+1:ℕ):ℝ)^k by exact_mod_cast hSC).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (logTwoLength_le X hX) _) (by positivity)
    change 2*(F.card:ℝ)/(X:ℝ)-B X≤2*(G.card:ℝ)/(X:ℝ)
    have hX' : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
    unfold B
    rw [←sub_div]
    exact (div_le_div_iff_of_pos_right hX').mpr (by linarith only [hn,hBound])
  · refine Eventually.of_forall (fun X => ?_)
    let F := (Finset.Ioc 0 X).filter (fun n => Odd n ∧ ¬oddPrimeRepresented k n)
    let G := (Finset.Ioc 0 X).filter (fun n => Odd n ∧ ¬primeRepresented k n)
    have h : G⊆F := by
      intro n hn
      obtain ⟨hn,ho,hf⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hn,ho,fun ⟨p,j,hp,_,hj,a,he⟩ => hf ⟨p,j,hp,hj,a,he⟩⟩
    change 2*(G.card:ℝ)/(X:ℝ)≤2*(F.card:ℝ)/(X:ℝ)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card h) (by norm_num)) (by positivity)

end Erdos10.E1

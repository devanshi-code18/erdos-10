import E6.SignedParseval

/-! # The one-power seed: prefix transfer from the published unweighted pair bound -/

namespace Erdos10.Explicit.Signed

open Finset Filter MeasureTheory Erdos10.Uncond
open scoped Topology Classical

noncomputable section

def jump (j : ℕ) : ℕ := 2^(j+1)
def gap (i j : ℕ) : ℕ := (jump i-jump j)+(jump j-jump i)

def wPair (A : Finset ℕ) (h : ℕ) : ℝ :=
  ∑ pp ∈ (A ×ˢ A).filter (fun pp => pp.1=pp.2+h), Real.log (pp.1:ℝ)*Real.log (pp.2:ℝ)

lemma inputPrime_subset (w : Layout) (X : ℝ) : inputPrimes w X ⊆ allPrimes
    (match w with | .window => ⌊2*X⌋₊ | .prefix => ⌊X⌋₊) := by
  intro p hp
  exact (mem_filter.mp hp).1

lemma prefixPrime_subset (X : ℝ) : inputPrimes .prefix X ⊆ allPrimes ⌊X⌋₊ := inputPrime_subset .prefix X

lemma log_prefixPrime_le {X : ℝ} (hX : 1≤X) {p : ℕ} (hp : p∈inputPrimes .prefix X) :
    Real.log (p:ℝ) ≤ Real.log (⌊X⌋₊:ℝ) := by
  have h := mem_filter.mp (prefixPrime_subset X hp)
  have hp' : p≤⌊X⌋₊ := Nat.le_of_lt_succ (mem_range.mp h.1)
  exact Real.log_le_log (by exact_mod_cast h.2.pos) (by exact_mod_cast hp')

lemma prefixPair_weighted (hJT : JohnstonTrudgianProp2) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 0<h → h<⌊X⌋₊ → Even h →
      wPair (inputPrimes .prefix X) h ≤ (33907/10000+ε)*singularSeries h*(⌊X⌋₊:ℝ) := by
  intro ε hε
  have h := (tendsto_nat_floor_atTop : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop).eventually
    (hJT (2*ε) (by positivity))
  filter_upwards [h,eventually_ge_atTop (2:ℝ)] with X hJ hX
  intro g hg hgX he
  have hN : 2≤⌊X⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_cast)
  have hlog : 0<Real.log (⌊X⌋₊:ℝ) := Real.log_pos (by exact_mod_cast (show 1<⌊X⌋₊ by omega))
  let A := inputPrimes .prefix X
  let F : Finset (ℕ×ℕ) := (A ×ˢ A).filter (fun pp => pp.1=pp.2+g)
  have hc : F.card≤pairCount ⌊X⌋₊ g := by
    apply card_le_card
    intro pp hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    obtain ⟨hf,hs⟩ := mem_product.mp hp1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨prefixPrime_subset X hf,prefixPrime_subset X hs⟩,hp2⟩
  have hC : (F.card:ℝ)≤pairCount ⌊X⌋₊ g := by exact_mod_cast hc
  calc
    _ ≤ ∑ _ ∈ F, (Real.log (⌊X⌋₊:ℝ))^2 := by
      apply sum_le_sum
      intro pp hp
      obtain ⟨hp1,hp2⟩ := mem_product.mp (mem_filter.mp hp).1
      rw [pow_two]
      exact mul_le_mul (log_prefixPrime_le (by linarith) hp1) (log_prefixPrime_le (by linarith) hp2)
        (Real.log_natCast_nonneg _) hlog.le
    _ = _ * (Real.log (⌊X⌋₊:ℝ))^2 := by simp [nsmul_eq_mul]
    _ ≤ ((pairCount ⌊X⌋₊ g:ℕ):ℝ)*(Real.log (⌊X⌋₊:ℝ))^2 :=
      mul_le_mul_of_nonneg_right hC (sq_nonneg _)
    _ ≤ ((67814/10000+2*ε)*(singularSeries g/2)*(⌊X⌋₊:ℝ)/(Real.log (⌊X⌋₊:ℝ))^2)*
          (Real.log (⌊X⌋₊:ℝ))^2 := mul_le_mul_of_nonneg_right (hJ g hg hgX he) (sq_nonneg _)
    _ = _ := by field_simp [hlog.ne']; ring

lemma gap_pos {i j : ℕ} (h : i≠j) : 0<gap i j := by
  have he : jump i ≠ jump j := by
    intro he
    apply h
    unfold jump at he
    exact Nat.succ.inj (Nat.pow_right_injective (by decide : 1<2) he)
  unfold gap
  omega

lemma jump_even (i : ℕ) : Even (jump i) := by
  rw [jump,pow_succ]
  exact even_iff_two_dvd.mpr ⟨2^i,by ring⟩

lemma gap_even (i j : ℕ) : Even (gap i j) := by
  have h₁ := even_iff_two_dvd.mp (jump_even i)
  have h₂ := even_iff_two_dvd.mp (jump_even j)
  exact even_iff_two_dvd.mpr (dvd_add (Nat.dvd_sub h₁ h₂) (Nat.dvd_sub h₂ h₁))

lemma pair_eq_wPair (A : Finset ℕ) {i j : ℕ} (hne : i≠j) :
    (∑ pp ∈ A×ˢ A, if pp.1+jump i=pp.2+jump j then Real.log (pp.1:ℝ)*Real.log (pp.2:ℝ) else 0)
       = wPair A (gap i j) := by
  have hg : 0<gap i j := gap_pos hne
  rw [← sum_filter]
  unfold wPair
  rcases le_or_gt (jump i) (jump j) with hh|hh
  · apply sum_congr
    · ext pp
      simp only [mem_filter]
      exact and_congr_right (fun _ => by unfold gap; omega)
    · intros; rfl
  · let l : ℕ×ℕ → ℕ×ℕ := Prod.swap
    refine sum_bij (fun pp _ => l pp) ?_ ?_ ?_ ?_
    · intro pp hp
      obtain ⟨hA,hpq⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_product.mp hA
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,?_⟩
      dsimp [l,gap]
      omega
    · intro a _ b _ he
      exact Prod.swap_injective he
    · intro pp hp
      obtain ⟨hA,hpq⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_product.mp hA
      refine ⟨pp.swap,mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,?_⟩,rfl⟩
      dsimp [gap] at hpq ⊢
      omega
    · intro pp _
      exact mul_comm _ _

lemma integral_one_power (A : Finset ℕ) (L : ℕ) :
    (∫ α in Set.Icc (0:ℝ) 1, ‖primeSpectrum A α‖^2*‖dyadic L α‖^2) =
      ((L:ℝ)*∑ p∈A,Real.log (p:ℝ)^2+
        ∑ i∈range L,∑ j∈(range L).erase i,wPair A (gap i j))/(L:ℝ)^2 := by
  let F := (range L)×ˢ A
  let f (α : ℝ) := ∑ a∈F,(Real.log (a.2:ℝ):ℂ)*phase (((a.2+jump a.1:ℕ):ℝ)*α)
  have hF (α : ℝ) : primeSpectrum A α*dyadic L α=f α/(L:ℂ) := by
    unfold primeSpectrum dyadic f F jump
    rw [← mul_div_assoc,Finset.sum_product,Finset.sum_mul_sum,Finset.sum_comm (s := A) (t := range L)]
    apply congrArg (fun t : ℂ => t/(L:ℂ))
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro p _
    simp only [Nat.cast_add,add_mul,phase_eq_ex,ex_add]
    ring
  have hp := Erdos10.Uncond.parseval F (fun a=>Real.log (a.2:ℝ)) (fun a=>((a.2+jump a.1:ℕ):ℤ))
  simp only [Int.cast_natCast,← phase_eq_ex] at hp
  have hp' : (∫ α in Set.Icc (0:ℝ) 1,‖f α‖^2) =
      ∑ i∈F,∑ j∈F,if i.2+jump i.1=j.2+jump j.1 then Real.log (i.2:ℝ)*Real.log (j.2:ℝ) else 0 := by
    rw [← Erdos10.Uncond.intervalIntegral_eq_Icc]
    simpa only [f,Int.natCast_inj] using hp
  have hs : ∀ α, ‖primeSpectrum A α‖^2*‖dyadic L α‖^2 = ‖f α‖^2/(L:ℝ)^2 := by
    intro α
    rw [← mul_pow,← norm_mul,hF,norm_div,Complex.norm_natCast,div_pow]
  simp_rw [hs,div_eq_mul_inv]
  rw [integral_mul_const,hp']
  apply congrArg (fun a : ℝ => a*((L:ℝ)^2)⁻¹)
  simp only [F,Finset.sum_product]
  simp_rw [Finset.sum_comm (s := A) (t := range L)]
  have key (i j : ℕ) : (∑ p∈A,∑ q∈A,if p+jump i=q+jump j then Real.log (p:ℝ)*Real.log (q:ℝ) else 0) =
      if i=j then ∑ p∈A,Real.log (p:ℝ)^2 else wPair A (gap i j) := by
    by_cases hij : i=j
    · subst j
      rw [if_pos rfl]
      simp_rw [Nat.add_right_cancel_iff]
      refine sum_congr rfl fun p hp => ?_
      rw [Finset.sum_eq_single_of_mem p hp]
      · simp [pow_two]
      · intro q _ hq; simp [Ne.symm hq]
    · rw [if_neg hij]
      exact (Finset.sum_product' A A (fun p q =>
        if p+jump i=q+jump j then Real.log (p:ℝ)*Real.log (q:ℝ) else 0)).symm.trans (pair_eq_wPair A hij)
  simp_rw [key]
  have row (i : ℕ) (hi : i∈range L) :
      (∑ j∈range L, if i=j then ∑ p∈A, Real.log (p:ℝ)^2 else wPair A (gap i j)) =
      (∑ p∈A, Real.log (p:ℝ)^2)+(∑ j∈(range L).erase i,wPair A (gap i j)) := by
    rw [← Finset.add_sum_erase _ _ hi,if_pos rfl]
    apply congrArg ((∑ p∈A, Real.log (p:ℝ)^2)+·)
    exact sum_congr rfl fun j hj => if_neg (Ne.symm (ne_of_mem_erase hj))
  rw [sum_congr rfl row,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]

end
end Erdos10.Explicit.Signed

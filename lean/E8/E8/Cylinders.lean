import E8.HighDigits
import E8.Entropy

/-! # Binary cylinder counting -/

namespace E8
open Finset Set MeasureTheory

/-- Record the positions at which consecutive bits differ. -/
def bitChanges (L : ℕ) (v : Fin (L+1) → Bool) : Finset (Fin L) :=
  univ.filter (fun j => v j.castSucc ≠ v j.succ)

lemma bitChanges_injective (L : ℕ) :
    Function.Injective (fun v : Fin (L+1) → Bool => (v 0,bitChanges L v)) := by
  intro u v h
  have hzero : u 0 = v 0 := congrArg Prod.fst h
  have hchg : bitChanges L u = bitChanges L v := congrArg Prod.snd h
  funext j
  induction j using Fin.induction with
  | zero => exact hzero
  | succ j ih =>
    have hc : u j.castSucc ≠ u j.succ ↔ v j.castSucc ≠ v j.succ := by
      have hh : j ∈ bitChanges L u ↔ j ∈ bitChanges L v := by rw [hchg]
      simpa [bitChanges] using hh
    rw [ih] at hc
    cases h₁ : v j.castSucc <;> cases h₂ : u j.succ <;> cases h₃ : v j.succ <;>
      simp_all

/-- Leading bits, most significant first; extra leading zeroes are allowed. -/
def word (L i : ℕ) (j : Fin (L+1)) : Bool := i.testBit (L-j.val)

lemma word_injective (L : ℕ) : Set.InjOn (word L) (Set.Iio (2^(L+1) : ℕ)) := by
  intro i hi j hj h
  apply Nat.eq_of_testBit_eq
  intro a
  by_cases ha : a ≤ L
  · have h' := congrFun h (⟨L-a,by omega⟩ : Fin (L+1))
    have he : L - (L-a) = a := by omega
    simpa only [word,he] using h'
  · have hp : (2:ℕ)^(L+1) ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (hi.trans_le hp),Nat.testBit_eq_false_of_lt (hj.trans_le hp)]

noncomputable def goodWords (L : ℕ) (a : ℝ) : Finset ℕ := by
  classical
  exact (range (2^(L+1))).filter (fun i => ((bitChanges L (word L i)).card : ℝ) ≤ a*L)

/-- A binary word is determined by its initial bit and its set of transitions. -/
theorem card_goodWords (L : ℕ) (a : ℝ) : (goodWords L a).card ≤ 2 * binomialBall L a := by
  classical
  let indices := (range (L+1)).filter (fun i : ℕ => (i:ℝ) ≤ a*L)
  let small : Finset (Finset (Fin L)) := indices.biUnion (fun j => (univ : Finset (Fin L)).powersetCard j)
  let enc (m : ℕ) : Bool × Finset (Fin L) := (word L m 0, bitChanges L (word L m))
  have hm : Set.MapsTo enc (goodWords L a : Set ℕ)
      (↑(Finset.product (univ : Finset Bool) small) : Set (Bool × Finset (Fin L))) := by
    intro m hm
    have hm' := mem_filter.mp (show m ∈ goodWords L a from hm)
    change enc m ∈ ((univ : Finset Bool) ×ˢ small)
    apply mem_product.mpr
    refine ⟨mem_univ _,mem_biUnion.mpr ?_⟩
    refine ⟨(bitChanges L (word L m)).card,?_ ,?_⟩
    · apply mem_filter.mpr
      refine ⟨mem_range.mpr ?_,hm'.2⟩
      have h := card_le_univ (bitChanges L (word L m))
      simp at h
      omega
    · exact mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  have hi : Set.InjOn enc (goodWords L a : Set ℕ) := by
    intro x hx y hy he
    apply word_injective L (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
    exact bitChanges_injective L he
  have hc := card_le_card_of_injOn enc hm hi
  have hb : small.card ≤ ∑ i ∈ indices, L.choose i := by
    unfold small
    refine card_biUnion_le.trans_eq ?_
    exact sum_congr rfl (fun i _ => by simp [card_powersetCard])
  have hc' : (goodWords L a).card ≤ 2 * ∑ i ∈ indices, L.choose i := by
    change (goodWords L a).card ≤ ((univ : Finset Bool) ×ˢ small).card at hc
    rw [card_product] at hc
    have hbool : (univ : Finset Bool).card = 2 := by decide
    rw [hbool] at hc
    exact hc.trans (Nat.mul_le_mul_left 2 hb)
  change ((goodWords L a).card:ℝ) ≤ 2 * ∑ i ∈ indices, (L.choose i:ℝ)
  exact_mod_cast hc'

private lemma transition_mod_four (x : ℝ) :
    Int.fract x ∈ Set.Ico ((1:ℝ)/4) ((3:ℝ)/4) ↔ ⌊4*x⌋ % 4 = 1 ∨ ⌊4*x⌋ % 4 = 2 := by
  have hf₀ := Int.fract_nonneg x
  have hf₁ := Int.fract_lt_one x
  have hA : 4*x = 4*Int.fract x + ((4*⌊x⌋ : ℤ) : ℝ) := by
    push_cast
    unfold Int.fract
    ring
  have hfloor₀ : 0 ≤ ⌊4*Int.fract x⌋ := Int.floor_nonneg.mpr (by positivity)
  have hfloor₁ : ⌊4*Int.fract x⌋ < 4 := Int.floor_lt.mpr (by push_cast; linarith)
  have hF : ⌊4*x⌋ % 4 = ⌊4*Int.fract x⌋ := by
    rw [hA,Int.floor_add_intCast]
    omega
  rw [hF]
  change ((1:ℝ)/4 ≤ Int.fract x ∧ Int.fract x < (3:ℝ)/4) ↔ _
  constructor
  · intro h
    have h₁ : (1:ℤ) ≤ ⌊4*Int.fract x⌋ := Int.le_floor.mpr (by push_cast; linarith [h.1])
    have h₃ : ⌊4*Int.fract x⌋ < (3:ℤ) := Int.floor_lt.mpr (by push_cast; linarith [h.2])
    omega
  · intro h
    have h₁ : (1:ℤ) ≤ ⌊4*Int.fract x⌋ := by omega
    have h₃ : ⌊4*Int.fract x⌋ < (3:ℤ) := by omega
    have h₁' := Int.le_floor.mp h₁
    have h₃' := Int.floor_lt.mp h₃
    norm_num at h₁' h₃'
    exact ⟨by linarith,by linarith⟩

lemma word_change_iff (L m : ℕ) (j : Fin L) :
    j ∈ bitChanges L (word L m) ↔
      (m / 2^(L-1-j.val)) % 4 = 1 ∨ (m / 2^(L-1-j.val)) % 4 = 2 := by
  have hj := j.isLt
  have h₁ : L-j.val = (L-1-j.val)+1 := by omega
  have h₂ : L-(j.val+1) = L-1-j.val := by omega
  simp only [bitChanges,mem_filter,mem_univ,true_and,word,Fin.val_castSucc,Fin.val_succ,h₁,h₂,
    Nat.testBit_eq_decide_div_mod_eq]
  rw [pow_succ,← Nat.div_div_eq_div_mul]
  generalize m / 2 ^ (L - 1 - j.val) = n
  have h₀ := Nat.mod_lt n (by decide : 0 < 4)
  have hb : n % 4 + 4*(n/4) = n := Nat.mod_add_div _ _
  have h₃ := Nat.mod_lt n (by decide : 0 < 2)
  have h₄ := Nat.mod_lt (n/2) (by decide : 0 < 2)
  have hb₂ := Nat.mod_add_div n 2
  have hb₃ := Nat.mod_add_div (n/2) 2
  have hdiv : n / 2 / 2 = n / 4 := by rw [Nat.div_div_eq_div_mul]
  rw [hdiv] at hb₃
  by_cases h1 : n / 2 % 2 = 1 <;> by_cases h2 : n % 2 = 1 <;> simp [h1,h2] <;> omega

/-- The binary digits in the cylinder indexed by `m=floor(2^(L+1)y)`
    determine the transition of the doubled orbit even at terminating endpoints. -/
theorem cylinder_transition (L : ℕ) (y : ℝ) (hy : 0 ≤ y) (j : Fin L) :
    j ∈ bitChanges L (word L ⌊(2:ℝ)^(L+1)*y⌋₊) ↔
      Int.fract ((2:ℝ)^j.val*y) ∈ Set.Ico ((1:ℝ)/4) ((3:ℝ)/4) := by
  have hj := j.isLt
  have hpow : 4*(2:ℝ)^j.val*y = ((2:ℝ)^(L+1)*y) / ((2:ℕ)^(L-1-j.val) : ℝ) := by
    push_cast
    apply (eq_div_iff (by positivity : (2:ℝ)^(L-1-j.val) ≠ 0)).2
    calc
      4*(2:ℝ)^j.val*y*2^(L-1-j.val) = (2:ℝ)^2 * 2^j.val * 2^(L-1-j.val) * y := by ring
      _ = _ := by rw [← pow_add,← pow_add,show 2+j.val+(L-1-j.val)=L+1 by omega]
  have he : ⌊4 * ((2:ℝ)^j.val*y)⌋₊ = ⌊(2:ℝ)^(L+1)*y⌋₊ / 2^(L-1-j.val) := by
    rw [← mul_assoc,hpow]
    simpa only [Nat.cast_pow] using Nat.floor_div_natCast ((2:ℝ)^(L+1)*y) ((2:ℕ)^(L-1-j.val))
  have he' : (⌊4 * ((2:ℝ)^j.val*y)⌋ : ℤ) = ((⌊(2:ℝ)^(L+1)*y⌋₊ / 2^(L-1-j.val) : ℕ) : ℤ) := by
    rw [← he,Int.natCast_floor_eq_floor (by positivity)]
  rw [word_change_iff,transition_mod_four,he']
  norm_cast

end E8

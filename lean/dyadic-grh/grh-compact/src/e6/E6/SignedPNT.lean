import E6.SignedLocalization

/-! # First moments from the ordinary prime number theorem -/

namespace Erdos10.Explicit.Signed

open Finset Filter Erdos10.Uncond
open scoped Classical Topology

noncomputable section

def oddPrimePrefix (Y : ℝ) : Finset ℕ := (allPrimes ⌊Y⌋₊).filter Odd

def thetaOdd (Y : ℝ) : ℝ := ∑ p∈oddPrimePrefix Y, Real.log (p:ℝ)

/-- The ordinary prime number theorem for the logarithmically weighted odd-prime
count. Removing 2 changes the whole sum by an absolute constant. -/
def PrimeNumberInput : Prop :=
  ∀ ε > 0, ∀ᶠ Y : ℝ in atTop, |thetaOdd Y-Y| ≤ ε*Y

lemma mem_oddPrimePrefix {Y : ℝ} (hY : 0≤Y) {p : ℕ} :
    p∈oddPrimePrefix Y ↔ p.Prime ∧ Odd p ∧ (p:ℝ)≤Y := by
  simp only [oddPrimePrefix,allPrimes,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hY]
  tauto

lemma sa_even {j L : ℕ} (a : Fin j→Fin L) : Even (sa a) := by
  rw [even_iff_two_dvd,sa]
  exact Finset.dvd_sum (fun i _ => dvd_pow_self 2 (by omega))

lemma sa_le {j L : ℕ} (a : Fin j→Fin L) : sa a≤j*2^L := by
  unfold sa
  calc
    _ ≤ ∑ _ : Fin j, (2^L:ℕ) := sum_le_sum (fun i _ => Nat.pow_le_pow_right (by decide) (by have := (a i).isLt; omega))
    _ = _ := by simp

lemma prefix_subset {u v : ℝ} (hu : 0≤u) (huv : u≤v) : oddPrimePrefix u ⊆ oddPrimePrefix v := by
  intro p hp
  rw [mem_oddPrimePrefix hu] at hp
  exact (mem_oddPrimePrefix (hu.trans huv)).mpr ⟨hp.1,hp.2.1,hp.2.2.trans huv⟩

lemma prime_window_filter {X : ℝ} {s : ℕ} (hX : (s:ℝ)≤X) (hs : s≤10*2^bitLength X) (he : Even s) :
    (inputPrimes .window X).filter (fun p => p+s∈outputTargets .window X) =
      oddPrimePrefix (2*X-s) \ oddPrimePrefix (X-s) := by
  have hX₀ : 0≤X := (Nat.cast_nonneg _).trans hX
  have hs' : (s:ℝ)≤10*((2^bitLength X:ℕ):ℝ) := by exact_mod_cast hs
  ext p
  have ht : p+s∈outputTargets .window X ↔ Odd (p+s) ∧ X < (p:ℝ)+s ∧ (p:ℝ)+s≤2*X := by
    change p+s∈(targetsAll X).filter Odd ↔ _
    rw [mem_filter,mem_targetsAll hX₀,Nat.cast_add]
    tauto
  have hp : p∈inputPrimes .window X ↔
      p.Prime ∧ Odd p ∧ X-10*((2^bitLength X:ℕ):ℝ)<(p:ℝ) ∧ (p:ℝ)≤2*X := by
    simp only [inputPrimes,allPrimes,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (show 0≤2*X by linarith)]
    tauto
  rw [mem_filter,ht,hp,Finset.mem_sdiff,mem_oddPrimePrefix (by linarith : 0≤2*X-(s:ℝ)),
    mem_oddPrimePrefix (by linarith : 0≤X-(s:ℝ))]
  constructor
  · rintro ⟨⟨hpr,ho,_,_⟩,_,ha,hb⟩
    exact ⟨⟨hpr,ho,by linarith⟩,fun h => by linarith [h.2.2]⟩
  · rintro ⟨⟨hpr,ho,hb⟩,hn⟩
    have ha : X-(s:ℝ)<p := lt_of_not_ge (fun e => hn ⟨hpr,ho,e⟩)
    exact ⟨⟨hpr,ho,by linarith,by linarith [(show 0≤(s:ℝ) from Nat.cast_nonneg s)]⟩,ho.add_even he,by linarith,by linarith⟩

lemma prime_prefix_filter {X : ℝ} {s : ℕ} (hX : (s:ℝ)≤X) (he : Even s) :
    (inputPrimes .prefix X).filter (fun p => p+s∈outputTargets .prefix X) = oddPrimePrefix (X-s) := by
  have hX₀ : 0≤X := (Nat.cast_nonneg _).trans hX
  ext p
  have hp : p∈inputPrimes .prefix X ↔ p.Prime ∧ Odd p ∧ (p:ℝ)≤X := by
    simp only [inputPrimes,allPrimes,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hX₀,and_true]
    tauto
  have ht : p+s∈outputTargets .prefix X ↔ 1≤p+s ∧ (p:ℝ)+s≤X ∧ Odd (p+s) := by
    simp only [outputTargets,oddUpTo,upTo,mem_filter,mem_Icc,Nat.le_floor_iff hX₀,Nat.cast_add, and_assoc]
  rw [mem_filter,hp,ht,mem_oddPrimePrefix (by linarith : 0≤X-(s:ℝ))]
  constructor
  · rintro ⟨⟨hpr,ho,_⟩,_,h,_⟩
    exact ⟨hpr,ho,by linarith⟩
  · rintro ⟨hpr,ho,h⟩
    exact ⟨⟨hpr,ho,by linarith [(show 0≤(s:ℝ) from Nat.cast_nonneg s)]⟩,by have := hpr.pos; omega,by linarith,ho.add_even he⟩

def shiftedMass (w : Layout) (X : ℝ) (s : ℕ) : ℝ :=
  match w with
  | .window => thetaOdd (2*X-s)-thetaOdd (X-s)
  | .prefix => thetaOdd (X-s)

lemma shiftedMass_eq {w : Layout} {X : ℝ} {s : ℕ} (hX : (s:ℝ)≤X) (hs : s≤10*2^bitLength X)
    (he : Even s) : (∑ p∈inputPrimes w X, if p+s∈outputTargets w X then Real.log (p:ℝ) else 0)
      = shiftedMass w X s := by
  rw [← sum_filter]
  cases w
  · rw [prime_window_filter hX hs he,shiftedMass,thetaOdd,thetaOdd]
    have hp : oddPrimePrefix (X-(s:ℝ)) ⊆ oddPrimePrefix (2*X-(s:ℝ)) :=
      prefix_subset (by linarith) (by linarith [show 0≤(s:ℝ) from Nat.cast_nonneg s])
    exact eq_sub_iff_add_eq.mpr (Finset.sum_sdiff hp)
  · rw [prime_prefix_filter hX he]; rfl

lemma endpoint_pnt (hPNT : PrimeNumberInput) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X/2≤Y → Y≤2*X → |thetaOdd Y-Y|≤2*δ*X := by
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp (hPNT δ hδ)
  filter_upwards [eventually_ge_atTop (2*Y₀)] with X hX
  intro Y hy hY
  have hP := hY₀ Y (by linarith)
  exact hP.trans (by nlinarith only [mul_le_mul_of_nonneg_left hY hδ.le])

lemma shifted_pnt (w : Layout) (hPNT : PrimeNumberInput) : ∀ ε>0, ∀ᶠ X : ℝ in atTop,
    ∀ s : ℕ, s≤10*2^bitLength X → (s:ℝ)≤X ∧ |shiftedMass w X s-X|≤ε*X := by
  intro ε hε
  let d := min (1/20:ℝ) (ε/40)
  have hd : 0<d := lt_min (by norm_num) (by positivity)
  filter_upwards [eventually_shift_small d hd,endpoint_pnt hPNT (show 0<ε/16 by positivity),
    eventually_ge_atTop (0:ℝ)] with X hsmall hp hX
  intro s hs
  have hs' : (s:ℝ)≤10*((2^bitLength X:ℕ):ℝ) := by exact_mod_cast hs
  have h₀ : (s:ℝ)≤X/2 := by
    have h := mul_le_mul_of_nonneg_right (min_le_left (1/20:ℝ) (ε/40)) hX
    linarith [mul_le_mul_of_nonneg_left hsmall (show (0:ℝ)≤10 by norm_num)]
  have h₁ : (s:ℝ)≤(ε/4)*X := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (1/20:ℝ) (ε/40)) hX
    linarith [mul_le_mul_of_nonneg_left hsmall (show (0:ℝ)≤10 by norm_num)]
  refine ⟨by linarith,?_⟩
  have hlow := abs_le.mp (hp (X-s) (by linarith) (by linarith [(show 0≤(s:ℝ) from Nat.cast_nonneg s)]))
  have hhigh := abs_le.mp (hp (2*X-s) (by linarith) (by linarith [(show 0≤(s:ℝ) from Nat.cast_nonneg s)]))
  cases w <;> apply abs_le.mpr <;> dsimp only [shiftedMass] <;> constructor <;>
    linarith only [h₁,hlow.1,hlow.2,hhigh.1,hhigh.2,(show 0≤(s:ℝ) from Nat.cast_nonneg s),mul_nonneg hε.le hX]

lemma count_first_eq (w : Layout) (j : ℕ) (X : ℝ) :
    (∑ n∈outputTargets w X,count (inputPrimes w X) (bitLength X) j n)=
      (∑ a : Fin j→Fin (bitLength X), ∑ p∈inputPrimes w X,
        if p+sa a∈outputTargets w X then Real.log (p:ℝ) else 0)/(bitLength X:ℝ)^j := by
  let T := outputTargets w X
  let A := inputPrimes w X
  let L := bitLength X
  unfold count
  rw [← sum_div]
  apply congrArg (fun t : ℝ => t/(L:ℝ)^j)
  rw [Finset.sum_comm (s := T) (t := A),
    Finset.sum_comm (s := (univ : Finset (Fin j→Fin L))) (t := A)]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm (s := T) (t := (univ : Finset (Fin j→Fin L)))]
  refine sum_congr rfl fun a _ => ?_
  exact Finset.sum_ite_eq T (p+sa a) (fun _ => Real.log (p:ℝ))

theorem first_moment_of_pnt (w : Layout) (hPNT : PrimeNumberInput) : FirstMomentInput w := by
  intro j hj ε he
  have hj' : j≤10 := by omega
  filter_upwards [shifted_pnt w hPNT ε he,eventually_bitLength_pos,eventually_ge_atTop (0:ℝ)] with X hP hL hX
  let L := bitLength X
  let F : Finset (Fin j→Fin L) := univ
  have hB : (F.card:ℝ)=(L:ℝ)^j := by simp [F,Fintype.card_fun]
  have hn : 0<(L:ℝ)^j := pow_pos (by exact_mod_cast hL) _
  have hmem (a : Fin j→Fin L) : sa a≤10*2^L := (sa_le a).trans (Nat.mul_le_mul_right _ hj')
  have hm (a : Fin j→Fin L) := shiftedMass_eq (w := w) (hP _ (hmem a)).1 (hmem a) (sa_even a)
  have hE (a : Fin j→Fin L) : |shiftedMass w X (sa a)-X|≤ε*X := (hP _ (hmem a)).2
  rw [count_first_eq]
  simp_rw [hm]
  change |(∑ a∈F,shiftedMass w X (sa a))/(L:ℝ)^j-X|≤ε*X
  have hs : (∑ a∈F,X)=X*(L:ℝ)^j := by rw [sum_const,nsmul_eq_mul,hB,mul_comm]
  have hs' : (∑ a∈F,shiftedMass w X (sa a))/(L:ℝ)^j-X =
      (∑ a∈F,(shiftedMass w X (sa a)-X))/(L:ℝ)^j := by
    rw [sum_sub_distrib,hs,sub_div,mul_div_cancel_right₀ _ hn.ne']
  rw [hs',abs_div,abs_of_pos hn]
  apply (div_le_iff₀ hn).2
  calc
    _ ≤ ∑ a∈F, |shiftedMass w X (sa a)-X| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _∈F,ε*X := sum_le_sum (fun a _ => hE a)
    _ = _ := by rw [sum_const,nsmul_eq_mul,hB,mul_comm]

end
end Erdos10.Explicit.Signed

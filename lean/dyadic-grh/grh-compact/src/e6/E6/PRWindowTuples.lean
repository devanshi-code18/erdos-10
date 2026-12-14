import E6.SignedPNT

/-! # The exact ordered tuples and their window first moment -/

namespace Erdos10.Explicit.Signed
open Filter Finset Erdos10.Uncond
open scoped Classical Topology
noncomputable section

/-- The list retains every ordered tuple, including equal resulting shifts. -/
lemma sum_tupleShifts (k : ℕ) (X : ℝ) (f : ℕ→ℝ) :
    ((tupleShifts k X).map f).sum=∑ a : Fin k→Fin (Lx k X), f (sa a) := by
  simp only [tupleShifts,List.map_map,Finset.sum_map_toList,Function.comp_apply,sa]

lemma RPsum_tupleShifts_eq (k : ℕ) (X : ℝ) (n : ℕ) :
    RPsum (tupleShifts k X) n =
      ∑ a : Fin k→Fin (Lx k X), if (n-sa a).Prime then Real.log ((n-sa a:ℕ):ℝ) else 0 :=
  sum_tupleShifts k X _

lemma Rsum_tupleShifts_eq (k : ℕ) (X : ℝ) (n : ℕ) :
    Rsum (tupleShifts k X) n = ∑ a : Fin k→Fin (Lx k X), ArithmeticFunction.vonMangoldt (n-sa a) :=
  sum_tupleShifts k X _

lemma tupleShift_le_quarter {k : ℕ} (hk : 0<k) {X : ℝ} (hX : 4*(k:ℝ)≤X)
    (a : Fin k→Fin (Lx k X)) : (sa a:ℝ)≤X/4 := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hk4 : 0<4*(k:ℝ) := by positivity
  have hdiv : 1≤X/(4*(k:ℝ)) := (le_div_iff₀ hk4).mpr (by linarith)
  have hlog : 0≤Real.logb 2 (X/(4*(k:ℝ))) := Real.logb_nonneg (by norm_num) hdiv
  have hfl : (Lx k X:ℝ)≤Real.logb 2 (X/(4*(k:ℝ))) := Nat.floor_le hlog
  have hpow : ((2^Lx k X:ℕ):ℝ)≤X/(4*(k:ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hfl
    rwa [Real.rpow_natCast,Real.rpow_logb (by norm_num) (by norm_num) (by linarith : 0<X/(4*(k:ℝ))),
      ← Nat.cast_ofNat,← Nat.cast_pow] at h
  calc
    _ ≤ (k:ℝ)*((2^Lx k X:ℕ):ℝ) := by exact_mod_cast sa_le a
    _ ≤ (k:ℝ)*(X/(4*(k:ℝ))) := mul_le_mul_of_nonneg_left hpow hk'.le
    _ = _ := by field_simp [hk'.ne']

lemma mem_prWindow_targets {X : ℝ} (hX : 0≤X) {n : ℕ} :
    n∈targets X ↔ X<(n:ℝ) ∧ (n:ℝ)≤2*X ∧ Odd n := by
  change n∈(targetsAll X).filter Odd ↔ _
  rw [mem_filter,mem_targetsAll hX]
  tauto

/-- Exact translated first moment for a single even shift in the window. -/
lemma primeMass_at_shift_window {X : ℝ} {s : ℕ} (hX : 0≤X) (hs : (s:ℝ)≤X) (he : Even s) :
    (∑ n∈targets X, if (n-s).Prime then Real.log ((n-s:ℕ):ℝ) else 0) =
      thetaOdd (2*X-s)-thetaOdd (X-s) := by
  let V := (targets X).filter (fun n=>(n-s).Prime)
  let U := oddPrimePrefix (2*X-s) \ oddPrimePrefix (X-s)
  have ha : 0≤X-(s:ℝ) := by linarith
  have hb : 0≤2*X-(s:ℝ) := by linarith
  have hsub : oddPrimePrefix (X-s)⊆oddPrimePrefix (2*X-s) := prefix_subset ha (by linarith)
  have hm (n : ℕ) (hn : n∈targets X) : s≤n := by
    exact_mod_cast hs.trans (mem_prWindow_targets hX |>.mp hn).1.le
  have hinj : Set.InjOn (fun n : ℕ=>n-s) (↑V:Set ℕ) := by
    intro n hn m hm' he
    have hs₁ := hm n (mem_filter.mp hn).1
    have hs₂ := hm m (mem_filter.mp hm').1
    change n-s=m-s at he
    omega
  have hV : V.image (fun n : ℕ=>n-s)=U := by
    ext p
    simp only [U,mem_image,Finset.mem_sdiff,mem_oddPrimePrefix ha,mem_oddPrimePrefix hb]
    constructor
    · rintro ⟨n,hn,rfl⟩
      obtain ⟨hnt,hnp⟩ := mem_filter.mp hn
      obtain ⟨h₁,h₂,ho⟩ := (mem_prWindow_targets hX).mp hnt
      have hsn := hm n hnt
      have ho' := Nat.Odd.sub_even hsn ho he
      rw [Nat.cast_sub hsn]
      exact ⟨⟨hnp,ho',by linarith⟩,fun h=>by linarith [h.2.2]⟩
    · rintro ⟨⟨hp,ho,h₁⟩,hn⟩
      have hlo : X-(s:ℝ)<p := lt_of_not_ge (fun h=>hn ⟨hp,ho,h⟩)
      refine ⟨p+s,mem_filter.mpr ⟨(mem_prWindow_targets hX).mpr ?_,by simpa using hp⟩,by omega⟩
      push_cast
      exact ⟨by linarith,by linarith,ho.add_even he⟩
  rw [← sum_filter]
  change (∑ n∈V,Real.log ((n-s:ℕ):ℝ))=_
  rw [← sum_image (f:=fun p : ℕ=>Real.log (p:ℝ)) hinj,hV,thetaOdd,thetaOdd]
  exact eq_sub_iff_add_eq.mpr (sum_sdiff hsub)

/-- The prime-number-theorem input for the original full tuple list. -/
theorem prWindow_pntInput {k : ℕ} (hk : 0<k) (hp : PrimeNumberInput) : PNTInput k := by
  intro ε hε
  filter_upwards [endpoint_pnt hp (show 0<ε/4 by positivity),eventually_ge_atTop (4*(k:ℝ)),
    eventually_ge_atTop (0:ℝ)] with X hP hX hX₀
  simp_rw [RPsum_tupleShifts_eq]
  rw [Finset.sum_comm]
  have hmass (a : Fin k→Fin (Lx k X)) :
      (1-ε)*X≤∑ n∈targets X,if (n-sa a).Prime then Real.log ((n-sa a:ℕ):ℝ) else 0 := by
    have hs := tupleShift_le_quarter hk hX a
    have hpos : 0≤(sa a:ℝ) := by positivity
    rw [primeMass_at_shift_window hX₀ (by linarith) (sa_even a)]
    have ha := (abs_le.mp (hP (X-(sa a:ℝ)) (by linarith) (by linarith))).2
    have hb := (abs_le.mp (hP (2*X-(sa a:ℝ)) (by linarith) (by linarith))).1
    linarith only [ha,hb]
  calc
    _ = ∑ _ : Fin k→Fin (Lx k X),(1-ε)*X := by
      simp only [tupleShifts_length,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum (fun a _=>hmass a)

end
end Erdos10.Explicit.Signed

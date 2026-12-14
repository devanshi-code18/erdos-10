import E6.FixedRQShiftWindow

/-! # Exact translated tube sums and mixed Fourier modes -/

namespace Erdos10.Explicit.Signed.FixedRQ
open Finset Filter ArithmeticFunction Erdos10.Uncond
open scoped Classical Topology
noncomputable section

def oddShiftTargets (X : ℝ) (s : ℕ) : Finset ℕ := (Ioc ⌊X-(s:ℝ)⌋₊ ⌊2*X-(s:ℝ)⌋₊).filter Odd

lemma oddLambdaWindow_eq_sum {X : ℝ} (hX : 0≤X) (s : ℕ) (β : ℝ) :
    oddLambdaWindow X s β=∑ m∈oddShiftTargets X s,lambdaPhase m β := by
  let A := (Icc 1 ⌊X-(s:ℝ)⌋₊).filter Odd
  let B := (Icc 1 ⌊2*X-(s:ℝ)⌋₊).filter Odd
  have hF : ⌊X-(s:ℝ)⌋₊≤⌊2*X-(s:ℝ)⌋₊ := Nat.floor_le_floor (by linarith)
  have hab : A⊆B := by
    intro m hm
    simp only [A,B,mem_filter,mem_Icc] at hm ⊢
    exact ⟨⟨hm.1.1,hm.1.2.trans hF⟩,hm.2⟩
  have hU : B\A=oddShiftTargets X s := by
    ext m
    simp only [A,B,oddShiftTargets,Finset.mem_sdiff,mem_filter,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h₁,h₂⟩,ho⟩,hn⟩
      exact ⟨⟨lt_of_not_ge (fun hl=>hn ⟨⟨h₁,hl⟩,ho⟩),h₂⟩,ho⟩
    · rintro ⟨⟨h₁,h₂⟩,ho⟩
      exact ⟨⟨⟨by omega,h₂⟩,ho⟩,fun hn=>not_le_of_gt h₁ hn.1.2⟩
  unfold oddLambdaWindow oddLambdaPrefix
  change (∑ m∈B,lambdaPhase m β)-(∑ m∈A,lambdaPhase m β)=_
  rw [← hU]
  exact (eq_sub_iff_add_eq.mpr (sum_sdiff hab)).symm

lemma oddShiftTargets_image {X : ℝ} (hX : 0≤X) {s : ℕ} (hs : (s:ℝ)≤X) (he : Even s) :
    (oddShiftTargets X s).image (fun m=>m+s)=targets X := by
  have ha : 0≤X-(s:ℝ) := by linarith
  have hb : 0≤2*X-(s:ℝ) := by linarith
  ext n
  rw [mem_image,mem_prWindow_targets hX]
  constructor
  · rintro ⟨m,hm,rfl⟩
    obtain ⟨hm,ho⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    have h₁ := (Nat.floor_lt ha).mp hl
    have h₂ := (Nat.le_floor_iff hb).mp hu
    push_cast
    exact ⟨by linarith,by linarith,ho.add_even he⟩
  · rintro ⟨h₁,h₂,ho⟩
    have hsn : s≤n := by exact_mod_cast hs.trans h₁.le
    refine ⟨n-s,mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt ha).mpr ?_,(Nat.le_floor_iff hb).mpr ?_⟩,
        Nat.Odd.sub_even hsn ho he⟩,by omega⟩
    all_goals rw [Nat.cast_sub hsn]; linarith

lemma shift_spectrum_exact {X : ℝ} (hX : 0≤X) {s : ℕ} (hs : (s:ℝ)≤X) (he : Even s) (β : ℝ) :
    (∑ n∈targets X,(vonMangoldt (n-s):ℂ)*phase ((n:ℝ)*β)) = phase ((s:ℝ)*β)*oddLambdaWindow X s β := by
  have hi : Set.InjOn (fun m : ℕ=>m+s) (↑(oddShiftTargets X s):Set ℕ) := by
    intro m _ n _ h
    change m+s=n+s at h
    omega
  rw [← oddShiftTargets_image hX hs he,sum_image hi,oddLambdaWindow_eq_sum hX,mul_sum]
  apply sum_congr rfl
  intro m _
  simp only [lambdaPhase,Nat.add_sub_cancel,Nat.cast_add,add_mul,phase_add]
  ring

/-- The positive-frequency moment of the normalized exact `Rsum` on the odd target window. -/
def exactMode (k : ℕ) (X : ℝ) (u : Center) : ℂ :=
  ∑ n∈targets X,(fixedRNorm k X n:ℂ)*phase ((n:ℝ)*freq u)

lemma exactMode_sum {k : ℕ} (hk : 0<k) {X : ℝ} (hX : 4*(k:ℝ)≤X) (u : Center) :
    exactMode k X u=(∑ a : Fin k→Fin (Lx k X),
      phase ((sa a:ℝ)*freq u)*oddLambdaWindow X (sa a) (freq u))/(fixedTupleCount k X:ℂ) := by
  have hk₀ : (0:ℝ)≤k := Nat.cast_nonneg _
  have hX₀ : 0≤X := by linarith
  unfold exactMode fixedRNorm
  simp_rw [Complex.ofReal_div,Rsum_tupleShifts_eq,Complex.ofReal_sum,div_mul_eq_mul_div,Finset.sum_mul]
  rw [← sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro a _
  exact shift_spectrum_exact hX₀ (by linarith [tupleShift_le_quarter hk hX a]) (sa_even a) (freq u)

lemma conj_amp_eq_avg (k : ℕ) (X : ℝ) (u : Center) :
    (starRingEnd ℂ) (amp k X u)=(∑ a : Fin k→Fin (Lx k X),
      phase ((sa a:ℝ)*freq u)*(Erdos10.GRH.cq u.1:ℂ))/(fixedTupleCount k X:ℂ) := by
  have he : (starRingEnd ℂ) (star (dyadic (Lx k X) (freq u)))=dyadic (Lx k X) (freq u) := by
    change star (star (dyadic (Lx k X) (freq u)))=_
    simp
  rw [amp,map_mul,Complex.conj_ofReal,map_pow,he,fixedTupleCount_eq,Complex.ofReal_pow,Complex.ofReal_natCast,
    dyadic_pow,← sum_mul]
  ring

lemma exactMode_error_of_window {C X Q : ℝ} (hC : 0≤C) {k : ℕ} (hk : 0<k) (hX : 4*(k:ℝ)≤X)
    (hN : 0<fixedTupleCount k X) (hQ : 0≤Q) {u : Center} (hu : u∈centers Q)
    (hs : ∀ s : ℕ, (s:ℝ)≤X/4 → ‖oddLambdaWindow X s (freq u)-(Erdos10.GRH.cq u.1:ℂ)*(X:ℂ)‖≤
      C*Real.sqrt ((u.1:ℝ)*X)*(Real.log X)^2) :
    ‖exactMode k X u-(starRingEnd ℂ) (amp k X u)*(X:ℂ)‖≤C*Real.sqrt ((u.1:ℝ)*X)*(Real.log X)^2 := by
  let M := fixedTupleCount k X
  let A := (univ : Finset (Fin k→Fin (Lx k X)))
  let C₀ := C*Real.sqrt ((u.1:ℝ)*X)*(Real.log X)^2
  have hc : (A.card:ℝ)=M := by simp [A,M,fixedTupleCount_eq,Fintype.card_fun]
  rw [exactMode_sum hk hX,conj_amp_eq_avg,div_mul_eq_mul_div,Finset.sum_mul,← sub_div,← sum_sub_distrib]
  simp_rw [mul_assoc,← mul_sub]
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hN.le]
  apply (div_le_iff₀ hN).mpr
  calc
    _ ≤ ∑ a∈A,‖phase ((sa a:ℝ)*freq u)*(oddLambdaWindow X (sa a) (freq u)-(Erdos10.GRH.cq u.1:ℂ)*(X:ℂ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _∈A,C₀ := by
      apply sum_le_sum
      intro a _
      rw [norm_mul,norm_phase',one_mul]
      exact hs _ (tupleShift_le_quarter hk hX a)
    _ = C₀*M := by rw [sum_const,nsmul_eq_mul,hc,mul_comm]
    _ ≤ _ := le_of_eq (by dsimp [C₀,M]; ring)

lemma uniform_exactMode_error (hAdd : DyadicGRH.SignedAdditiveGRH) :
    ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, 0<k → ∀ δ : ℝ, 0≤δ → ∀ᶠ X : ℝ in atTop,
      ∀ u∈centers (X^((1:ℝ)/4-δ)),
        ‖exactMode k X u-(starRingEnd ℂ) (amp k X u)*(X:ℂ)‖≤
          C*X^(5/8:ℝ)*(Real.log X)^2 := by
  obtain ⟨C,hC,h⟩ := oddLambdaWindow_at_rational hAdd
  refine ⟨C,hC,?_⟩
  intro k hk δ hδ
  filter_upwards [eventually_ge_atTop (4*(k:ℝ)),eventually_ge_atTop (2:ℝ),eventually_fixedTupleCount_pos k]
    with X hX hX₂ hN u hu
  let Q : ℝ := X^((1:ℝ)/4-δ)
  have hx : 0<X := by linarith
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hdata := center_data hQ hu
  have hQ' : Q≤X^(1/4:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hq' : (u.1:ℝ)≤Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact (hdata.2.1.trans hQ').trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have h₀ := exactMode_error_of_window hC.le hk hX hN hQ hu
    (fun s hs=>h X hX₂ s hs u.1 hdata.1 hq' u.2 hdata.2.2.2.2)
  have h₁ : Real.sqrt ((u.1:ℝ)*X)≤X^(5/8:ℝ) := by
    calc
      _ ≤ Real.sqrt (X^(1/4:ℝ)*X) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hdata.2.1.trans hQ') hx.le)
      _ = (X^(1/4:ℝ)*X^(1:ℝ))^(1/2:ℝ) := by rw [Real.sqrt_eq_rpow,Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx,← Real.rpow_mul hx.le]; norm_num
  exact h₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hC.le) (sq_nonneg _))

end
end Erdos10.Explicit.Signed.FixedRQ

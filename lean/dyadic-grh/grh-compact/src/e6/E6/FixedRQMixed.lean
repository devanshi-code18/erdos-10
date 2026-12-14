import E6.FixedRQMode
import E6.FixedRQSquare

/-! # The mixed moment of the original weighted sum and Ramanujan model -/

namespace Erdos10.Explicit.Signed.FixedRQ
open Finset Filter Asymptotics
open scoped Classical Topology
noncomputable section

lemma mixed_sum_expand {k : ℕ} (hk : 0<k) {δ X : ℝ} (hX : 4*(k:ℝ)≤X) :
    (((∑ n∈targets X,fixedRNorm k X n*fixedRQNorm k δ X n):ℝ):ℂ)=
      2*∑ u∈centers (X^((1:ℝ)/4-δ)),amp k X u*exactMode k X u := by
  let C := centers (X^((1:ℝ)/4-δ))
  let A := amp k X
  have he (n : ℕ) (hn : n∈targets X) :
      ((fixedRNorm k X n*fixedRQNorm k δ X n:ℝ):ℂ)=
        2*(∑ u∈C,A u*((fixedRNorm k X n:ℂ)*phase ((n:ℝ)*freq u))) := by
    rw [Complex.ofReal_mul,model_spectrum hk hX (δ:=δ) hn]
    change (fixedRNorm k X n:ℂ)*(2*∑ u∈C,A u*phase ((n:ℝ)*freq u))=_
    rw [show ∀ x y : ℂ, x*(2*y)=2*(x*y) by intros; ring,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _=>by ring
  rw [Complex.ofReal_sum]
  calc
    _ = ∑ n∈targets X,2*(∑ u∈C,A u*((fixedRNorm k X n:ℂ)*phase ((n:ℝ)*freq u))) := sum_congr rfl he
    _ = _ := by
      rw [← mul_sum,sum_comm (s:=targets X) (t:=C)]
      congr 1
      apply sum_congr rfl
      intro u _
      rw [exactMode,mul_sum]

lemma mixed_square_main_eq (k : ℕ) (δ X : ℝ) :
    (∑ u∈centers (X^((1:ℝ)/4-δ)),amp k X u*((starRingEnd ℂ) (amp k X u)*(X:ℂ)))=
      (X:ℂ)*(fixedRQArithmetic k δ X:ℂ) := by
  rw [← sum_norm_amp_sq,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [← mul_assoc,Complex.mul_conj,Complex.sq_norm,mul_comm]

/-- The mixed window moment uses no new shifted-prime input: the rational modes
come from the two additive prefix estimates for each translated original window. -/
lemma mixed_window_error (hAdd : DyadicGRH.SignedAdditiveGRH) {k : ℕ} (hk : 0<k) {δ : ℝ} (hδ : 0≤δ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop,
      |(∑ n∈targets X,fixedRNorm k X n*fixedRQNorm k δ X n)-2*X*fixedRQArithmetic k δ X|≤
        2*C*X^(7/8:ℝ)*(Real.log X)^2 := by
  obtain ⟨C,hC,hm⟩ := uniform_exactMode_error hAdd
  refine ⟨C,hC,?_⟩
  filter_upwards [hm k hk δ hδ,eventually_ge_atTop (4*(k:ℝ)),eventually_ge_atTop (2:ℝ)] with X hm hX hx
  let Q : ℝ := X^((1:ℝ)/4-δ)
  let U := centers Q
  let A := amp k X
  let e (u : Center) := exactMode k X u-(starRingEnd ℂ) (amp k X u)*(X:ℂ)
  have hx₀ : 0<X := by linarith
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hQ' : Q≤X^(1/4:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hn : ‖∑ u∈U,A u*e u‖≤C*X^(7/8:ℝ)*(Real.log X)^2 := by
    calc
      _ ≤ ∑ u∈U,‖A u*e u‖ := norm_sum_le _ _
      _ ≤ ∑ u∈U,‖A u‖*(C*X^(5/8:ℝ)*(Real.log X)^2) := by
        apply sum_le_sum
        intro u hu
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hm u hu) (norm_nonneg _)
      _ = (∑ u∈U,‖A u‖)*(C*X^(5/8:ℝ)*(Real.log X)^2) := by rw [sum_mul]
      _ ≤ X^(1/4:ℝ)*(C*X^(5/8:ℝ)*(Real.log X)^2) :=
        mul_le_mul_of_nonneg_right ((sum_norm_amp_le k X hQ).trans hQ') (by positivity)
      _ = _ := by
        calc
          _ = C*(X^(1/4:ℝ)*X^(5/8:ℝ))*(Real.log X)^2 := by ring
          _ = _ := by rw [← Real.rpow_add hx₀]; norm_num
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,mixed_sum_expand hk hX,
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [mul_assoc (2:ℂ) (X:ℂ),← mixed_square_main_eq k δ X,← mul_sub,← sum_sub_distrib]
  simp_rw [← mul_sub]
  change ‖2*(∑ u∈U,A u*e u)‖≤_
  rw [norm_mul,Complex.norm_ofNat]
  nlinarith only [hn]

/-- The mixed moment equals the same arithmetic main term as the model square. -/
theorem rqMixed_compares (hAdd : DyadicGRH.SignedAdditiveGRH) {k : ℕ} (hk : 0<k) {δ : ℝ} (hδ : 0≤δ) :
    Tendsto (fun X : ℝ=>fixedRQM k δ X-2*fixedRQArithmetic k δ X) atTop (nhds 0) := by
  obtain ⟨C,hC,h⟩ := mixed_window_error hAdd hk hδ
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hη : 0<ε/(4*C) := by positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1/8 by norm_num)).bound hη
  filter_upwards [h,hlog,eventually_ge_atTop (2:ℝ)] with X h hL hX
  have hx : 0<X := by linarith
  have hlog₀ : 0≤Real.log X := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog₀ _),Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
    show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hL
  norm_num at hL
  have hh : 2*C*X^(7/8:ℝ)*(Real.log X)^2≤ε*X/2 := by
    calc
      _ ≤ 2*C*X^(7/8:ℝ)*(ε/(4*C)*X^(1/8:ℝ)) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = ε/2*(X^(7/8:ℝ)*X^(1/8:ℝ)) := by field_simp; ring
      _ = _ := by rw [← Real.rpow_add hx]; norm_num; ring
  let E := ∑ n∈targets X,fixedRNorm k X n*fixedRQNorm k δ X n
  let J := fixedRQArithmetic k δ X
  rw [Real.dist_eq,sub_zero]
  change |E/X-2*J|<_
  rw [show E/X-2*J=(E-2*X*J)/X by field_simp <;> ring,abs_div,abs_of_pos hx]
  exact (div_le_iff₀ hx).2 (h.trans hh |>.trans_eq (by ring : ε*X/2=(ε/2)*X)) |>.trans_lt (by linarith)

end
end Erdos10.Explicit.Signed.FixedRQ

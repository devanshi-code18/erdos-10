import E6.FixedRQGeometry

/-! # Exact model square on the odd target window -/

namespace Erdos10.Explicit.Signed.FixedRQ
open Finset Filter
open scoped Classical Topology
noncomputable section

def oddWindowSpectrum (X β : ℝ) : ℂ := ∑ n∈targets X,phase ((n:ℝ)*β)

lemma oddWindowSpectrum_zero (X : ℝ) : oddWindowSpectrum X 0=((targets X).card:ℂ) := by
  simp [oddWindowSpectrum,phase]

lemma targets_card_sub_half {X : ℝ} (hX : 2≤X) : |((targets X).card:ℝ)-X/2|≤1 := by
  let a := (X-1)/2
  let b := (2*X-1)/2
  let I := Ioc ⌊a⌋₊ ⌊b⌋₊
  have ha : 0≤a := by dsimp [a]; linarith
  have hb : 0≤b := by dsimp [b]; linarith
  have hab : a≤b := by dsimp [a,b]; linarith
  have hI : targets X=I.image (fun n=>2*n+1) := targets_eq_odd_image hX
  have hi : Set.InjOn (fun n : ℕ=>2*n+1) (↑I:Set ℕ) := by
    intro x _ y _ h
    change 2*x+1=2*y+1 at h
    omega
  have hcard : ((targets X).card:ℝ)=(⌊b⌋₊:ℝ)-(⌊a⌋₊:ℝ) := by
    rw [hI,card_image_of_injOn hi]
    change ((Ioc ⌊a⌋₊ ⌊b⌋₊).card:ℝ)=_
    rw [Nat.card_Ioc,Nat.cast_sub (Nat.floor_le_floor hab)]
  rw [hcard,abs_le]
  have ha' := Nat.floor_le ha
  have hb' := Nat.floor_le hb
  have ha'' := Nat.lt_floor_add_one a
  have hb'' := Nat.lt_floor_add_one b
  dsimp [a,b] at *
  constructor <;> linarith

lemma gram_product (C : Finset Center) (A : Center→ℂ) (n : ℕ) :
    (∑ u∈C,A u*phase ((n:ℝ)*freq u))*(starRingEnd ℂ) (∑ v∈C,A v*phase ((n:ℝ)*freq v)) =
      ∑ u∈C,∑ v∈C,A u*(starRingEnd ℂ) (A v)*phase ((n:ℝ)*(freq u-freq v)) := by
  rw [map_sum,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  rw [map_mul,show (starRingEnd ℂ) (phase ((n:ℝ)*freq v))=star (phase ((n:ℝ)*freq v)) from rfl,
    phase_star,show (n:ℝ)*(freq u-freq v)=(n:ℝ)*freq u+-((n:ℝ)*freq v) by ring,phase_add]
  ring

lemma model_square_expand {k : ℕ} (hk : 0<k) {δ X : ℝ} (hX : 4*(k:ℝ)≤X) :
    (((∑ n∈targets X,(fixedRQNorm k δ X n)^2):ℝ):ℂ)=
      4*∑ u∈centers (X^((1:ℝ)/4-δ)),∑ v∈centers (X^((1:ℝ)/4-δ)),
        amp k X u*(starRingEnd ℂ) (amp k X v)*oddWindowSpectrum X (freq u-freq v) := by
  let C := centers (X^((1:ℝ)/4-δ))
  let A := amp k X
  have hterm (n : ℕ) (hn : n∈targets X) : ((fixedRQNorm k δ X n)^2:ℝ)=
      (fixedRQNorm k δ X n)^2 := rfl
  have ht (n : ℕ) (hn : n∈targets X) : (((fixedRQNorm k δ X n)^2:ℝ):ℂ)=
      4*(∑ u∈C,∑ v∈C,A u*(starRingEnd ℂ) (A v)*phase ((n:ℝ)*(freq u-freq v))) := by
    have hm := model_spectrum hk hX (δ:=δ) hn
    have h2 : (starRingEnd ℂ) (2:ℂ)=2 := by exact map_natCast (starRingEnd ℂ) 2
    calc
      _ = (fixedRQNorm k δ X n:ℂ)*(starRingEnd ℂ) (fixedRQNorm k δ X n:ℂ) := by
        rw [Complex.conj_ofReal,Complex.ofReal_pow,pow_two]
      _ = 4*((∑ u∈C,A u*phase ((n:ℝ)*freq u))*(starRingEnd ℂ) (∑ v∈C,A v*phase ((n:ℝ)*freq v))) := by
        rw [hm,map_mul,h2]
        dsimp [A,C]
        ring
      _ = _ := by rw [gram_product]
  rw [Complex.ofReal_sum]
  calc
    _ = ∑ n∈targets X,4*(∑ u∈C,∑ v∈C,A u*(starRingEnd ℂ) (A v)*phase ((n:ℝ)*(freq u-freq v))) :=
      sum_congr rfl ht
    _ = _ := by
      rw [← mul_sum,sum_comm (s:=targets X) (t:=C)]
      congr 1
      apply sum_congr rfl
      intro u _
      rw [sum_comm (s:=targets X) (t:=C)]
      apply sum_congr rfl
      intro v _
      rw [oddWindowSpectrum,mul_sum]

lemma rqArith_nonneg (k : ℕ) (δ X : ℝ) : 0≤fixedRQArithmetic k δ X := by
  rw [← sum_norm_amp_sq]
  exact sum_nonneg fun _ _=>sq_nonneg _

lemma rqArith_le_Q (k : ℕ) (δ X : ℝ) (hX : 0≤X) : fixedRQArithmetic k δ X≤X^((1:ℝ)/4-δ) := by
  let Q : ℝ := X^((1:ℝ)/4-δ)
  have hQ : 0≤Q := by dsimp [Q]; positivity
  rw [← sum_norm_amp_sq]
  refine le_trans (sum_le_sum ?_) (sum_norm_amp_le k X hQ)
  intro u hu
  have h := (norm_amp_le k X u).trans (Erdos10.GRH.abs_cq_le u.1)
  have hφ : (1:ℝ)≤u.1.totient := by
    exact_mod_cast Nat.totient_pos.mpr (center_data hQ hu).1
  have h1 : ‖amp k X u‖≤1 := h.trans ((div_le_one (by linarith)).mpr hφ)
  nlinarith only [mul_nonneg (norm_nonneg (amp k X u)) (sub_nonneg.mpr h1)]

/-- All off-diagonal modes cost at most `4Q⁴` before dividing by the window length. -/
lemma rqSquare_geom_error {k : ℕ} (hk : 0<k) {δ X : ℝ} (hX : 4*(k:ℝ)≤X) :
    |(∑ n∈targets X,(fixedRQNorm k δ X n)^2)-4*((targets X).card:ℝ)*fixedRQArithmetic k δ X|≤
      4*(X^((1:ℝ)/4-δ))^4 := by
  let Q : ℝ := X^((1:ℝ)/4-δ)
  let C := centers Q
  let A := amp k X
  let f (u v : Center) := A u*(starRingEnd ℂ) (A v)*oddWindowSpectrum X (freq u-freq v)
  let g (u v : Center) : ℂ := if u=v then ((targets X).card:ℂ)*((‖A u‖^2:ℝ):ℂ) else 0
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hx : 2≤X := by linarith
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hD : (∑ u∈C,∑ v∈C,g u v)=((targets X).card:ℂ)*(fixedRQArithmetic k δ X:ℂ) := by
    rw [← sum_norm_amp_sq k δ X,Complex.ofReal_sum,mul_sum]
    apply sum_congr rfl
    intro u hu
    rw [sum_eq_single_of_mem u hu]
    · simp [g,A]
    · intro v _ hv
      simp [g,Ne.symm hv]
  have he (u : Center) (hu : u∈C) (v : Center) (hv : v∈C) : ‖f u v-g u v‖≤Q^2*(‖A u‖*‖A v‖) := by
    by_cases h : u=v
    · subst v
      have hh : A u*(starRingEnd ℂ) (A u)=((‖A u‖^2:ℝ):ℂ) := by
        rw [Complex.mul_conj,Complex.sq_norm]
      simp only [f,g,if_pos rfl,sub_self,oddWindowSpectrum_zero,hh,mul_comm,sub_self,norm_zero]
      positivity
    · rw [show g u v=0 by simp [g,h],sub_zero]
      dsimp [f,oddWindowSpectrum]
      rw [norm_mul,norm_mul,show ‖(starRingEnd ℂ) (A v)‖=‖A v‖ by exact norm_star _]
      calc
        _ ≤ (‖A u‖*‖A v‖)*Q^2 := mul_le_mul_of_nonneg_left (geom_centers_le hx hQ hu hv h) (by positivity)
        _ = _ := by ring
  have hE : ‖(∑ u∈C,∑ v∈C,f u v)-(∑ u∈C,∑ v∈C,g u v)‖≤Q^4 := by
    simp_rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ u∈C,‖∑ v∈C,(f u v-g u v)‖ := norm_sum_le _ _
      _ ≤ ∑ u∈C,∑ v∈C,‖f u v-g u v‖ := sum_le_sum (fun u hu=>norm_sum_le _ _)
      _ ≤ ∑ u∈C,∑ v∈C,Q^2*(‖A u‖*‖A v‖) := sum_le_sum (fun u hu=>sum_le_sum (fun v hv=>he u hu v hv))
      _ = ∑ u∈C,Q^2*(‖A u‖*(∑ v∈C,‖A v‖)) := by simp_rw [mul_sum]
      _ = Q^2*(∑ u∈C,‖A u‖)^2 := by
        rw [← mul_sum,← sum_mul]
        ring
      _ ≤ Q^4 := by
        have hh := pow_le_pow_left₀ (show 0≤∑ u∈C,‖A u‖ from sum_nonneg (fun _ _=>norm_nonneg _))
          (sum_norm_amp_le k X hQ) 2
        simpa [← pow_add] using mul_le_mul_of_nonneg_left hh (sq_nonneg Q)
  have hh := model_square_expand hk hX (δ:=δ)
  change (((∑ n∈targets X,(fixedRQNorm k δ X n)^2):ℝ):ℂ)=4*(∑ u∈C,∑ v∈C,f u v) at hh
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,hh,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_natCast]
  rw [mul_assoc (4:ℂ) ((targets X).card:ℂ),← hD,← mul_sub,norm_mul,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left hE (by norm_num)

/-- The model square equals twice the normalized arithmetic main term up to `o(1)`. -/
theorem rqSquare_compares {k : ℕ} (hk : 0<k) {δ : ℝ} (hδ : 0<δ) (hδ₄ : δ<1/4) :
    Tendsto (fun X : ℝ=>fixedRQSquare k δ X-2*fixedRQArithmetic k δ X) atTop (nhds 0) := by
  have ht : Tendsto (fun X : ℝ=>8*X^(-4*δ:ℝ)) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (show 0<4*δ by positivity)).const_mul 8
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_ge_atTop (4*(k:ℝ))] with X hX
  let Q : ℝ := X^((1:ℝ)/4-δ)
  let J := fixedRQArithmetic k δ X
  let E := ∑ n∈targets X,(fixedRQNorm k δ X n)^2
  let N : ℝ := (targets X).card
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hx : 2≤X := by linarith
  have hx₀ : 0<X := by linarith
  have hQ : 1≤Q := Real.one_le_rpow (by linarith) (by linarith)
  have hj : 0≤J := rqArith_nonneg _ _ _
  have hJ : J≤Q := rqArith_le_Q _ _ _ hx₀.le
  have hd := targets_card_sub_half hx
  have he := rqSquare_geom_error hk hX (δ:=δ)
  have hq : Q≤Q^4 := by
    have h := pow_le_pow_right₀ hQ (by decide : 1≤4)
    simpa using h
  have hz : Q^4/X=X^(-4*δ:ℝ) := by
    calc
      _ = X^(((1:ℝ)/4-δ)*4)/(X^(1:ℝ)) := by
        dsimp [Q]
        rw [Real.rpow_one,← Real.rpow_natCast,← Real.rpow_mul hx₀.le]
        norm_num
      _ = _ := by rw [← Real.rpow_sub hx₀]; congr 1; ring
  rw [Real.norm_eq_abs]
  change |E/X-2*J|≤_
  rw [show E/X-2*J=(E-2*J*X)/X by field_simp <;> ring,abs_div,abs_of_pos hx₀]
  have hdecomp : E-2*J*X=(E-4*N*J)+4*(N-X/2)*J := by ring
  have hb : |E-2*J*X|≤8*Q^4 := by
    rw [hdecomp]
    refine (abs_add_le _ _).trans ?_
    have hbase : |4*(N-X/2)*J|≤4*J := by
      rw [abs_mul,abs_mul,abs_of_nonneg hj,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤4)) hj
      norm_num at hh
      exact hh
    nlinarith only [he,hbase,hJ,hq]
  calc
    _ ≤ 8*Q^4/X := div_le_div_of_nonneg_right hb hx₀.le
    _ = _ := by rw [mul_div_assoc,hz]

end
end Erdos10.Explicit.Signed.FixedRQ

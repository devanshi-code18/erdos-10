import E6.FixedRQFourier
import E6.SignedPrimeWindow

/-! # Uniform mixed-window main coefficient at the rational centers -/

namespace Erdos10.Explicit.Signed.FixedRQ
open Finset Filter ArithmeticFunction Erdos10.Uncond
open scoped Classical Topology
noncomputable section

def lambdaPhase (m : ℕ) (β : ℝ) : ℂ := (vonMangoldt m:ℂ)*phase ((m:ℝ)*β)

def oddLambdaPrefix (Y β : ℝ) : ℂ := ∑ m∈(Icc 1 ⌊Y⌋₊).filter Odd,lambdaPhase m β

def oddLambdaWindow (X : ℝ) (s : ℕ) (β : ℝ) : ℂ := oddLambdaPrefix (2*X-s) β-oddLambdaPrefix (X-s) β

lemma norm_lambdaPhase (m : ℕ) (β : ℝ) : ‖lambdaPhase m β‖=vonMangoldt m := by
  rw [lambdaPhase,norm_mul,norm_phase',mul_one,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]

lemma oddLambdaPrefix_error (Y β : ℝ) :
    ‖oddLambdaPrefix Y β-DyadicGRH.signedPrefixLambda Y β‖≤Real.log 2+(Chebyshev.psi Y-Chebyshev.theta Y) := by
  let I := Icc 1 ⌊Y⌋₊
  let J := I.filter (fun m=>¬Odd m)
  have hsplit := Finset.sum_filter_add_sum_filter_not I Odd (fun m=>lambdaPhase m β)
  have hΛ : DyadicGRH.signedPrefixLambda Y β=∑ m∈I,lambdaPhase m β := by
    simp [DyadicGRH.signedPrefixLambda,lambdaPhase,I,phase_eq_signedPhase]
  have hE : oddLambdaPrefix Y β-DyadicGRH.signedPrefixLambda Y β = -(∑ m∈J,lambdaPhase m β) := by
    rw [hΛ,← hsplit]
    dsimp [oddLambdaPrefix,J,I]
    ring
  rw [hE,norm_neg]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_lambdaPhase]
  rw [← Finset.sum_filter_add_sum_filter_not J Nat.Prime vonMangoldt]
  apply add_le_add
  · have hP : J.filter Nat.Prime⊆{2} := by
      intro m hm
      obtain ⟨he,hp⟩ := mem_filter.mp hm
      rcases hp.eq_two_or_odd' with h|h
      · simp [h]
      · exact ((mem_filter.mp he).2 h).elim
    have hp := sum_le_sum_of_subset_of_nonneg (f := vonMangoldt) hP (fun _ _ _=>vonMangoldt_nonneg)
    rw [sum_singleton,vonMangoldt_apply_prime Nat.prime_two] at hp
    exact hp
  · rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, ← Icc_one_eq_Ioc_zero]
    exact sum_le_sum_of_subset_of_nonneg
      (fun m hm=>mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).1,(mem_filter.mp hm).2⟩)
      (fun _ _ _=>vonMangoldt_nonneg)

lemma oddLambdaPrefix_error_uniform {X Y : ℝ} (hX : 2≤X) (hY : 1≤Y) (hY' : Y≤2*X) (β : ℝ) :
    ‖oddLambdaPrefix Y β-DyadicGRH.signedPrefixLambda Y β‖≤20*Real.sqrt X*(Real.log X)^2 := by
  have hx : 0<X := by linarith
  have hl : (1/2:ℝ)≤Real.log X := by
    exact (by linarith [Real.log_two_gt_d9] : (1/2:ℝ)≤Real.log 2).trans (Real.log_le_log (by norm_num) hX)
  have hs : (1:ℝ)≤Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  have hsy : Real.sqrt Y≤2*Real.sqrt X := by
    have h := Real.sqrt_le_sqrt (show Y≤4*X by linarith)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)] at h
    exact h
  have hly : Real.log Y≤2*Real.log X := by
    have h := Real.log_le_log (show 0<Y by linarith) (show Y≤X*X by nlinarith)
    rw [Real.log_mul hx.ne' hx.ne'] at h
    linarith
  have hprod := mul_le_mul hsy hly (Real.log_nonneg hY) (show 0≤2*Real.sqrt X by positivity)
  have hlog : Real.log X≤2*(Real.log X)^2 := by
    nlinarith only [mul_nonneg (show 0≤Real.log X by linarith) (show 0≤2*Real.log X-1 by linarith)]
  have h1 := mul_le_mul_of_nonneg_left hlog (show 0≤8*Real.sqrt X by positivity)
  have h2 : Real.log 2≤4*Real.sqrt X*(Real.log X)^2 := by
    have hq : (1/2:ℝ)^2≤(Real.log X)^2 := pow_le_pow_left₀ (by norm_num) hl 2
    have h := mul_le_mul hs hq (by norm_num : (0:ℝ)≤(1/2)^2) (Real.sqrt_nonneg X)
    nlinarith only [h,Real.log_two_lt_d9]
  exact (oddLambdaPrefix_error Y β).trans (by nlinarith only [Chebyshev.psi_sub_theta_le hY,hprod,h1,h2])

lemma prefixV_zero (Y : ℝ) : DyadicGRH.signedPrefixV Y 0=(⌊Y⌋₊:ℂ) := by
  simp [DyadicGRH.signedPrefixV,DyadicGRH.signedPhase,Nat.card_Icc]

lemma norm_cq_le_one {q : ℕ} (hq : 1≤q) : ‖(Erdos10.GRH.cq q:ℂ)‖≤1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  have h : (1:ℝ)≤q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  exact (Erdos10.GRH.abs_cq_le q).trans ((div_le_one (by linarith)).mpr h)

lemma oddLambdaPrefix_at_rational (hAdd : DyadicGRH.SignedAdditiveGRH) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 2≤X → ∀ Y : ℝ, 1≤Y → Y≤2*X →
      ∀ q : ℕ, 1≤q → (q:ℝ)≤Real.sqrt X → ∀ b : ℕ, b.Coprime q →
      ‖oddLambdaPrefix Y ((b:ℝ)/q)-(Erdos10.GRH.cq q:ℂ)*(⌊Y⌋₊:ℂ)‖≤
        C*Real.sqrt ((q:ℝ)*X)*(Real.log X)^2 := by
  obtain ⟨C,hC,hAdd⟩ := hAdd
  refine ⟨C+20,by positivity,?_⟩
  intro X hX Y hY1 hY2 q hq hqX b hb
  have ha : Int.gcd (b:ℤ) q=1 := by simpa only [Int.gcd_natCast_natCast,Nat.Coprime] using hb
  have h := hAdd X hX Y (by linarith) hY2 q hq hqX (b:ℤ) ha 0 (by rw [abs_zero]; positivity)
  simp only [Int.cast_natCast,add_zero,abs_zero,zero_mul,Real.sqrt_one,mul_one,prefixV_zero] at h
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hs : Real.sqrt X≤Real.sqrt ((q:ℝ)*X) := Real.sqrt_le_sqrt (by nlinarith)
  have hs' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (show 0≤(20:ℝ) by norm_num)) (sq_nonneg (Real.log X))
  have hnp := oddLambdaPrefix_error_uniform hX hY1 hY2 ((b:ℝ)/q)
  calc
    _ ≤ ‖oddLambdaPrefix Y ((b:ℝ)/q)-DyadicGRH.signedPrefixLambda Y ((b:ℝ)/q)‖+
        ‖DyadicGRH.signedPrefixLambda Y ((b:ℝ)/q)-(Erdos10.GRH.cq q:ℂ)*(⌊Y⌋₊:ℂ)‖ := by
          generalize oddLambdaPrefix Y ((b:ℝ)/q)=u
          generalize DyadicGRH.signedPrefixLambda Y ((b:ℝ)/q)=v
          generalize (Erdos10.GRH.cq q:ℂ)*(⌊Y⌋₊:ℂ)=w
          rw [show u-w=(u-v)+(v-w) by ring]
          exact norm_add_le _ _
    _ ≤ _ := by
      have h' : ‖DyadicGRH.signedPrefixLambda Y ((b:ℝ)/q)-(Erdos10.GRH.cq q:ℂ)*(⌊Y⌋₊:ℂ)‖≤
          C*Real.sqrt ((q:ℝ)*X)*(Real.log X)^2 := by
        simpa only [Erdos10.GRH.cq,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast] using h
      linarith only [h',hnp,hs']

/-- Uniform arithmetic progression main coefficient on `(X-s,2X-s]`, with exactly
one factor of `X` and no loss from dropping the even integers. -/
theorem oddLambdaWindow_at_rational (hAdd : DyadicGRH.SignedAdditiveGRH) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 2≤X → ∀ s : ℕ, (s:ℝ)≤X/4 →
      ∀ q : ℕ, 1≤q → (q:ℝ)≤Real.sqrt X → ∀ b : ℕ, b.Coprime q →
      ‖oddLambdaWindow X s ((b:ℝ)/q)-(Erdos10.GRH.cq q:ℂ)*(X:ℂ)‖≤
        C*Real.sqrt ((q:ℝ)*X)*(Real.log X)^2 := by
  obtain ⟨C,hC,h⟩ := oddLambdaPrefix_at_rational hAdd
  refine ⟨2*C+4,by positivity,?_⟩
  intro X hX s hs q hq hqX b hb
  let Y := 2*X-(s:ℝ)
  let Z := X-(s:ℝ)
  let c := (Erdos10.GRH.cq q:ℂ)
  let β := (b:ℝ)/q
  have hs0 : 0≤(s:ℝ) := Nat.cast_nonneg _
  have hY : 1≤Y := by dsimp [Y]; linarith
  have hZ : 1≤Z := by dsimp [Z]; linarith
  have hU := h X hX Y hY (by dsimp [Y]; linarith) q hq hqX b hb
  have hL := h X hX Z hZ (by dsimp [Z]; linarith) q hq hqX b hb
  have hF : |(⌊Y⌋₊:ℝ)-(⌊Z⌋₊:ℝ)-X|≤1 := by
    have h₁ := Nat.floor_le (show 0≤Y by linarith)
    have h₂ := Nat.floor_le (show 0≤Z by linarith)
    have h₃ := Nat.lt_floor_add_one Y
    have h₄ := Nat.lt_floor_add_one Z
    rw [abs_le]
    dsimp [Y,Z] at *
    constructor <;> linarith
  have hE : ‖c*((⌊Y⌋₊:ℂ)-(⌊Z⌋₊:ℂ)-(X:ℂ))‖≤1 := by
    rw [norm_mul]
    have hh : ‖(⌊Y⌋₊:ℂ)-(⌊Z⌋₊:ℂ)-(X:ℂ)‖=|(⌊Y⌋₊:ℝ)-(⌊Z⌋₊:ℝ)-X| := by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [hh]
    simpa only [one_mul] using mul_le_mul (norm_cq_le_one hq) hF (abs_nonneg _) (zero_le_one : (0:ℝ)≤1)
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hr : 1≤Real.sqrt ((q:ℝ)*X) := Real.one_le_sqrt.mpr (by nlinarith)
  have hl : (1/2:ℝ)≤Real.log X := (by linarith [Real.log_two_gt_d9] : (1/2:ℝ)≤Real.log 2).trans
    (Real.log_le_log (by norm_num) hX)
  have hr' := mul_le_mul hr (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hl 2) (by positivity) (by positivity)
  change ‖oddLambdaPrefix Y β-oddLambdaPrefix Z β-c*(X:ℂ)‖≤_
  rw [show oddLambdaPrefix Y β-oddLambdaPrefix Z β-c*(X:ℂ)=
      (oddLambdaPrefix Y β-c*(⌊Y⌋₊:ℂ))-(oddLambdaPrefix Z β-c*(⌊Z⌋₊:ℂ))+
        c*((⌊Y⌋₊:ℂ)-(⌊Z⌋₊:ℂ)-(X:ℂ)) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) hE).trans ?_)
  change _ ≤ _
  nlinarith only [hU,hL,hr']

end
end Erdos10.Explicit.Signed.FixedRQ

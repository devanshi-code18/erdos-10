import E5.CarryFourier
import E5.CarryMoment

/-! # Tail of the exact sphere pair, by conditioning the Bernoulli moment bound -/

namespace E5.Carry

open Finset Real

/-- The scalar mass of a single exact Bernoulli weight. -/
noncomputable def sphereProb (u : ℝ) (r K : ℕ) : ℝ :=
  ((sphere r K).card:ℝ)*u^K*(1-u)^(r-K)

noncomputable def middleBad (u η : ℝ) (r t : ℕ) : ℝ :=
  if (carryRate u+η)*r < (E4.wt t:ℝ) then 1 else 0

lemma middleBad_nonneg (u η : ℝ) (r t : ℕ) : 0 ≤ middleBad u η r t := by
  unfold middleBad
  split_ifs <;> positivity

/-- The unconditioned tail is exponentially small. Conditioning on the two input spheres costs
exactly the square of their Bernoulli mass. -/
theorem pairAverage_middle_le {u η : ℝ} (hu : 0 < u) (hu₂ : u ≤ 1/2) (hη : 0 < η)
    {r K : ℕ} (hK : K ≤ r) :
    pairAverage r K (middleBad u η r) ≤ Real.exp (-2*η^2*r)/(sphereProb u r K)^2 := by
  classical
  let S := sphere r K
  let M : ℝ := S.card
  let R := u^K*(1-u)^(r-K)
  let v := carryRate u
  let lam := 4*η
  let z := Real.exp lam
  let T := (v+η)*(r:ℝ)
  have hlam : 0 ≤ lam := by dsimp [lam]; positivity
  have hz : 1 ≤ z := Real.one_le_exp hlam
  have hu₁ : 0 < 1-u := by linarith
  have hM : 0 < M := by
    dsimp only [M,S]
    rw [sphere_card]
    exact_mod_cast Nat.choose_pos hK
  have hR : 0 < R := by dsimp [R]; positivity
  have hV : 0 ≤ v ∧ v ≤ 1 := carryRate_range hu.le hu₂
  have hbnd (t : ℕ) : Real.exp (lam*T)*middleBad u η r t ≤ z^E4.wt t := by
    unfold middleBad
    have heq : z^E4.wt t = Real.exp (lam*(E4.wt t:ℝ)) := by
      dsimp only [z]
      rw [← Real.exp_nat_mul,mul_comm]
    split_ifs with h
    · rw [mul_one,heq]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hlam)
    · rw [mul_zero]; positivity
  let f (x y : ℕ) := bernWeight u r x*bernWeight u r y*z^E4.wt ((x+y)%base r)
  let V : ℝ := ∑ s ∈ S, ∑ t ∈ S, middleBad u η r ((s+t)%base r)
  have hf (s : ℕ) (hs : s ∈ S) (t : ℕ) (ht : t ∈ S) :
      (R^2 * Real.exp (lam*T))*middleBad u η r ((s+t)%base r) ≤ f s t := by
    have hsW : E4.wt s = K := (mem_filter.mp hs).2
    have htW : E4.wt t = K := (mem_filter.mp ht).2
    dsimp only [f,bernWeight]
    rw [hsW,htW]
    change (R^2 * Real.exp (lam*T))*middleBad u η r ((s+t)%base r) ≤ R*R*z^E4.wt ((s+t)%base r)
    rw [pow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbnd _) (by positivity)
  have hsum₁ : (R^2*Real.exp (lam*T))*V ≤ carryMoment u z r 0 := by
    dsimp only [V]
    simp only [Finset.mul_sum]
    calc
      _ ≤ ∑ s ∈ S, ∑ t ∈ S, f s t := sum_le_sum fun s hs => sum_le_sum fun t ht => hf s hs t ht
      _ ≤ ∑ s ∈ range (base r), ∑ t ∈ range (base r), f s t := by
        have hsub : S ⊆ range (base r) := filter_subset _ _
        have h0 (s t : ℕ) : 0 ≤ f s t := by dsimp [f,bernWeight]; positivity
        calc
          _ ≤ ∑ s ∈ S, ∑ t ∈ range (base r), f s t :=
            sum_le_sum fun s _ => sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => h0 s t)
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => sum_nonneg fun t _ => h0 s t)
      _ = _ := by unfold carryMoment; simp [f]
  have hho := E5.hoeffding_bernoulli hV.1 hV.2 lam
  have hEL : 0 < 1-v+v*Real.exp lam := E5.bern_pos hV.1 hV.2 lam
  have hmoment : carryMoment u z r 0 ≤ Real.exp ((v*lam+lam^2/8)*r) := by
    refine (carryMoment_le u z hu.le hu₂ hz r).trans ?_
    have he : 1+carryRate u*(z-1) = 1-v+v*Real.exp lam := by dsimp [v,z]; ring
    rw [he,← Real.exp_log hEL,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    simpa only [mul_comm (r:ℝ)] using mul_le_mul_of_nonneg_left hho (Nat.cast_nonneg r)
  have hVtail : R^2*V ≤ Real.exp (-2*η^2*r) := by
    have ha : R^2*V ≤ carryMoment u z r 0 / Real.exp (lam*T) := by
      apply (le_div_iff₀ (Real.exp_pos _)).2
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hsum₁
    calc
      _ ≤ _ := ha
      _ ≤ Real.exp ((v*lam+lam^2/8)*r)/Real.exp (lam*T) :=
        div_le_div_of_nonneg_right hmoment (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_sub]; congr 1; dsimp [T,lam]; ring
  have hp : 0 < sphereProb u r K := by
    change 0 < M*u^K*(1-u)^(r-K)
    rw [mul_assoc]
    exact mul_pos hM hR
  apply (le_div_iff₀ (pow_pos hp _)).2
  have hEq : pairAverage r K (middleBad u η r) * (sphereProb u r K)^2 = R^2*V := by
    change V/M^2*(M*u^K*(1-u)^(r-K))^2 = _
    rw [mul_assoc M]
    change V/M^2*(M*R)^2 = _
    field_simp [hM.ne'] <;> ring
  rw [hEq]
  exact hVtail

/-- A polynomial loss is sufficient for conditioning on two exact-weight spheres. -/
theorem pairAverage_middle_floor {u η : ℝ} (hu : 0 < u) (hu₂ : u ≤ 1/2) (hη : 0 < η) (r : ℕ) :
    pairAverage r ⌊u*(r:ℝ)⌋₊ (middleBad u η r) ≤
      4*(r+1:ℝ)^2*Real.exp (-2*η^2*r) := by
  let K := ⌊u*(r:ℝ)⌋₊
  have hK : K≤r := (floor_facts r u hu (by linarith)).2.2
  have h := pairAverage_middle_le hu hu₂ hη hK
  have hlow : (1/2:ℝ)/(r+1:ℝ) ≤ sphereProb u r K := by
    unfold sphereProb
    rw [sphere_card]
    exact sphereProb_lower_half r u hu hu₂
  have hp : 0 < (1/2:ℝ)/(r+1:ℝ) := by positivity
  refine h.trans ?_
  calc
    _ ≤ Real.exp (-2*η^2*r)/((1/2:ℝ)/(r+1:ℝ))^2 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hp _) (pow_le_pow_left₀ hp.le hlow _)
    _ = _ := by field_simp <;> ring

end E5.Carry

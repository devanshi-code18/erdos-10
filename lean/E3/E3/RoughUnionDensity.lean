import E3.RoughUnionScales

/-! # Elementary bounds on the density weight and the union-bound classes -/

namespace E3.R

open Finset Filter

noncomputable def thetaFactor (Q ℓ : ℕ) : ℝ :=
  if Q < ℓ then (1-(ℓ:ℝ)^(-(1/4:ℝ)))⁻¹ else 1

lemma thetaR_eq_prod (Q g : ℕ) : thetaR Q g = ∏ ℓ ∈ g.primeFactors, thetaFactor Q ℓ := rfl

private lemma thetaFactor_properties (Q ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    1 ≤ thetaFactor Q ℓ ∧ thetaFactor Q ℓ ≤ (1-(ℓ:ℝ)^(-(1/4:ℝ)))⁻¹ := by
  have hl : (1:ℝ) < ℓ := by exact_mod_cast (show 1 < ℓ by omega)
  have hlp : 0 < (ℓ:ℝ) := by linarith
  have h0 : 0 ≤ (ℓ:ℝ)^(-(1/4:ℝ)) := Real.rpow_nonneg hlp.le _
  have h1 : (ℓ:ℝ)^(-(1/4:ℝ)) < 1 := by
    rw [← Real.rpow_zero (ℓ:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt hl (by norm_num)
  have h : 1 ≤ (1-(ℓ:ℝ)^(-(1/4:ℝ)))⁻¹ := (one_le_inv₀ (sub_pos.mpr h1)).2 (by linarith)
  unfold thetaFactor
  split_ifs
  · exact ⟨h,le_rfl⟩
  · exact ⟨le_rfl,h⟩

lemma thetaR_one_le (Q g : ℕ) : 1 ≤ thetaR Q g := by
  rw [thetaR_eq_prod,← Finset.prod_const_one (s := g.primeFactors)]
  exact prod_le_prod₀ (fun _ _ => by norm_num) (fun ℓ hℓ =>
    (thetaFactor_properties Q ℓ (Nat.prime_of_mem_primeFactors hℓ).two_le).1)

lemma thetaR_mono {Q g h : ℕ} (hh : h ≠ 0) (hgh : g ∣ h) : thetaR Q g ≤ thetaR Q h := by
  rw [thetaR_eq_prod,thetaR_eq_prod]
  exact Finset.prod_le_prod_of_subset_of_one_le₀ (Nat.primeFactors_mono hgh hh)
    (fun p hp => zero_le_one.trans (thetaFactor_properties Q p (Nat.prime_of_mem_primeFactors hp).two_le).1)
    (fun p hp _ => (thetaFactor_properties Q p (Nat.prime_of_mem_primeFactors hp).two_le).1)

lemma thetaFactor_le_two (Q ℓ : ℕ) (hℓ : 16 ≤ ℓ) : thetaFactor Q ℓ ≤ 2 := by
  have hp : (0:ℝ) ≤ ℓ := by positivity
  have h := (thetaFactor_properties Q ℓ (by omega)).2
  refine h.trans ?_
  have hsmall : (ℓ:ℝ)^(-(1/4:ℝ)) ≤ 1/2 := by
    have h₁ : (16:ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have h₀ : (0:ℝ) < ℓ := by linarith
    rw [Real.rpow_neg hp,show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num]
    apply (inv_le_inv₀ (Real.rpow_pos_of_pos h₀ _) (by norm_num : (0:ℝ)<2)).2
    calc
      (2:ℝ) = (16:ℝ)^(1/4:ℝ) := by
        have he : (16:ℝ) = (2:ℝ)^(4:ℝ) := by rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]; norm_num
        rw [he,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),show (4:ℝ)*(1/4)=1 by norm_num,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) h₁ (by norm_num)
  have hd : 0 < 1-(ℓ:ℝ)^(-(1/4:ℝ)) := by linarith
  rw [show (2:ℝ) = (1/2:ℝ)⁻¹ by norm_num]
  exact (inv_le_inv₀ hd (by norm_num)).2 (by linarith)

/-- A finite initial group of primes is the only source of a constant loss. -/
private lemma thetaR_le_prod {B : ℕ} (hB : 16 ≤ B) (f : ℕ → ℝ)
    (hf1 : ∀ p : ℕ, p.Prime → 1 ≤ f p) (hf2 : ∀ p : ℕ, B ≤ p → 2 ≤ f p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q g : ℕ, thetaR Q g ≤ C * ∏ p ∈ g.primeFactors, f p := by
  classical
  let S := (range B).filter Nat.Prime
  let C := ∏ ℓ ∈ S, thetaFactor 0 ℓ
  have hC : 1 ≤ C := by
    rw [← prod_const_one (s := S)]
    exact prod_le_prod₀ (fun _ _ => by norm_num) fun p hp =>
      (thetaFactor_properties 0 p (mem_filter.mp hp).2.two_le).1
  refine ⟨C,zero_le_one.trans hC,fun Q g => ?_⟩
  let U := g.primeFactors.filter (fun p => p < B)
  let V := g.primeFactors.filter (fun p => ¬ p < B)
  have hU : U ⊆ S := by
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hp).2,Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
  have hsmall : ∏ p ∈ U, thetaFactor Q p ≤ C := by
    calc
      _ ≤ ∏ p ∈ U, thetaFactor 0 p := by
        apply prod_le_prod₀
        · intro p hp; exact zero_le_one.trans (thetaFactor_properties Q p
            (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le).1
        · intro p hp
          have hpp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
          have h := (thetaFactor_properties Q p hpp.two_le).2
          simpa [thetaFactor,hpp.pos] using h
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ hU
        (fun p hp => zero_le_one.trans (thetaFactor_properties 0 p (mem_filter.mp (hU hp)).2.two_le).1)
        (fun p hp _ => (thetaFactor_properties 0 p (mem_filter.mp hp).2.two_le).1)
  have hlarge : ∏ p ∈ V, thetaFactor Q p ≤ ∏ p ∈ V, f p := by
    apply prod_le_prod₀
    · intro p hp; exact zero_le_one.trans (thetaFactor_properties Q p
        (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le).1
    · intro p hp
      have hb : B ≤ p := Nat.le_of_not_gt (mem_filter.mp hp).2
      exact (thetaFactor_le_two Q p (hB.trans hb)).trans (hf2 p hb)
  have hV : ∏ p ∈ V, f p ≤ ∏ p ∈ g.primeFactors, f p :=
    Finset.prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _)
      (fun p hp => zero_le_one.trans (hf1 p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)))
      (fun p hp _ => hf1 p (Nat.prime_of_mem_primeFactors hp))
  rw [thetaR_eq_prod,← Finset.prod_filter_mul_prod_filter_not (s := g.primeFactors) (p := fun p => p < B)]
  exact mul_le_mul hsmall (hlarge.trans hV) (prod_nonneg (fun p hp => zero_le_one.trans
    (thetaFactor_properties Q p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le).1))
    (zero_le_one.trans hC)

lemma thetaR_le_two_pow : ∃ C : ℝ, 0 ≤ C ∧ ∀ Q g : ℕ,
    thetaR Q g ≤ C*(2:ℝ)^g.primeFactors.card := by
  obtain ⟨C,hC,h⟩ := thetaR_le_prod (B := 16) le_rfl (fun _ => (2:ℝ)) (fun _ _ => by norm_num) (fun _ _ => le_rfl)
  exact ⟨C,hC,fun Q g => by simpa only [Finset.prod_const] using h Q g⟩

lemma thetaR_le_rpow {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q g : ℕ, 0 < g → thetaR Q g ≤ C*(g:ℝ)^α := by
  let B := max 16 ⌈(2:ℝ)^(1/α)⌉₊
  have hB : 16 ≤ B := le_max_left _ _
  have hf1 (p : ℕ) (h : p.Prime) : 1 ≤ (p:ℝ)^α :=
    Real.one_le_rpow (by exact_mod_cast h.one_le) hα.le
  have hf2 (p : ℕ) (h : B ≤ p) : 2 ≤ (p:ℝ)^α := by
    have h' : (2:ℝ)^(1/α) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 16 _).trans h)
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h' hα.le
    rwa [← Real.rpow_mul (by norm_num : (0:ℝ)≤2),one_div,inv_mul_cancel₀ hα.ne',Real.rpow_one] at hh
  obtain ⟨C,hC,h⟩ := thetaR_le_prod hB (fun p => (p:ℝ)^α) hf1 hf2
  refine ⟨C,hC,fun Q g hg => (h Q g).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  have he (S : Finset ℕ) : (∏ p ∈ S, (p:ℝ)^α) = ((∏ p ∈ S, (p:ℝ)))^α := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q T hq ih => rw [prod_insert hq, prod_insert hq, ih, Real.mul_rpow (by positivity) (by positivity)]
  rw [he,← Nat.cast_prod]
  apply Real.rpow_le_rpow (by positivity) _ hα.le
  exact_mod_cast Nat.le_of_dvd hg (Nat.prod_primeFactors_dvd g)

/-- A small prime factor in the relative order means that `p−1` exceeds the available
prime-power exponent at that prime. -/
lemma excess_of_dvd_tR {M p ℓ : ℕ} (hM : 0 < M) (hp : p.Prime) (hp₂ : p ≠ 2)
    (hℓ : ℓ.Prime) (hld : ℓ ∣ tR M p) : ℓ ^ (M.factorization ℓ + 1) ∣ p-1 := by
  have hd := ord2_pos' hp hp₂
  have hf := hℓ.factorization_pos_of_dvd (tR_pos (M := M) hp hp₂).ne' hld
  unfold tR at hf
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_gcd hd.ne' hM.ne'] at hf
  change 0 < (ord2 p).factorization ℓ - min ((ord2 p).factorization ℓ) (M.factorization ℓ) at hf
  have hb : M.factorization ℓ+1 ≤ (ord2 p).factorization ℓ := by omega
  exact ((hℓ.pow_dvd_iff_le_factorization hd.ne').2 hb).trans (HU.ord2_dvd_sub_one hp hp₂)

open Classical in
/-- The complement of U1 falls in one of the three exceptional prime classes. -/
lemma ub_diff_u1_cases {E p : ℕ} {ε c : ℝ} (hY : 2 ≤ Ypar E) (hp : p ∈ UB E ε c \ U1set E ε c) :
    (∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≤ Ypar E ∧ ℓ ^ ((Mlcm (Ypar E)).factorization ℓ+1) ∣ p-1) ∨
      Wcap E < ((tR (Mlcm (Ypar E)) p).primeFactors.card:ℝ) ∨
      (ord2 p:ℝ) < (p:ℝ)^(1/3:ℝ) := by
  obtain ⟨hp,hpu1⟩ := mem_sdiff.mp hp
  obtain ⟨hpp,hp₂,hpz,hord,ht,hptail⟩ := ub_spec hp
  let M := Mlcm (Ypar E)
  by_contra! h
  obtain ⟨hex,hW,hordlarge⟩ := h
  have hr : ∀ ℓ ∈ (tR M p).primeFactors, Ypar E < ℓ := by
    intro ℓ hℓ
    by_contra! hly
    exact hex ℓ (Nat.prime_of_mem_primeFactors hℓ) hly
      (excess_of_dvd_tR (mlcm_pos _) hpp hp₂ (Nat.prime_of_mem_primeFactors hℓ)
        (Nat.dvd_of_mem_primeFactors hℓ))
  by_cases hl : (tR M p:ℝ) < (p:ℝ)^ε
  · exact hpu1 (mem_filter.mpr ⟨hp,ht,hl,hex,hordlarge⟩)
  · have hpr : Ypar E < p := hord.trans_le (ord2_le_prime hpp hp₂)
    have hbound : p ∈ range (⌊(E:ℝ)^c⌋₊+1) := mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpz))
    exact hptail (mem_filter.mpr ⟨hbound,hpp,hpr,le_of_not_gt hl,hr,hW⟩)

end E3.R

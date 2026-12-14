import E3.MSPJoint

/-!
# Theorem 10.31 (MS♮), piece P_c: complete-model bookkeeping

Complete means as counts on `[0, M)^K`, invariance of means under refining the modulus,
indicator identities, and the coprimality facts behind the conditioning (rough parts of
independent tests and of non-touching head tests).
-/

namespace E3

namespace MSP

open Finset Real E3.MS

/-! ## Complete means as box counts -/

lemma sum_fin_eq_box (K M : ℕ) (hM0 : 0 < M) (f : (Fin K → ℕ) → ℝ) :
    ∑ c : Fin K → Fin M, f (fun i => (c i : ℕ)) = ∑ x ∈ box K M, f x := by
  apply Finset.sum_nbij' (fun (c : Fin K → Fin M) => fun i => (c i : ℕ))
    (fun (x : Fin K → ℕ) => fun i => if h : x i < M then (⟨x i, h⟩ : Fin M) else (⟨0, hM0⟩ : Fin M))
  · intro c _
    simp only [box, Fintype.mem_piFinset, mem_range]
    intro j; exact (c j).isLt
  · intro x _; exact mem_univ _
  · intro c _
    funext i
    simp [(c i).isLt]
  · intro x hx
    simp only [box, Fintype.mem_piFinset, mem_range] at hx
    funext i
    simp [hx i]
  · intro c _; rfl

lemma sum_box_ite (K M : ℕ) (P : (Fin K → ℕ) → Prop) [DecidablePred P] :
    ∑ x ∈ box K M, (if P x then (1 : ℝ) else 0) = (((box K M).filter P).card : ℝ) :=
  sum_ite_eq_card _ _

lemma cplxMean_eq_count (K M : ℕ) (hM0 : 0 < M) (P : (Fin K → ℕ) → Prop) [DecidablePred P]
    (f : (Fin K → ℕ) → ℝ) (hf : ∀ x, f x = if P x then 1 else 0) :
    cplxMean K M f = (((box K M).filter P).card : ℝ) / (M : ℝ) ^ K := by
  unfold cplxMean
  rw [sum_fin_eq_box K M hM0, sum_congr rfl (fun x _ => hf x), sum_box_ite]

/-- **Mean invariance**: for an event depending on residues modulo `D ∣ M`. -/
lemma count_refine (K D M : ℕ) (hD : 0 < D) (hDM : D ∣ M) (hM : 0 < M) (E : (Fin K → ℕ) → Prop)
    [DecidablePred E] (hE : DepMod D E) :
    (((box K M).filter E).card : ℝ) / (M : ℝ) ^ K = (((box K D).filter E).card : ℝ) / (D : ℝ) ^ K := by
  classical
  obtain ⟨N, rfl⟩ := hDM
  have hN : 0 < N := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hM; omega)
  rw [count_fibrewise K D N hD E]
  have hfib : ∀ o ∈ box K D, (((Fintype.piFinset (fun j => prog (D * N) D (o j))).filter E).card : ℝ)
      = if E o then (N : ℝ) ^ K else 0 := by
    intro o ho
    have ho' : ∀ j, o j < D := by
      intro j; have := Fintype.mem_piFinset.1 ho j; simpa using this
    have hEo : ∀ x ∈ Fintype.piFinset (fun j => prog (D * N) D (o j)), (E x ↔ E o) := by
      intro x hx
      apply hE
      intro i
      have := ((mem_prog hD (ho' i)).1 (Fintype.mem_piFinset.1 hx i)).2
      rw [this, Nat.mod_eq_of_lt (ho' i)]
    split_ifs with h
    · rw [filter_true_of_mem (fun x hx => (hEo x hx).2 h), card_fibre K D N hD o ho']
    · rw [filter_false_of_mem (fun x hx hx' => h ((hEo x hx).1 hx'))]; simp
  push_cast
  rw [sum_congr rfl hfib, ← sum_filter, sum_const, nsmul_eq_mul]
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mul_pow]
  field_simp

/-! ## Indicators -/

lemma hitI_eq {K : ℕ} (q : ℕ) (t : ℕ → ℕ) (x : Fin K → ℕ) : hitI q t x = if hit q t x then 1 else 0 := rfl

lemma avoidI_eq {K : ℕ} (P : Finset ℕ) (t : ℕ → ℕ) (x : Fin K → ℕ) :
    avoidI P t x = if (∀ p ∈ P, ¬ hit p t x) then 1 else 0 := by
  classical
  unfold avoidI hitI
  rw [← Finset.prod_boole]
  refine prod_congr rfl (fun p _ => ?_)
  split_ifs <;> simp_all

lemma ite_mul_ite (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then (1 : ℝ) else 0) * if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-! ## Rough parts and coprimality -/

lemma roughPart_dvd (Y : ℝ) (d : ℕ) (hd : d ≠ 0) : roughPart Y d ∣ d := by
  unfold roughPart
  conv_rhs => rw [← prod_primeFactors_pow d hd]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

lemma roughPart_coprime (Y : ℝ) (d x : ℕ)
    (h : ∀ ℓ ∈ d.primeFactors.filter (fun ℓ : ℕ => Y < (ℓ : ℝ)), ¬ ℓ ∣ x) : Nat.Coprime (roughPart Y d) x := by
  unfold roughPart
  apply Nat.Coprime.prod_left
  intro ℓ hℓ
  apply Nat.Coprime.pow_left
  have hp : ℓ.Prime := Nat.prime_of_mem_primeFactors (mem_filter.1 hℓ).1
  exact (Nat.Prime.coprime_iff_not_dvd hp).2 (h ℓ hℓ)

lemma coprime_finset_lcm (a : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ i ∈ s, Nat.Coprime a (f i)) :
    Nat.Coprime a (s.lcm f) :=
  Nat.Coprime.coprime_dvd_right (Finset.lcm_dvd_prod s f) (Nat.Coprime.prod_right h)

/-- `R ≤ d / gcd(d, L)` when `R ∣ d` is coprime to `L`. -/
lemma rough_le_ratio (d L R : ℕ) (hd : d ≠ 0) (hR : R ∣ d) (hcop : Nat.Coprime R L) :
    R ≤ d / Nat.gcd d L := by
  have hg : Nat.gcd d L ∣ d := Nat.gcd_dvd_left _ _
  have hgpos : 0 < Nat.gcd d L := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hd)
  have hcg : Nat.Coprime R (Nat.gcd d L) := Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right _ _) hcop
  have hRg : R * Nat.gcd d L ∣ d := hcg.mul_dvd_of_dvd_of_dvd hR hg
  rw [Nat.le_div_iff_mul_le hgpos]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hRg

/-- `gcd(d, lcm(e, X)) ≤ gcd(R, e) · (d / R)` when `R ∣ d` is coprime to `X`. -/
lemma gcd_lcm_le (d e X R : ℕ) (hd : d ≠ 0) (hR : R ∣ d) (hRX : Nat.Coprime R X) (he : e ≠ 0) (hX : X ≠ 0) :
    Nat.gcd d (Nat.lcm e X) ≤ Nat.gcd R e * (d / R) := by
  set g := Nat.gcd d (Nat.lcm e X)
  obtain ⟨s, hs⟩ := hR
  have hR0 : R ≠ 0 := fun h => hd (by rw [hs, h, zero_mul])
  have hds : d / R = s := by rw [hs, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hR0)]
  rw [hds]
  have h1 : g ∣ R * s := hs ▸ Nat.gcd_dvd_left _ _
  have h2 : g ∣ Nat.gcd g R * s := (Nat.dvd_gcd_mul_iff_dvd_mul).2 h1
  have h3 : Nat.gcd g R ∣ Nat.gcd R e := by
    have h4 : Nat.gcd g R ∣ Nat.gcd R (Nat.lcm e X) :=
      Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    have h5 : Nat.gcd R (Nat.lcm e X) ∣ Nat.gcd R (e * X) := Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.lcm_dvd_mul e X)
    have h6 : Nat.gcd R (e * X) = Nat.gcd R e := Nat.Coprime.gcd_mul_right_cancel_right e hRX.symm
    exact h4.trans (h5.trans h6.dvd)
  have hpos : 0 < Nat.gcd R e * s := by
    apply Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hR0))
    exact Nat.pos_of_ne_zero (fun h => hd (by rw [hs, h, mul_zero]))
  exact Nat.le_of_dvd hpos (h2.trans (Nat.mul_dvd_mul_right h3 s))

end MSP

end E3

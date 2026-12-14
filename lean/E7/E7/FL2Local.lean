import E1.FixedLocalInterface
import E7.FixedLocalLower

/-!
# E7 / 8.3 conjunct 2, pieces P1–P3: the local model

* `Lz z m = (2/V)·1_{m odd, (m, P_z) = 1}` (the paper's `Λ_z`, `V = φ(P)/P`), `Rz(n) = Σ_a Lz(n − s(a))`;
* `Rz_lower`: for odd `n ≥ s(a)`, `Rz(n)/(2L^k) ≥ D_z(n mod P) − V⁻¹kT/L` (box exponents are
  equidistributed modulo `T = ord_P(2)`);
* `count_odd_upper`: `#{n ∈ (X,2X] odd, n mod P ∈ S} ≤ |S|(X/(2P) + 1)`.
-/

open Finset Filter Real

namespace E7.FL2

open Erdos10.Variance

/-- the cutoff head `Q_z` (odd primes `≤ z`) -/
abbrev Qz (z : ℕ) : Finset ℕ := Erdos10.E1.oddPrimesLE z

instance factQz (z : ℕ) : Fact (∀ q ∈ Qz z, q.Prime) := ⟨fun q hq => (Erdos10.E1.oddPrimesLE_spec z q hq).1⟩

lemma Qz_spec (z : ℕ) : ∀ q ∈ Qz z, q.Prime ∧ 2 < q := Erdos10.E1.oddPrimesLE_spec z

lemma Pz_odd (z : ℕ) : Odd (PP (Qz z)) := Erdos10.E1.prod_odd_of_good _ (Qz_spec z)

lemma Vz_pos (z : ℕ) : 0 < VV (Qz z) :=
  VV_pos (Qz z) (fun q hq => (ne_of_gt (Qz_spec z q hq).2))

/-- `Λ_z(m) = (2/V)·1_{m odd, (m, P_z) = 1}` -/
noncomputable def Lz (z m : ℕ) : ℝ :=
  if Odd m ∧ IsUnit ((m : ZMod (PP (Qz z)))) then 2 / VV (Qz z) else 0

lemma Lz_nonneg (z m : ℕ) : 0 ≤ Lz z m := by
  unfold Lz; split_ifs
  · exact div_nonneg (by norm_num) (Vz_pos z).le
  · exact le_refl _

lemma Lz_le (z m : ℕ) : Lz z m ≤ 2 / VV (Qz z) := by
  unfold Lz; split_ifs
  · exact le_refl _
  · exact div_nonneg (by norm_num) (Vz_pos z).le

/-- `R_z(n) = Σ_a Λ_z(n − s(a))` over the box `a ∈ [0, L)^k` (exponents `a_i + 1`) -/
noncomputable def Rz (k z L n : ℕ) : ℝ := ∑ a : Fin k → Fin L, Lz z (n - Erdos10.E1.fixedShift k L a)

lemma fixedShift_even (k L : ℕ) (a : Fin k → Fin L) : Even (Erdos10.E1.fixedShift k L a) := by
  unfold Erdos10.E1.fixedShift
  apply Finset.even_sum
  intro i _
  rw [pow_succ]; exact even_two.mul_left _

/-- the residue vector `c(a)_i = (a_i + 1) mod T` -/
def cvec (k L T : ℕ) (hT : 0 < T) (a : Fin k → Fin L) : Fin k → Fin T :=
  fun i => ⟨((a i : ℕ) + 1) % T, Nat.mod_lt _ hT⟩

lemma card_class_ge_nat (L T t : ℕ) (hT : 0 < T) (ht : t < T) :
    L / T ≤ ((range L).filter (fun x => (x + 1) % T = t)).card := by
  have : (range (L / T)).card ≤ ((range L).filter (fun x => (x + 1) % T = t)).card := by
    apply card_le_card_of_injOn (fun j => j * T + (t + T - 1) % T)
    · intro j hj
      rw [mem_coe, mem_range] at hj
      rw [mem_coe, mem_filter, mem_range]
      have h1' : (t + T - 1) % T < T := Nat.mod_lt _ hT
      refine ⟨?_, ?_⟩
      · have : (j + 1) * T ≤ L := by
          calc (j + 1) * T ≤ L / T * T := Nat.mul_le_mul_right _ hj
            _ ≤ L := Nat.div_mul_le_self L T
        nlinarith
      · have h1 : (t + T - 1) % T + 1 ≡ t + T - 1 + 1 [MOD T] := (Nat.mod_modEq _ _).add_right 1
        have h2 : t + T - 1 + 1 = t + T := by omega
        rw [h2] at h1
        have h3 : j * T + (t + T - 1) % T + 1 ≡ t [MOD T] := by
          have := (h1.trans Nat.add_modEq_right).add_left (j * T)
          rw [← add_assoc] at this
          refine this.trans ?_
          simp [Nat.ModEq, Nat.mul_add_mod_self_right]
        rw [Nat.ModEq, Nat.mod_eq_of_lt ht] at h3
        exact h3
    · intro j₁ _ j₂ _ h
      simp only at h
      have h1 : (t + T - 1) % T < T := Nat.mod_lt _ hT
      have e1 : (j₁ * T + (t + T - 1) % T) / T = j₁ := by
        rw [add_comm, Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt h1, zero_add]
      have e2 : (j₂ * T + (t + T - 1) % T) / T = j₂ := by
        rw [add_comm, Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt h1, zero_add]
      rw [← e1, ← e2, h]
  simpa using this

lemma card_fin_filter (L : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (univ.filter (fun x : Fin L => p x)).card = ((range L).filter p).card := by
  apply card_bij (fun (x : Fin L) _ => (x : ℕ))
  · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx; simp [hx, x.isLt]
  · intro x _ y _ h; exact Fin.ext h
  · intro y hy; simp only [mem_filter, mem_range] at hy
    exact ⟨⟨y, hy.1⟩, by simp [hy.2], rfl⟩

lemma card_class_ge (L T t : ℕ) (hT : 0 < T) (ht : t < T) :
    L / T ≤ (univ.filter (fun x : Fin L => ((x : ℕ) + 1) % T = t)).card := by
  rw [card_fin_filter L (fun x => (x + 1) % T = t)]
  exact card_class_ge_nat L T t hT ht

lemma ordTz_pos (z : ℕ) : 0 < ordTwo (PP (Qz z)) := E7.FixedLocal.ordTwo_pos _ (Pz_odd z)

lemma cast_shift (k L z : ℕ) (a : Fin k → Fin L) :
    ((Erdos10.E1.fixedShift k L a : ℕ) : ZMod (PP (Qz z))) =
      shift (PP (Qz z)) (cvec k L (ordTwo (PP (Qz z))) (ordTz_pos z) a) := by
  unfold Erdos10.E1.fixedShift shift cvec
  push_cast
  apply sum_congr rfl; intro i _
  exact (pow_mod_orderOf _ _).symm

/-- `R_z(n) = (2/V)·#{a : n − s(a) is a unit mod P}` for odd `n ≥ s(a)` -/
lemma Rz_eq (k z L n : ℕ) (hn : Odd n) (hs : ∀ a, Erdos10.E1.fixedShift k L a ≤ n) :
    Rz k z L n = 2 / VV (Qz z) * ((univ.filter (fun a : Fin k → Fin L =>
      IsUnit ((n : ZMod (PP (Qz z))) - shift (PP (Qz z)) (cvec k L (ordTwo (PP (Qz z))) (ordTz_pos z) a)))).card : ℝ) := by
  unfold Rz
  rw [card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
  apply sum_congr rfl; intro a _
  unfold Lz
  have hodd : Odd (n - Erdos10.E1.fixedShift k L a) := Nat.Odd.sub_even (hs a) hn (fixedShift_even k L a)
  have hcast : ((n - Erdos10.E1.fixedShift k L a : ℕ) : ZMod (PP (Qz z))) =
      (n : ZMod (PP (Qz z))) - shift (PP (Qz z)) (cvec k L (ordTwo (PP (Qz z))) (ordTz_pos z) a) := by
    rw [Nat.cast_sub (hs a), cast_shift]
  rw [hcast]
  simp only [hodd, true_and]
  split_ifs <;> simp

/-- **box equidistribution (lower bound)** -/
theorem Rz_lower (k z L n : ℕ) (hk : 1 ≤ k) (hL : 0 < L) (hn : Odd n)
    (hs : ∀ a, Erdos10.E1.fixedShift k L a ≤ n) :
    Dens (Qz z) k (ordTwo (PP (Qz z))) (n : ZMod (PP (Qz z))) -
        (VV (Qz z))⁻¹ * (k * ordTwo (PP (Qz z)) / L) ≤ Rz k z L n / (2 * (L : ℝ) ^ k) := by
  set P := PP (Qz z)
  set T := ordTwo P
  have hT : 0 < T := ordTz_pos z
  have hV := Vz_pos z
  set good : (Fin k → Fin T) → Prop := fun c => IsUnit ((n : ZMod P) - shift P c)
  set G := (univ : Finset (Fin k → Fin T)).filter good
  -- count of good box points
  have hcount : (L / T) ^ k * G.card ≤
      ((univ : Finset (Fin k → Fin L)).filter (fun a => good (cvec k L T hT a))).card := by
    rw [card_eq_sum_card_fiberwise (f := cvec k L T hT) (t := G) (fun a ha => by
      rw [Finset.mem_coe, mem_filter] at ha; rw [Finset.mem_coe, mem_filter]; exact ⟨mem_univ _, ha.2⟩)]
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro c hc
    have hfib : ((univ : Finset (Fin k → Fin L)).filter (fun a => good (cvec k L T hT a))).filter
        (fun a => cvec k L T hT a = c) =
        Fintype.piFinset (fun i => (univ : Finset (Fin L)).filter (fun x : Fin L => ((x : ℕ) + 1) % T = (c i : ℕ))) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, h⟩ i
        have := congrFun h i
        simp only [cvec, Fin.ext_iff] at this
        exact this
      · intro h
        have hc' : cvec k L T hT a = c := funext fun i => Fin.ext (by simp only [cvec]; exact h i)
        refine ⟨?_, hc'⟩
        rw [hc']; simpa [G] using hc
    rw [hfib, Fintype.card_piFinset]
    calc (L / T) ^ k = ∏ _i : Fin k, L / T := by simp
      _ ≤ ∏ i : Fin k, ((univ : Finset (Fin L)).filter (fun x : Fin L => ((x : ℕ) + 1) % T = (c i : ℕ))).card :=
          Finset.prod_le_prod' (fun i _ => card_class_ge L T (c i) hT (c i).isLt)
  -- express everything in reals
  rw [Rz_eq k z L n hn hs]
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  have hTr : (0:ℝ) < T := by exact_mod_cast hT
  have hD : Dens (Qz z) k T (n : ZMod P) = (VV (Qz z))⁻¹ * (((T : ℝ) ^ k)⁻¹ * G.card) := rfl
  rw [hD]
  set g : ℝ := (G.card : ℝ)
  have hg0 : 0 ≤ g := Nat.cast_nonneg _
  have hgT : g ≤ (T : ℝ) ^ k := by
    have := card_filter_le (univ : Finset (Fin k → Fin T)) good
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
    show (G.card : ℝ) ≤ (T : ℝ) ^ k
    exact_mod_cast this
  have hcountR : ((L / T : ℕ) : ℝ) ^ k * g ≤
      (((univ : Finset (Fin k → Fin L)).filter (fun a => good (cvec k L T hT a))).card : ℝ) := by
    show ((L / T : ℕ) : ℝ) ^ k * (G.card : ℝ) ≤ _
    exact_mod_cast hcount
  -- ratio
  set ρ : ℝ := (T : ℝ) * ((L / T : ℕ) : ℝ) / L
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ : 1 - (T : ℝ) / L ≤ ρ := by
    have h1 : L < L / T * T + T := Nat.lt_div_mul_add hT
    have h2 : (L : ℝ) - T ≤ (L / T : ℕ) * T := by
      have : L ≤ L / T * T + T := h1.le
      have : (L : ℝ) ≤ ((L / T * T + T : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    simp only [ρ]
    rw [le_div_iff₀ hLr]
    have : (1 - (T : ℝ) / L) * L = L - T := by field_simp
    rw [this]; linarith
  have hρk : 1 - (k : ℝ) * T / L ≤ ρ ^ k := by
    by_cases hpos : 0 < 1 - (k : ℝ) * T / L
    · have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
      have hTL : (T : ℝ) / L ≤ 1 := by
        have : (k : ℝ) * T / L < 1 := by linarith
        have h2 : (T : ℝ) / L ≤ (k : ℝ) * T / L := by
          rw [mul_div_assoc]; exact le_mul_of_one_le_left (by positivity) hkr
        linarith
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((T : ℝ) / L) by linarith) k
      have h1 : (1 + -((T : ℝ) / L)) ^ k ≤ ρ ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      have : 1 + (k : ℝ) * -((T : ℝ) / L) = 1 - (k : ℝ) * T / L := by ring
      linarith
    · push_neg at hpos
      exact le_trans hpos (by positivity)
  -- main inequality
  have hmain : (VV (Qz z))⁻¹ * (((T : ℝ) ^ k)⁻¹ * g) * ρ ^ k ≤
      2 / VV (Qz z) * (((univ : Finset (Fin k → Fin L)).filter (fun a => good (cvec k L T hT a))).card : ℝ) /
        (2 * (L : ℝ) ^ k) := by
    have e : (VV (Qz z))⁻¹ * (((T : ℝ) ^ k)⁻¹ * g) * ρ ^ k =
        (VV (Qz z))⁻¹ * (((L / T : ℕ) : ℝ) ^ k * g) / (L : ℝ) ^ k := by
      simp only [ρ]; rw [div_pow, mul_pow]; field_simp
    rw [e]
    have e2 : 2 / VV (Qz z) * (((univ : Finset (Fin k → Fin L)).filter (fun a => good (cvec k L T hT a))).card : ℝ) /
        (2 * (L : ℝ) ^ k) = (VV (Qz z))⁻¹ *
          (((univ : Finset (Fin k → Fin L)).filter (fun a => good (cvec k L T hT a))).card : ℝ) / (L : ℝ) ^ k := by
      field_simp
    rw [e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hcountR (inv_nonneg.mpr hV.le)
  have hDle : (VV (Qz z))⁻¹ * (((T : ℝ) ^ k)⁻¹ * g) ≤ (VV (Qz z))⁻¹ := by
    have : ((T : ℝ) ^ k)⁻¹ * g ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hgT
    calc _ ≤ (VV (Qz z))⁻¹ * 1 := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hV.le)
      _ = _ := mul_one _
  have hD0 : 0 ≤ (VV (Qz z))⁻¹ * (((T : ℝ) ^ k)⁻¹ * g) := by positivity
  have hkTL : 0 ≤ (k : ℝ) * T / L := by positivity
  calc (VV (Qz z))⁻¹ * (((T : ℝ) ^ k)⁻¹ * g) - (VV (Qz z))⁻¹ * (k * T / L)
      ≤ (VV (Qz z))⁻¹ * (((T : ℝ) ^ k)⁻¹ * g) * (1 - (k : ℝ) * T / L) := by
        have : (VV (Qz z))⁻¹ * (((T : ℝ) ^ k)⁻¹ * g) * ((k : ℝ) * T / L) ≤ (VV (Qz z))⁻¹ * (k * T / L) :=
          mul_le_mul_of_nonneg_right hDle hkTL
        nlinarith
    _ ≤ (VV (Qz z))⁻¹ * (((T : ℝ) ^ k)⁻¹ * g) * ρ ^ k := mul_le_mul_of_nonneg_left hρk hD0
    _ ≤ _ := hmain

end E7.FL2

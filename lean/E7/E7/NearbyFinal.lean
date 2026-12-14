import E7.NearbyParams

/-!
# E7 / Theorem 9.11 (nearby primes): the assembly

`nearby_primes`: `CongUniform K → PNT_AP → SelbergPairs → MertensIII → NearbyPrimes K`.
-/

open Finset
open E7.FL2 (PNT_AP)

namespace E7.Nearby

lemma frac_sq_mono (p p₀ K : ℝ) (hp₀ : 0 < p₀) (hp : p₀ ≤ p) (hK : 0 ≤ K) :
    p₀ ^ 2 / (p₀ + K) ≤ p ^ 2 / (p + K) := by
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  have h1 : 0 ≤ p - p₀ := by linarith
  nlinarith [mul_nonneg (mul_nonneg hp₀.le (by linarith : (0:ℝ) ≤ p)) h1, mul_nonneg hK (mul_nonneg h1 (by linarith : (0:ℝ) ≤ p + p₀))]

lemma real_chain (X z y c₂ K5 c Λ : ℝ) (hX : 0 < X) (hz : 0 < z) (hc₂ : 0 < c₂) (hy : c₂ ≤ y)
    (hK5 : 0 < K5) (hc0 : 0 < c) (hc1 : c ≤ 1) (hΛ : 0 ≤ Λ) (hcz : c * Λ ≤ z) :
    c₂ ^ 2 * c / (4 * (c₂ + K5)) * X * Λ / (1 + Λ) ≤ X * z * y ^ 2 / (4 * (y + K5 * z)) := by
  have ha : c₂ ^ 2 / (c₂ + K5 * z) ≤ y ^ 2 / (y + K5 * z) := frac_sq_mono y c₂ (K5 * z) hc₂ hy (by positivity)
  have hb : z / ((c₂ + K5) * (1 + z)) ≤ z / (c₂ + K5 * z) := by
    apply div_le_div_of_nonneg_left hz.le (by positivity)
    nlinarith [mul_pos hc₂ hz]
  have hc := frac_mono z c Λ hc0 hc1 hΛ hcz
  have hk : 0 ≤ X * c₂ ^ 2 / (4 * (c₂ + K5)) := by positivity
  calc c₂ ^ 2 * c / (4 * (c₂ + K5)) * X * Λ / (1 + Λ)
      = X * c₂ ^ 2 / (4 * (c₂ + K5)) * (c * (Λ / (1 + Λ))) := by ring
    _ ≤ X * c₂ ^ 2 / (4 * (c₂ + K5)) * (z / (1 + z)) := mul_le_mul_of_nonneg_left hc hk
    _ = X * c₂ ^ 2 / 4 * (z / ((c₂ + K5) * (1 + z))) := by
        field_simp
    _ ≤ X * c₂ ^ 2 / 4 * (z / (c₂ + K5 * z)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = X * z / 4 * (c₂ ^ 2 / (c₂ + K5 * z)) := by ring
    _ ≤ X * z / 4 * (y ^ 2 / (y + K5 * z)) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = X * z * y ^ 2 / (4 * (y + K5 * z)) := by
        have hyz : 0 < y + K5 * z := by nlinarith [mul_pos hK5 hz]
        field_simp

set_option maxHeartbeats 800000 in
/-- **Theorem 9.11** (nearby primes), modulo Theorem 9.4 (`CongUniform K`), the prime number theorem in
progressions (`PNT_AP`), Selberg's sieve for prime pairs (`SelbergPairs`) and Mertens' third theorem -/
theorem nearby_primes (K : ℕ) (hK : CongUniform K) (hP : PNT_AP) (hSel : SelbergPairs)
    (hM : E7.Scale.MertensIII) : NearbyPrimes K := by
  classical
  intro M hM1 r d hd
  obtain ⟨v, Mo, a0, t, cn, hMo, hMeq, hva0, ht, hcop, hres⟩ := residue_setup K hK M r d hM1
  set T := orderOf (2 : ZMod Mo)
  have hT : 0 < T := orderOf_two_pos Mo hMo
  obtain ⟨c₂, hc₂, X₂, hX₂⟩ := primes_AP_lower hP M (by omega) cn hcop
  obtain ⟨CS, hCS, hSelb⟩ := hSel
  obtain ⟨CW, hCW, hpair⟩ := pair_W_sum hM
  obtain ⟨H₁, hH₁⟩ := shift_params d T v t hd hT
  set c7 : ℝ := 1 / ((16 * T : ℝ) ^ d * d.factorial)
  have hc7 : 0 < c7 := by positivity
  set K5 : ℝ := 96 * d * T * CS * CW
  have hK5 : 0 < K5 := by positivity
  set c7' := min c7 1
  have hc7' : 0 < c7' := lt_min hc7 one_pos
  refine ⟨c₂ * c7 / 4, c₂ ^ 2 * c7' / (4 * (c₂ + K5)), by positivity, by positivity, H₁,
    max X₂ (4 * H₁ + 8), ?_⟩
  intro X hX H hH h4H
  have hXX₂ : X₂ ≤ X := le_trans (le_max_left _ _) hX
  have hX8 : 4 * H₁ + 8 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hv, h4t, h4d, hsq, h256, ha2d, haℓ, hlogH, hlo1, hhiℓ⟩ := hH₁ H hH a0
  set lo := loH H
  set hi := hiH d H
  set S := shiftSet lo hi T a0 d
  set A := expSet lo hi T a0
  set P := (Ioc X (X + X / 2)).filter (fun p => p.Prime ∧ p ≡ cn [MOD M])
  set I := Icc X (2 * X)
  -- shifts
  have hSprop : ∀ s ∈ S, SumPows d s ∧ 2 ^ lo ∣ s ∧ t + s ≤ H := by
    intro s hs
    refine ⟨shift_sumPows hs, shift_dvd hs, ?_⟩
    have h1 := shift_le hs
    have h2 : 4 * d * 2 ^ hi = 4 * (d * 2 ^ hi) := by ring
    omega
  have hShalf : ∀ s ∈ S, t + s ≤ X / 2 := by
    intro s hs; have := (hSprop s hs).2.2; omega
  -- primes
  have hPprop : ∀ p ∈ P, X < p ∧ p ≤ X + X / 2 := by
    intro p hp; simp only [P, mem_filter, mem_Ioc] at hp; exact hp.1
  have hPprime : ∀ p ∈ P, p.Prime ∧ 1 ≤ p ∧ p ≤ 2 * X := by
    intro p hp; have h1 := hPprop p hp
    simp only [P, mem_filter] at hp
    exact ⟨hp.2.1, by omega, by omega⟩
  have hPcard := hX₂ X hXX₂
  -- logs
  have hXr : (8 : ℝ) ≤ X := by exact_mod_cast (show 8 ≤ X by omega)
  have hLx : 0 < Real.log X := Real.log_pos (by linarith)
  have hHr : (256 : ℝ) ≤ H := by exact_mod_cast h256
  have hLh : 0 < Real.log H := Real.log_pos (by linarith)
  have hL2x : Real.log X ≤ Real.log (2 * X) := Real.log_le_log (by linarith) (by linarith)
  -- sizes
  set a := A.card
  have hSn : S.card = a.choose d := card_shiftSet lo hi T a0 d
  have hpred := choose_pred_le a d hd ha2d
  have hlow := choose_lower a d ha2d
  set Sn : ℝ := (S.card : ℝ)
  set p : ℝ := (P.card : ℝ)
  have hSnv : Sn = (a.choose d : ℝ) := by simp only [Sn]; rw [hSn]
  have har : (0 : ℝ) < a := by have : (2 * d : ℝ) ≤ a := by exact_mod_cast ha2d
                               have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                               linarith
  -- `S_n ≥ c₇ (log H)^d`
  have hSnlow : c7 * Real.log H ^ d ≤ Sn := by
    rw [hSnv]
    refine le_trans ?_ hlow
    have h1 : Real.log H / (16 * T) ≤ (a : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (Nat.log 2 H : ℝ) ≤ 8 * T * a := haℓ
      nlinarith
    have h2 : (Real.log H / (16 * T)) ^ d ≤ ((a : ℝ) / 2) ^ d := pow_le_pow_left₀ (by positivity) h1 d
    calc c7 * Real.log H ^ d = (Real.log H / (16 * T)) ^ d / d.factorial := by
          simp only [c7]; rw [div_pow]; field_simp
      _ ≤ ((a : ℝ) / 2) ^ d / d.factorial := div_le_div_of_nonneg_right h2 (by positivity)
  have hSnpos : 0 < Sn := lt_of_lt_of_le (by positivity) hSnlow
  have hppos : 0 < p := lt_of_lt_of_le (by positivity) hPcard
  -- first moment
  have hfm := first_moment X t S P hPprop hShalf
  have hA : Sn * p ≤ ∑ n ∈ I, ((S.filter (fun s => n - t - s ∈ P)).card : ℝ) := by
    simp only [Sn, p, I]; rw [← Nat.cast_sum, hfm]; push_cast; exact le_rfl
  -- second moment
  have hsm := second_moment_pairs X t S P hPprime
  have hpairb : ∀ s ∈ S, ∀ s' ∈ S.erase s, (pi2 (2 * X) (max s s' - min s s') : ℝ) ≤
      CS * (2 * X : ℕ) / Real.log (2 * X : ℕ) ^ 2 * Wf (max s s' - min s s') := by
    intro s hs s' hs'
    have hne : s' ≠ s := (mem_erase.mp hs').1
    have hs's : s' ∈ S := (mem_erase.mp hs').2
    have hD : 0 < max s s' - min s s' := by
      rcases le_total s s' with h | h
      · rw [max_eq_right h, min_eq_left h]; omega
      · rw [max_eq_left h, min_eq_right h]; omega
    have h2s : 2 ∣ s := (dvd_pow_self 2 (by omega)).trans (hSprop s hs).2.1
    have h2s' : 2 ∣ s' := (dvd_pow_self 2 (by omega)).trans (hSprop s' hs's).2.1
    have hev : Even (max s s' - min s s') := by
      rw [even_iff_two_dvd]
      rcases le_total s s' with h | h
      · rw [max_eq_right h, min_eq_left h]; exact Nat.dvd_sub h2s' h2s
      · rw [max_eq_left h, min_eq_right h]; exact Nat.dvd_sub h2s h2s'
    exact hSelb (2 * X) (by omega) _ hD hev
  have hWsum := hpair lo hi T a0 d H hd h256 (by
    have h2 : 4 * d * 2 ^ hi = 2 * (2 * d * 2 ^ hi) := by ring
    omega)
  have hW0 : ∀ s ∈ S, ∀ s' ∈ S.erase s, 0 ≤ Wf (max s s' - min s s') := by
    intro s _ s' _; unfold Wf; apply prod_nonneg; intro ℓ hℓ
    simp only [mem_filter, Nat.mem_primeFactors] at hℓ
    linarith [one_le_factor ℓ hℓ.1.1 hℓ.2]
  set G : ℝ := CS * (2 * X : ℕ) / Real.log (2 * X : ℕ) ^ 2
  have hG0 : 0 ≤ G := by positivity
  set B : ℝ := Sn * p + G * (((a.choose (d - 1) * a.choose d : ℕ) : ℝ) * (CW * (hi + Real.log H)))
  have hB : ∑ n ∈ I, ((S.filter (fun s => n - t - s ∈ P)).card : ℝ) ^ 2 ≤ B := by
    refine hsm.trans ?_
    simp only [B, Sn, p]
    apply add_le_add le_rfl
    calc ∑ s ∈ S, ∑ s' ∈ S.erase s, (pi2 (2 * X) (max s s' - min s s') : ℝ)
        ≤ ∑ s ∈ S, ∑ s' ∈ S.erase s, G * Wf (max s s' - min s s') :=
          sum_le_sum (fun s hs => sum_le_sum (fun s' hs' => hpairb s hs s' hs'))
      _ = G * ∑ s ∈ S, ∑ s' ∈ S.erase s, Wf (max s s' - min s s') := by
          rw [mul_sum]; apply sum_congr rfl; intro s _; rw [mul_sum]
      _ ≤ G * (((a.choose (d - 1) * a.choose d : ℕ) : ℝ) * (CW * (hi + Real.log H))) :=
          mul_le_mul_of_nonneg_left hWsum hG0
  -- the reduction
  have hApos : 0 < Sn * p := mul_pos hSnpos hppos
  have hred := nearby_reduction_P I S P t H lo (K + 1) d (Sn * p) B hApos (fun q hq => (hPprime q hq).1)
    ht hSprop hsq (fun n hn => by simp only [I, mem_Icc] at hn; omega) hA hB
  -- bound `B ≤ S_n p + K₅ X S_n²/log² X`
  have hpre : ((a.choose (d - 1) * a.choose d : ℕ) : ℝ) * (hi + Real.log H) ≤ 32 * d * T * Sn ^ 2 := by
    push_cast
    have h1 : (hi : ℝ) + Real.log H ≤ 16 * T * a := by
      have : (hi : ℝ) ≤ Nat.log 2 H := by exact_mod_cast hhiℓ
      have : (Nat.log 2 H : ℝ) ≤ 8 * T * a := haℓ
      linarith
    have hcd : (0 : ℝ) ≤ a.choose d := Nat.cast_nonneg _
    have hcd1 : (0 : ℝ) ≤ a.choose (d - 1) := Nat.cast_nonneg _
    have hhl : 0 ≤ (hi : ℝ) + Real.log H := by positivity
    calc (a.choose (d - 1) : ℝ) * a.choose d * (hi + Real.log H)
        ≤ (2 * d / a * a.choose d) * a.choose d * (16 * T * a) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hpred hcd) h1 hhl (by positivity)
      _ = 32 * d * T * Sn ^ 2 := by rw [hSnv]; field_simp; ring
  have hGle : G ≤ 2 * CS * X / Real.log X ^ 2 := by
    simp only [G]; push_cast
    have hl2 : 0 < Real.log (2 * X) := lt_of_lt_of_le hLx hL2x
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : Real.log X ^ 2 ≤ Real.log (2 * X) ^ 2 := pow_le_pow_left₀ hLx.le hL2x 2
    nlinarith [mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ CS * (2 * X) by positivity)]
  have hBle : B ≤ Sn * p + K5 * X * Sn ^ 2 / Real.log X ^ 2 := by
    simp only [B]
    have e1 : G * (((a.choose (d - 1) * a.choose d : ℕ) : ℝ) * (CW * (hi + Real.log H))) =
        G * CW * (((a.choose (d - 1) * a.choose d : ℕ) : ℝ) * (hi + Real.log H)) := by ring
    rw [e1]
    have : G * CW * (((a.choose (d - 1) * a.choose d : ℕ) : ℝ) * (hi + Real.log H)) ≤
        (2 * CS * X / Real.log X ^ 2) * CW * (32 * d * T * Sn ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hGle hCW.le) hpre (by positivity) (by positivity)
    have e2 : (2 * CS * X / Real.log X ^ 2) * CW * (32 * d * T * Sn ^ 2) =
        64 * d * T * CS * CW * X * Sn ^ 2 / Real.log X ^ 2 := by ring
    have e3 : 64 * d * T * CS * CW * X * Sn ^ 2 / Real.log X ^ 2 ≤ K5 * X * Sn ^ 2 / Real.log X ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simp only [K5]
      have : (0 : ℝ) ≤ d * T * CS * CW * X * Sn ^ 2 := by positivity
      nlinarith
    linarith
  -- `z = S_n/log X ≥ c₇ Λ`
  set Λ := Real.log H ^ d / Real.log X
  set z := Sn / Real.log X
  have hΛ0 : 0 ≤ Λ := by positivity
  have hz : c7 * Λ ≤ z := by
    simp only [Λ, z]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hSnlow hLx.le
  have hz0 : 0 < z := div_pos hSnpos hLx
  -- the count, through `y = p log X / X`
  have hXpos : (0 : ℝ) < X := by linarith
  set y := p * Real.log X / X
  have hy : c₂ ≤ y := by
    simp only [y]; rw [le_div_iff₀ hXpos]
    have := mul_le_mul_of_nonneg_right hPcard hLx.le
    rw [div_mul_cancel₀ _ hLx.ne'] at this; linarith
  have hSp : Sn * p = X * z * y := by simp only [z, y]; field_simp
  have hBm : Sn * p + K5 * X * Sn ^ 2 / Real.log X ^ 2 = X * z * (y + K5 * z) := by
    simp only [z, y]; field_simp; try ring
  have hcount : c₂ ^ 2 * c7' / (4 * (c₂ + K5)) * X * Λ / (1 + Λ) ≤ (Sn * p) ^ 2 / (4 * B) := by
    have hBpos : 0 < B := lt_of_lt_of_le hApos (le_add_of_nonneg_right (by positivity))
    have hch := real_chain X z y c₂ K5 c7' Λ hXpos hz0 hc₂ hy hK5 hc7' (min_le_right _ _) hΛ0
      (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hΛ0) hz)
    refine hch.trans ?_
    have hBm' : B ≤ X * z * (y + K5 * z) := hBm ▸ hBle
    have hy0 : 0 < y := lt_of_lt_of_le hc₂ hy
    rw [hSp, div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (X * z * y) ^ 2 * (4 * (y + K5 * z)) = X * z * y ^ 2 * (4 * (X * z * (y + K5 * z))) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- the per-target threshold
  have hthr : c₂ * c7 / 4 * Λ ≤ Sn * p / (2 * I.card) := by
    have hI : (I.card : ℝ) ≤ 2 * X := by
      simp only [I]; rw [Nat.card_Icc]; push_cast
      have : ((2 * X + 1 - X : ℕ) : ℝ) = X + 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; linarith
    have hIpos : (0 : ℝ) < I.card := by
      have : 0 < I.card := card_pos.mpr ⟨X, by simp only [I, mem_Icc]; omega⟩
      exact_mod_cast this
    rw [le_div_iff₀ (by positivity), hSp]
    have hy0 : 0 < y := lt_of_lt_of_le hc₂ hy
    calc c₂ * c7 / 4 * Λ * (2 * I.card) ≤ c₂ * c7 / 4 * Λ * (2 * (2 * X)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = X * (c7 * Λ) * c₂ := by ring
      _ ≤ X * z * y := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hz hXpos.le) hy hc₂.le (by positivity)
  -- transfer
  refine hcount.trans (hred.trans ?_)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  rw [mem_filter] at hn ⊢
  obtain ⟨hnI, ⟨s, hsS, hsP⟩, Q, hQc, hQp, hQsep⟩ := hn
  refine ⟨hnI, ?_, Q, le_trans hthr hQc, ?_, hQsep⟩
  · -- the residue class
    have hpP := hPprime _ hsP
    have hpc : n - t - s ≡ cn [MOD M] := by simp only [P, mem_filter] at hsP; exact hsP.2.2
    have hsm : s ≡ d * 2 ^ a0 [MOD M] := by
      rw [hMeq]; exact shift_modEq v Mo lo hi a0 d s hMo hv hva0 hsS
    have := hres (n - t - s) s hpc hsm
    rwa [show n - t - s + t + s = n by omega] at this
  · intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := hQp q hq
    exact ⟨h1, h2, h3, by rw [show K + d + 1 = K + 1 + d by ring]; exact h4⟩

end E7.Nearby

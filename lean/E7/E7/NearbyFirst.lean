import E7.NearbyShift
import E7.FL2Var2

/-!
# E7 / Theorem 9.11: primes in a fixed progression (from `PNT_AP`) and the first moment

* `ppow_count`: at most `√x · log₂ x` proper prime powers up to `x`;
* `primes_AP_lower`: `PNT_AP ⇒` for `v` coprime to `q`, `#{p ∈ (X, X + X/2] prime, p ≡ v (q)} ≥ c X/log X`
  for all large `X`;
* `first_moment`: `Σ_{n ∈ [X, 2X]} #{s ∈ 𝒮 : n − t − s ∈ P} = |𝒮| · |P|` when `P ⊆ (X, X + X/2]` and
  `t + s ≤ X/2`.
-/

open Finset Filter
open ArithmeticFunction
open E7.FL2 (PNT_AP psiAP)

namespace E7.Nearby

/-- proper prime powers up to `x` -/
theorem ppow_count (x : ℕ) :
    ((Icc 1 x).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card ≤ Nat.sqrt x * Nat.log 2 x := by
  classical
  calc ((Icc 1 x).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card
      ≤ ((Icc 1 (Nat.sqrt x) ×ˢ Icc 1 (Nat.log 2 x)).image (fun pk => pk.1 ^ pk.2)).card := by
        apply card_le_card
        intro m hm
        rw [mem_filter, mem_Icc] at hm
        obtain ⟨⟨hm1, hmx⟩, hpp, hnp⟩ := hm
        obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
        have hk2 : 2 ≤ k := by
          by_contra h
          have : k = 1 := by omega
          subst this; exact hnp (by simpa using hp)
        rw [mem_image]
        refine ⟨(p, k), ?_, rfl⟩
        rw [mem_product, mem_Icc, mem_Icc]
        have hp2 := hp.two_le
        have hsq : p * p ≤ x := by
          calc p * p = p ^ 2 := by ring
            _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk2
            _ ≤ x := hmx
        refine ⟨⟨by omega, Nat.le_sqrt.mpr hsq⟩, ⟨by omega, ?_⟩⟩
        apply Nat.le_log_of_pow_le (by norm_num)
        calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
          _ ≤ x := hmx
    _ ≤ (Icc 1 (Nat.sqrt x) ×ˢ Icc 1 (Nat.log 2 x)).card := card_image_le
    _ = Nat.sqrt x * Nat.log 2 x := by rw [card_product]; simp

/-- the `Λ`-sum over a range is at most `log(2X)` times (primes + proper prime powers) -/
theorem psi_le_count (X : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 (2 * X)) :
    ∑ m ∈ S, Λ m ≤ Real.log (2 * X) * (((S.filter Nat.Prime).card : ℝ) + Nat.sqrt (2 * X) * Nat.log 2 (2 * X)) := by
  classical
  have hlog0 : 0 ≤ Real.log (2 * X) := by
    rcases Nat.eq_zero_or_pos X with h | h
    · simp [h]
    · apply Real.log_nonneg; have : (1 : ℝ) ≤ X := by exact_mod_cast h
      linarith
  calc ∑ m ∈ S, Λ m = ∑ m ∈ S.filter IsPrimePow, Λ m := by
        rw [sum_filter]; apply sum_congr rfl; intro m _
        split_ifs with h
        · rfl
        · exact vonMangoldt_eq_zero_iff.mpr h
    _ ≤ ∑ _m ∈ S.filter IsPrimePow, Real.log (2 * X) := by
        apply sum_le_sum; intro m hm
        rw [mem_filter] at hm
        have hmS := hS hm.1; rw [mem_Icc] at hmS
        refine vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hmS.1) ?_)
        exact_mod_cast hmS.2
    _ = Real.log (2 * X) * (S.filter IsPrimePow).card := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ Real.log (2 * X) * (((S.filter Nat.Prime).card : ℝ) + Nat.sqrt (2 * X) * Nat.log 2 (2 * X)) := by
        apply mul_le_mul_of_nonneg_left _ hlog0
        have h1 : S.filter IsPrimePow ⊆ S.filter Nat.Prime ∪ (Icc 1 (2 * X)).filter (fun m => IsPrimePow m ∧ ¬ m.Prime) := by
          intro m hm
          rw [mem_filter] at hm
          rw [mem_union, mem_filter, mem_filter]
          by_cases hp : m.Prime
          · exact Or.inl ⟨hm.1, hp⟩
          · exact Or.inr ⟨hS hm.1, hm.2, hp⟩
        have h2 := (card_le_card h1).trans (card_union_le _ _)
        have h3 := ppow_count (2 * X)
        have : ((S.filter IsPrimePow).card : ℝ) ≤ (S.filter Nat.Prime).card + Nat.sqrt (2 * X) * Nat.log 2 (2 * X) := by
          exact_mod_cast h2.trans (Nat.add_le_add_left h3 _)
        exact this

lemma natLog_le (n : ℕ) (hn : 1 ≤ n) : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  have h : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have := Real.log_le_log (by positivity) h
  rw [Nat.cast_pow, Real.log_pow] at this
  push_cast at this; linarith

lemma natSqrt_le (n : ℕ) : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
  apply Real.le_sqrt_of_sq_le
  have : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  rw [sq]; exact_mod_cast this

/-- the small-term asymptotic: `√(2X) log²(2X) ≤ ε X` eventually -/
lemma small_term (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Real.sqrt (2 * X) * Real.log (2 * X) ^ 2 ≤ ε * X := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < ε / 2 by positivity)
  have ht : Tendsto (fun X : ℕ => (2 : ℝ) * X) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h, ht.eventually (eventually_ge_atTop 1)] with X hX hX1
  have hy : (0 : ℝ) ≤ 2 * X := by positivity
  rw [Real.rpow_two, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hy _), ← Real.sqrt_eq_rpow] at hX
  have hs0 : 0 ≤ Real.sqrt (2 * X) := Real.sqrt_nonneg _
  have hss : Real.sqrt (2 * X) * Real.sqrt (2 * X) = 2 * X := Real.mul_self_sqrt hy
  calc Real.sqrt (2 * X) * Real.log (2 * X) ^ 2 ≤ Real.sqrt (2 * X) * (ε / 2 * Real.sqrt (2 * X)) :=
        mul_le_mul_of_nonneg_left hX hs0
    _ = ε * X := by rw [show Real.sqrt (2 * X) * (ε / 2 * Real.sqrt (2 * X)) = ε / 2 * (Real.sqrt (2 * X) * Real.sqrt (2 * X)) by ring, hss]; ring

/-- **primes in a fixed progression**, from `PNT_AP` -/
theorem primes_AP_lower (hP : PNT_AP) (q : ℕ) (hq : 0 < q) (v : ℕ) (hv : Nat.Coprime v q) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * X / Real.log X ≤ (((Ioc X (X + X / 2)).filter (fun p => p.Prime ∧ p ≡ v [MOD q])).card : ℝ) := by
  classical
  set L : ℝ := 1 / (Nat.totient q : ℝ)
  have hL : 0 < L := by have := Nat.totient_pos.mpr hq; positivity
  have ht := hP q hq v hv
  have hev : ∀ᶠ x : ℕ in atTop, psiAP q v x / x ∈ Set.Ioo (0.9 * L) (1.1 * L) :=
    ht.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hev
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (small_term (L * Real.log 2 / 10) (by positivity))
  refine ⟨L / 20, by positivity, max (max N1 N2) 18, fun X hX => ?_⟩
  have hX1 : N1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : N2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX18 : 18 ≤ X := le_trans (le_max_right _ _) hX
  set Y := X + X / 2
  have hXr : (18 : ℝ) ≤ X := by exact_mod_cast hX18
  have hYr : (3 * X - 1 : ℝ) / 2 ≤ Y := by
    have : X ≤ 2 * (X / 2) + 1 := by omega
    have : ((X : ℕ) : ℝ) ≤ 2 * ((X / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    simp only [Y]; push_cast; linarith
  have hψY := (hN1 Y (by omega)).1
  have hψX := (hN1 X hX1).2
  have hYpos : (0 : ℝ) < Y := by linarith
  have hXpos : (0 : ℝ) < X := by linarith
  rw [lt_div_iff₀ hYpos] at hψY
  rw [div_lt_iff₀ hXpos] at hψX
  -- `ψ(Y) − ψ(X)` is the sum over `(X, Y]`
  set S := (Ioc X Y).filter (fun m => m ≡ v [MOD q])
  have hsplit : psiAP q v Y = psiAP q v X + ∑ m ∈ S, Λ m := by
    unfold psiAP
    have hU : (Icc 1 Y).filter (fun m => m ≡ v [MOD q]) =
        (Icc 1 X).filter (fun m => m ≡ v [MOD q]) ∪ S := by
      have hYX : X ≤ Y := by simp only [Y]; omega
      ext m; simp only [S, mem_filter, mem_union, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_cases hm : m ≤ X
        · exact Or.inl ⟨⟨h1, hm⟩, h3⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨h1, by omega⟩, h3⟩
        · exact ⟨⟨by omega, h2⟩, h3⟩
    rw [hU, sum_union]
    rw [disjoint_left]; intro m h1 h2
    simp only [S, mem_filter, mem_Icc, mem_Ioc] at h1 h2; omega
  have hdiff : 0.2 * L * X ≤ ∑ m ∈ S, Λ m := by nlinarith
  have hS : S ⊆ Icc 1 (2 * X) := by
    intro m hm; simp only [S, mem_filter, mem_Ioc] at hm; rw [mem_Icc]; omega
  have hpc := psi_le_count X S hS
  have hcnt : (S.filter Nat.Prime).card = ((Ioc X Y).filter (fun p => p.Prime ∧ p ≡ v [MOD q])).card := by
    congr 1; ext m; simp only [S, mem_filter]; tauto
  rw [hcnt] at hpc
  set cnt := (((Ioc X Y).filter (fun p => p.Prime ∧ p ≡ v [MOD q])).card : ℝ)
  -- the proper prime powers are negligible
  have h2X : (1 : ℕ) ≤ 2 * X := by omega
  have hlog2X : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  have hsm := hN2 X hX2
  have hsq := natSqrt_le (2 * X)
  have hlg := natLog_le (2 * X) h2X
  push_cast at hsq hlg
  have hpp : Real.log (2 * X) * (Nat.sqrt (2 * X) * Nat.log 2 (2 * X)) ≤ L / 10 * X := by
    have e1 : (Nat.sqrt (2 * X) : ℝ) * Nat.log 2 (2 * X) ≤ Real.sqrt (2 * X) * (Real.log (2 * X) / Real.log 2) :=
      mul_le_mul hsq hlg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have e2 : Real.log (2 * X) * (Real.sqrt (2 * X) * (Real.log (2 * X) / Real.log 2)) =
        Real.sqrt (2 * X) * Real.log (2 * X) ^ 2 / Real.log 2 := by ring
    calc Real.log (2 * X) * (Nat.sqrt (2 * X) * Nat.log 2 (2 * X))
        ≤ Real.log (2 * X) * (Real.sqrt (2 * X) * (Real.log (2 * X) / Real.log 2)) :=
          mul_le_mul_of_nonneg_left (by push_cast; exact e1) hlog2X.le
      _ = Real.sqrt (2 * X) * Real.log (2 * X) ^ 2 / Real.log 2 := e2
      _ ≤ (L * Real.log 2 / 10 * X) / Real.log 2 := div_le_div_of_nonneg_right hsm hl2.le
      _ = L / 10 * X := by field_simp
  have hmain : L / 10 * X ≤ Real.log (2 * X) * cnt := by
    have : Real.log (2 * X) * (cnt + Nat.sqrt (2 * X) * Nat.log 2 (2 * X)) =
        Real.log (2 * X) * cnt + Real.log (2 * X) * (Nat.sqrt (2 * X) * Nat.log 2 (2 * X)) := by ring
    push_cast at hpc this hpp
    linarith
  -- `log(2X) ≤ 2 log X`
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hl2X : Real.log (2 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
    linarith
  rw [div_le_iff₀ hlogX]
  have hc0 : 0 ≤ cnt := Nat.cast_nonneg _
  nlinarith

/-- **the first moment**: `Σ_{n ∈ [X, 2X]} #{s ∈ 𝒮 : n − t − s ∈ P} = |𝒮| |P|` -/
theorem first_moment (X t : ℕ) (S P : Finset ℕ) (hP : ∀ p ∈ P, X < p ∧ p ≤ X + X / 2)
    (hS : ∀ s ∈ S, t + s ≤ X / 2) :
    ∑ n ∈ Icc X (2 * X), (S.filter (fun s => n - t - s ∈ P)).card = S.card * P.card := by
  classical
  simp_rw [card_filter]
  rw [sum_comm]
  rw [show S.card * P.card = ∑ _s ∈ S, P.card by rw [sum_const, smul_eq_mul]]
  apply sum_congr rfl; intro s hs
  rw [← card_filter]
  have hts := hS s hs
  apply card_nbij' (fun n => n - t - s) (fun p => p + t + s)
  · intro n hn; rw [mem_coe, mem_filter] at hn; exact hn.2
  · intro p hp
    rw [mem_coe] at hp
    obtain ⟨hp1, hp2⟩ := hP p hp
    beta_reduce
    rw [mem_coe, mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [show p + t + s - t - s = p by omega]; exact hp
  · intro n hn
    rw [mem_coe, mem_filter, mem_Icc] at hn
    obtain ⟨hp1, hp2⟩ := hP _ hn.2
    simp only; omega
  · intro p hp; simp only; omega

open Classical in
/-- the reduction with the prime set `P` (a progression in a range) in place of all primes -/
theorem nearby_reduction_P (I S P : Finset ℕ) (t H e j₀ d : ℕ) (A B : ℝ) (hA : 0 < A)
    (hPp : ∀ p ∈ P, p.Prime)
    (ht : SumPows j₀ t) (hS : ∀ s ∈ S, SumPows d s ∧ 2 ^ e ∣ s ∧ t + s ≤ H) (he : Real.sqrt H ≤ 2 ^ e)
    (hI : ∀ n ∈ I, H ≤ n)
    (h1 : A ≤ ∑ n ∈ I, ((S.filter (fun s => n - t - s ∈ P)).card : ℝ))
    (h2 : ∑ n ∈ I, ((S.filter (fun s => n - t - s ∈ P)).card : ℝ) ^ 2 ≤ B) :
    A ^ 2 / (4 * B) ≤ ((I.filter (fun n => (∃ s ∈ S, n - t - s ∈ P) ∧ ∃ Q : Finset ℕ, A / (2 * I.card) ≤ Q.card ∧
      (∀ p ∈ Q, p.Prime ∧ n - H ≤ p ∧ p ≤ n ∧ SumPows (j₀ + d) (n - p)) ∧
      (∀ p ∈ Q, ∀ p' ∈ Q, p ≠ p' → Real.sqrt H ≤ |(p : ℝ) - p'|))).card : ℝ) := by
  set R : ℕ → ℝ := fun n => ((S.filter (fun s => n - t - s ∈ P)).card : ℝ)
  have hR0 : ∀ n ∈ I, 0 ≤ R n := fun n _ => Nat.cast_nonneg _
  have hml := many_large I R hR0 A B hA h1 h2
  refine hml.trans ?_
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  rw [mem_filter] at hn ⊢
  refine ⟨hn.1, ?_, ?_⟩
  · -- `R(n) > 0`
    have hpos : 0 < A / (2 * I.card) := by
      have : 0 < I.card := card_pos.mpr ⟨n, hn.1⟩
      positivity
    have : 0 < (S.filter (fun s => n - t - s ∈ P)).card := by
      have h := lt_of_lt_of_le hpos hn.2
      simp only [R] at h
      exact_mod_cast h
    obtain ⟨s, hs⟩ := card_pos.mp this
    rw [mem_filter] at hs
    exact ⟨s, hs.1, hs.2⟩
  set Sn := S.filter (fun s => n - t - s ∈ P)
  refine ⟨Sn.image (fun s => n - t - s), ?_, ?_, ?_⟩
  · have hinj : Set.InjOn (fun s => n - t - s) Sn := by
      intro s hs s' hs' h
      have h1 := (hS s (mem_filter.mp (mem_coe.mp hs)).1).2.2
      have h2 := (hS s' (mem_filter.mp (mem_coe.mp hs')).1).2.2
      have hn' := hI n hn.1
      have h' : n - t - s = n - t - s' := h
      omega
    rw [card_image_of_injOn hinj]
    exact hn.2
  · intro p hp
    rw [mem_image] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    rw [mem_filter] at hs
    obtain ⟨hsS, hsp⟩ := hs
    obtain ⟨hsd, _, hts⟩ := hS s hsS
    have hn' := hI n hn.1
    refine ⟨hPp _ hsp, by omega, by omega, ?_⟩
    have : n - (n - t - s) = t + s := by omega
    rw [this]; exact ht.add hsd
  · intro p hp p' hp' hne
    rw [mem_image] at hp hp'
    obtain ⟨s, hs, rfl⟩ := hp
    obtain ⟨s', hs', rfl⟩ := hp'
    rw [mem_filter] at hs hs'
    obtain ⟨_, hdvd, hts⟩ := hS s hs.1
    obtain ⟨_, hdvd', hts'⟩ := hS s' hs'.1
    have hn' := hI n hn.1
    have hss : s ≠ s' := by rintro rfl; exact hne rfl
    have hsep := shift_sep e s s' hdvd hdvd' hss
    refine he.trans ?_
    have e1 : ((n - t - s : ℕ) : ℝ) - ((n - t - s' : ℕ) : ℝ) = (s' : ℝ) - s := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    rw [e1]
    have : ((2 ^ e : ℕ) : ℝ) ≤ |(s' : ℝ) - s| := by
      have h3 : ((Int.natAbs ((s : ℤ) - s') : ℕ) : ℝ) = |(s' : ℝ) - s| := by
        rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; rw [abs_sub_comm]
      rw [← h3]; exact_mod_cast hsep
    simpa using this

end E7.Nearby

import ErdosE0.Probs

/-!
# Two primes at once: the joint Fourier bound

* `cnt2`: the number of `h ∈ H^K` (`H ≤ (ZMod p × ZMod p')ˣ`) with `∑ h_k = (c₁, c₂)`.
* `cnt2_le`: `cnt2 / |H|^K ≤ (pp')⁻¹ ∑_{t₁,t₂} (|expSum2 H t₁ t₂| / |H|)^K`.
* `norm_expSum2_fst`: `|expSum2 H t₁ 0| / |H| = μ̂_{proj₁ H}(t₁)`.
-/

namespace Erdos10.E0

open Finset

variable {p p' : ℕ} [NeZero p] [NeZero p']

theorem card_filter_mem {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G)
    [DecidablePred (· ∈ H)] : (Finset.univ.filter (· ∈ H)).card = Nat.card H := by
  rw [show Nat.card H = Nat.card (H : Set G) from rfl, Nat.card_eq_card_toFinset]
  congr 1; ext; simp

theorem char_shift {q : ℕ} [NeZero q] {K : ℕ} (t : ZMod q) (a : Fin K → ZMod q) (c : ZMod q) :
    (ZMod.stdAddChar (t * (∑ k, a k - c)) : ℂ) =
      ZMod.stdAddChar (-(t * c)) * ∏ k, (ZMod.stdAddChar (t * a k) : ℂ) := by
  rw [← char_sum, ← AddChar.map_add_eq_mul]
  congr 1
  rw [mul_sub, Finset.mul_sum]; ring

open Classical in
/-- Joint count. -/
noncomputable def cnt2 (H : Subgroup (ZMod p × ZMod p')ˣ) (K : ℕ) (c₁ : ZMod p) (c₂ : ZMod p') : ℕ :=
  ((Fintype.piFinset fun _ : Fin K => (Finset.univ.filter (· ∈ H))).filter
    (fun h => ∑ k, ((h k : (ZMod p × ZMod p')ˣ) : ZMod p × ZMod p').1 = c₁ ∧
      ∑ k, ((h k : (ZMod p × ZMod p')ˣ) : ZMod p × ZMod p').2 = c₂)).card

set_option maxHeartbeats 1000000 in
theorem cnt2_fourier (H : Subgroup (ZMod p × ZMod p')ˣ) (K : ℕ) (c₁ : ZMod p) (c₂ : ZMod p') :
    (cnt2 H K c₁ c₂ : ℂ) = (p : ℂ)⁻¹ * (p' : ℂ)⁻¹ * ∑ t₁ : ZMod p, ∑ t₂ : ZMod p',
      ZMod.stdAddChar (-(t₁ * c₁)) * ZMod.stdAddChar (-(t₂ * c₂)) * expSum2 H t₁ t₂ ^ K := by
  classical
  unfold cnt2
  rw [Finset.card_filter, Nat.cast_sum]
  have step1 : ∀ h : Fin K → (ZMod p × ZMod p')ˣ,
      (((if ∑ k, ((h k : (ZMod p × ZMod p')ˣ) : ZMod p × ZMod p').1 = c₁ ∧
          ∑ k, ((h k : (ZMod p × ZMod p')ˣ) : ZMod p × ZMod p').2 = c₂ then 1 else 0 : ℕ)) : ℂ) =
        (p : ℂ)⁻¹ * (p' : ℂ)⁻¹ * ∑ t₁ : ZMod p, ∑ t₂ : ZMod p',
          ZMod.stdAddChar (-(t₁ * c₁)) * ZMod.stdAddChar (-(t₂ * c₂)) *
            ∏ k, (ZMod.stdAddChar (t₁ * ((h k : (ZMod p × ZMod p')ˣ) : ZMod p × ZMod p').1) *
              ZMod.stdAddChar (t₂ * ((h k : (ZMod p × ZMod p')ˣ) : ZMod p × ZMod p').2)) := by
    intro h
    set a : Fin K → ZMod p := fun k => ((h k : (ZMod p × ZMod p')ˣ) : ZMod p × ZMod p').1
    set b : Fin K → ZMod p' := fun k => ((h k : (ZMod p × ZMod p')ˣ) : ZMod p × ZMod p').2
    have e1 := indicator_eq_fourier (p := p) (∑ k, a k - c₁)
    have e2 := indicator_eq_fourier (p := p') (∑ k, b k - c₂)
    simp only [sub_eq_zero] at e1 e2
    have e3 : (((if ∑ k, a k = c₁ ∧ ∑ k, b k = c₂ then 1 else 0 : ℕ)) : ℂ) =
        (if ∑ k, a k = c₁ then (1 : ℂ) else 0) * (if ∑ k, b k = c₂ then (1 : ℂ) else 0) := by
      split_ifs <;> simp_all
    change (((if ∑ k, a k = c₁ ∧ ∑ k, b k = c₂ then 1 else 0 : ℕ)) : ℂ) = _
    rw [e3, e1, e2, mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
    rw [char_shift, char_shift, Finset.prod_mul_distrib]
    ring
  simp_rw [step1]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  unfold expSum2
  conv_rhs => rw [← Fintype.card_fin K, ← Finset.card_univ, ← Finset.prod_const, Finset.prod_univ_sum]

theorem norm_expSum2_le (H : Subgroup (ZMod p × ZMod p')ˣ) (t₁ : ZMod p) (t₂ : ZMod p') :
    ‖expSum2 H t₁ t₂‖ ≤ Nat.card H := by
  classical
  unfold expSum2
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one, Finset.sum_const,
    nsmul_eq_mul]
  rw [card_filter_mem]

theorem expSum2_zero (H : Subgroup (ZMod p × ZMod p')ˣ) : expSum2 H 0 0 = Nat.card H := by
  classical
  unfold expSum2
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, Finset.sum_const, nsmul_eq_mul]
  rw [card_filter_mem]

/-- `cnt2 / |H|^K ≤ (pp')⁻¹ ∑_{t₁,t₂} (|expSum2 H t₁ t₂| / |H|)^K`. -/
theorem cnt2_le (H : Subgroup (ZMod p × ZMod p')ˣ) (K : ℕ) (c₁ : ZMod p) (c₂ : ZMod p') :
    (cnt2 H K c₁ c₂ : ℝ) / (Nat.card H : ℝ) ^ K ≤
      (1 / p) * (1 / p') * ∑ t₁ : ZMod p, ∑ t₂ : ZMod p',
        (‖expSum2 H t₁ t₂‖ / Nat.card H) ^ K := by
  have hd : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have hF := cnt2_fourier H K c₁ c₂
  have hnorm : (cnt2 H K c₁ c₂ : ℝ) = ‖(cnt2 H K c₁ c₂ : ℂ)‖ := by rw [Complex.norm_natCast]
  have hRHS : (1 / (p : ℝ)) * (1 / p') * ∑ t₁ : ZMod p, ∑ t₂ : ZMod p',
      (‖expSum2 H t₁ t₂‖ / Nat.card H) ^ K =
      ((p : ℝ)⁻¹ * (p' : ℝ)⁻¹ * ∑ t₁ : ZMod p, ∑ t₂ : ZMod p', ‖expSum2 H t₁ t₂‖ ^ K) /
        (Nat.card H : ℝ) ^ K := by
    simp only [div_pow, ← Finset.sum_div, one_div]
    ring
  rw [hRHS, hnorm, hF]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t₁ _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t₂ _ => ?_)
  rw [norm_mul, norm_mul, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, Circle.norm_coe,
    Circle.norm_coe, one_mul, one_mul, norm_pow]

/-- Sum over a group through a homomorphism. -/
theorem sum_hom {G M : Type*} [Group G] [Fintype G] [Group M] [Fintype M] [DecidableEq M]
    (f : G →* M) (F : M → ℂ) :
    ∑ g : G, F (f g) = (Nat.card f.ker : ℂ) * ∑ m ∈ Finset.univ.filter (· ∈ f.range), F m := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ.filter (· ∈ f.range))
    (fun g _ => by simp)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hm).2
  rw [Finset.sum_congr rfl (g := fun _ => F (f a)) (fun g hg => by rw [(Finset.mem_filter.1 hg).2]),
    Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (Finset.univ.filter (fun g => f g = f a)).card = Nat.card f.ker := by
    rw [← card_filter_mem]
    apply Finset.card_nbij' (fun g => a⁻¹ * g) (fun g => a * g)
    · intro g hg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hg ⊢
      rw [MonoidHom.mem_ker, map_mul, hg, map_inv, inv_mul_cancel]
    · intro g hg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
        MonoidHom.mem_ker] at hg ⊢
      rw [map_mul, hg, mul_one]
    · intro g _; simp
    · intro g _; simp
  rw [this]

/-- `|expSum2 H t₁ 0| / |H| = μ̂_{proj₁ H}(t₁)`. -/
theorem norm_expSum2_fst (H : Subgroup (ZMod p × ZMod p')ˣ) (t₁ : ZMod p) :
    ‖expSum2 H t₁ 0‖ / Nat.card H = muHat (proj₁ H) t₁ := by
  classical
  rw [expSum2_eq_sum]
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
  have h := sum_hom (φfst H) (fun m => ZMod.stdAddChar (t₁ * (m : ZMod p)))
  have e : Finset.univ.filter (· ∈ (φfst H).range) = Finset.univ.filter (· ∈ proj₁ H) := by
    ext; simp [range_φfst]
  rw [h, e]
  have hc := Subgroup.card_ker_mul_card_range (φfst H)
  rw [range_φfst] at hc
  unfold muHat expSum subFinset
  rw [norm_mul, Complex.norm_natCast, ← hc, Nat.cast_mul]
  have h1 : (0 : ℝ) < Nat.card (φfst H).ker := by exact_mod_cast Nat.card_pos
  have h2 : (0 : ℝ) < Nat.card (proj₁ H) := by exact_mod_cast Nat.card_pos
  field_simp

/-- `|expSum2 H 0 t₂| / |H| = μ̂_{proj₂ H}(t₂)`. -/
theorem norm_expSum2_snd (H : Subgroup (ZMod p × ZMod p')ˣ) (t₂ : ZMod p') :
    ‖expSum2 H 0 t₂‖ / Nat.card H = muHat (proj₂ H) t₂ := by
  classical
  rw [expSum2_eq_sum]
  simp only [zero_mul, AddChar.map_zero_eq_one, one_mul]
  have h := sum_hom (φsnd H) (fun m => ZMod.stdAddChar (t₂ * (m : ZMod p')))
  have e : Finset.univ.filter (· ∈ (φsnd H).range) = Finset.univ.filter (· ∈ proj₂ H) := by
    ext; simp [range_φsnd]
  rw [h, e]
  have hc := Subgroup.card_ker_mul_card_range (φsnd H)
  rw [range_φsnd] at hc
  unfold muHat expSum subFinset
  rw [norm_mul, Complex.norm_natCast, ← hc, Nat.cast_mul]
  have h1 : (0 : ℝ) < Nat.card (φsnd H).ker := by exact_mod_cast Nat.card_pos
  have h2 : (0 : ℝ) < Nat.card (proj₂ H) := by exact_mod_cast Nat.card_pos
  field_simp

end Erdos10.E0

namespace Erdos10.E0

open Finset

/-- Consequence of BGK used for dense primes: `p⁻¹ ∑_{t≠0} μ̂(t)^K ≤ B / p` for `K ≥ K₀`,
uniformly in subgroups of order `≥ p^{1/10}`. -/
theorem bgk_moment (hBGK : BGK) : ∃ K₀ : ℕ, 0 < K₀ ∧ ∃ B : ℝ, 0 ≤ B ∧
    ∀ (p : ℕ) [NeZero p], p.Prime → ∀ H : Subgroup (ZMod p)ˣ, (p : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card H →
      ∀ K : ℕ, K₀ ≤ K → ∑ t ∈ Finset.univ.erase (0 : ZMod p), muHat H t ^ K ≤ B := by
  obtain ⟨η, hη, C, hC⟩ := hBGK (1 / 10) (by norm_num)
  set C' := max C 0
  refine ⟨⌈1 / η⌉₊ + 1, Nat.succ_pos _, C' ^ (⌈1 / η⌉₊ + 1), by positivity, ?_⟩
  intro p _ hp H hH K hK
  set K₀ := ⌈1 / η⌉₊ + 1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hd : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have hpt : ∀ t ∈ Finset.univ.erase (0 : ZMod p), muHat H t ^ K ≤ C' ^ K₀ * (p : ℝ) ^ (-(η * K₀)) := by
    intro t ht
    have ht0 : t ≠ 0 := Finset.ne_of_mem_erase ht
    have hb : muHat H t ≤ C' * (p : ℝ) ^ (-η) := by
      unfold muHat
      rw [div_le_iff₀ hd]
      calc ‖expSum H t‖ ≤ C * (Nat.card H : ℝ) * (p : ℝ) ^ (-η) := hC p hp H hH t ht0
        _ ≤ C' * (Nat.card H : ℝ) * (p : ℝ) ^ (-η) := by gcongr; exact le_max_left _ _
        _ = _ := by ring
    calc muHat H t ^ K ≤ muHat H t ^ K₀ := muHat_pow_antitone H t hK
      _ ≤ (C' * (p : ℝ) ^ (-η)) ^ K₀ := pow_le_pow_left₀ (muHat_nonneg H t) hb K₀
      _ = C' ^ K₀ * (p : ℝ) ^ (-(η * K₀)) := by
          rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (-η)), ← Real.rpow_mul (by linarith)]
          ring_nf
  calc ∑ t ∈ Finset.univ.erase (0 : ZMod p), muHat H t ^ K
      ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod p), C' ^ K₀ * (p : ℝ) ^ (-(η * K₀)) := Finset.sum_le_sum hpt
    _ ≤ p * (C' ^ K₀ * (p : ℝ) ^ (-(η * K₀))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
        exact_mod_cast Nat.sub_le p 1
    _ = C' ^ K₀ * (p : ℝ) ^ (1 - η * K₀) := by
        rw [Real.rpow_sub (by linarith), Real.rpow_one, Real.rpow_neg (by linarith)]
        field_simp
    _ ≤ C' ^ K₀ * 1 := by
        gcongr
        apply Real.rpow_le_one_of_one_le_of_nonpos hp1
        have : 1 / η ≤ ⌈1 / η⌉₊ := Nat.le_ceil _
        rw [div_le_iff₀ hη] at this
        have : (K₀ : ℝ) = ⌈1 / η⌉₊ + 1 := by simp only [K₀]; push_cast; ring
        nlinarith
    _ = C' ^ K₀ := mul_one _

/-- **Dense prime, one draw**: `Pr(A_p) ≤ B / p` for a subgroup of order `≥ p^{1/10}`. -/
theorem dense_single (hBGK : BGK) : ∃ K₀ : ℕ, 0 < K₀ ∧ ∃ B : ℝ, 0 ≤ B ∧
    ∀ (p : ℕ) [NeZero p], p.Prime → ∀ H : Subgroup (ZMod p)ˣ, (p : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card H →
      ∀ K : ℕ, K₀ ≤ K → ∀ c : ZMod p,
        (cnt H (fun _ : Fin K => (1 : ZMod p)) c : ℝ) / (Nat.card H : ℝ) ^ K ≤ B / p := by
  obtain ⟨K₀, hK₀, B, hB, h⟩ := bgk_moment hBGK
  refine ⟨K₀, hK₀, 1 + B, by linarith, ?_⟩
  intro p _ hp H hH K hK c
  have h1 := prob_le_moment H (lt_of_lt_of_le hK₀ hK) (fun _ => (1 : (ZMod p)ˣ)) c
  simp only [Units.val_one] at h1
  refine h1.trans ?_
  have := h p hp H hH K hK
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [add_div, one_div]
  gcongr
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right this hp0.le

/-- **Two dense primes**: `cnt2 / |H|^K ≤ B / (p p')`. -/
theorem dense_pair (hBGK : BGK) (hBC : BourgainChangTwoPrime) : ∃ K₀ : ℕ, 0 < K₀ ∧ ∃ B : ℝ, 0 ≤ B ∧
    ∀ (p p' : ℕ) [NeZero p] [NeZero p'], p.Prime → p'.Prime → p ≠ p' →
      ∀ H : Subgroup (ZMod p × ZMod p')ˣ,
        (p : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card (proj₁ H) → (p' : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card (proj₂ H) →
        ∀ K : ℕ, K₀ ≤ K → ∀ (c₁ : ZMod p) (c₂ : ZMod p'),
          (cnt2 H K c₁ c₂ : ℝ) / (Nat.card H : ℝ) ^ K ≤ B / (p * p') := by
  obtain ⟨K₁, hK₁, B₁, hB₁, h1⟩ := bgk_moment hBGK
  obtain ⟨η, hη, C, hC⟩ := two_prime hBGK hBC
  set C' := max C 0
  set K₂ := ⌈1 / η⌉₊ + 1
  refine ⟨max K₁ K₂, lt_of_lt_of_le hK₁ (le_max_left _ _), 1 + 2 * B₁ + C' ^ K₂, by positivity, ?_⟩
  intro p p' _ _ hp hp' hpp' H hH₁ hH₂ K hK c₁ c₂
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp'0 : (0 : ℝ) < p' := by exact_mod_cast hp'.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp'1 : (1 : ℝ) ≤ p' := by exact_mod_cast hp'.one_lt.le
  have hd : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  refine (cnt2_le H K c₁ c₂).trans ?_
  set f : ZMod p → ZMod p' → ℝ := fun t₁ t₂ => (‖expSum2 H t₁ t₂‖ / Nat.card H) ^ K
  have hf0 : ∀ t₁ t₂, 0 ≤ f t₁ t₂ := fun _ _ => by positivity
  have hsplit : ∑ t₁ : ZMod p, ∑ t₂ : ZMod p', f t₁ t₂ =
      f 0 0 + ∑ t₂ ∈ Finset.univ.erase (0 : ZMod p'), f 0 t₂ +
        ∑ t₁ ∈ Finset.univ.erase (0 : ZMod p), (f t₁ 0 + ∑ t₂ ∈ Finset.univ.erase (0 : ZMod p'), f t₁ t₂) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p'))]
    congr 1
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p'))]
  have e00 : f 0 0 = 1 := by
    simp only [f, expSum2_zero, Complex.norm_natCast]; rw [div_self hd.ne', one_pow]
  have e0 : ∑ t₂ ∈ Finset.univ.erase (0 : ZMod p'), f 0 t₂ ≤ B₁ := by
    simp only [f, norm_expSum2_snd]
    exact h1 p' hp' _ hH₂ K (le_trans (le_max_left _ _) hK)
  have e1 : ∑ t₁ ∈ Finset.univ.erase (0 : ZMod p), f t₁ 0 ≤ B₁ := by
    simp only [f, norm_expSum2_fst]
    exact h1 p hp _ hH₁ K (le_trans (le_max_left _ _) hK)
  have hpt : ∀ t₁ ∈ Finset.univ.erase (0 : ZMod p), ∀ t₂ ∈ Finset.univ.erase (0 : ZMod p'),
      f t₁ t₂ ≤ C' ^ K₂ * ((p * p' : ℕ) : ℝ) ^ (-(η * K₂)) := by
    intro t₁ ht₁ t₂ ht₂
    have hb : ‖expSum2 H t₁ t₂‖ / Nat.card H ≤ C' * ((p * p' : ℕ) : ℝ) ^ (-η) := by
      rw [div_le_iff₀ hd]
      calc ‖expSum2 H t₁ t₂‖ ≤ C * (Nat.card H : ℝ) * ((p * p' : ℕ) : ℝ) ^ (-η) :=
            hC p p' hp hp' hpp' H hH₁ hH₂ t₁ t₂ (Finset.ne_of_mem_erase ht₁) (Finset.ne_of_mem_erase ht₂)
        _ ≤ C' * (Nat.card H : ℝ) * ((p * p' : ℕ) : ℝ) ^ (-η) := by gcongr; exact le_max_left _ _
        _ = _ := by ring
    have hle1 : ‖expSum2 H t₁ t₂‖ / Nat.card H ≤ 1 := by
      rw [div_le_one hd]; exact norm_expSum2_le H t₁ t₂
    calc f t₁ t₂ ≤ (‖expSum2 H t₁ t₂‖ / Nat.card H) ^ K₂ :=
          pow_le_pow_of_le_one (by positivity) hle1 (le_trans (le_max_right _ _) hK)
      _ ≤ (C' * ((p * p' : ℕ) : ℝ) ^ (-η)) ^ K₂ := pow_le_pow_left₀ (by positivity) hb K₂
      _ = C' ^ K₂ * ((p * p' : ℕ) : ℝ) ^ (-(η * K₂)) := by
          rw [mul_pow, ← Real.rpow_natCast (((p * p' : ℕ) : ℝ) ^ (-η)), ← Real.rpow_mul (by positivity)]
          ring_nf
  have hN : ((p * p' : ℕ) : ℝ) = (p : ℝ) * p' := by push_cast; ring
  have hN1 : (1 : ℝ) ≤ ((p * p' : ℕ) : ℝ) := by rw [hN]; nlinarith
  have e2 : ∑ t₁ ∈ Finset.univ.erase (0 : ZMod p), ∑ t₂ ∈ Finset.univ.erase (0 : ZMod p'), f t₁ t₂
      ≤ C' ^ K₂ := by
    calc _ ≤ ∑ t₁ ∈ Finset.univ.erase (0 : ZMod p), ∑ t₂ ∈ Finset.univ.erase (0 : ZMod p'),
          C' ^ K₂ * ((p * p' : ℕ) : ℝ) ^ (-(η * K₂)) :=
          Finset.sum_le_sum fun t₁ ht₁ => Finset.sum_le_sum fun t₂ ht₂ => hpt t₁ ht₁ t₂ ht₂
      _ ≤ ((p * p' : ℕ) : ℝ) * (C' ^ K₂ * ((p * p' : ℕ) : ℝ) ^ (-(η * K₂))) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
          gcongr
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, hN]
          have a1 : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
          have a2 : ((p' - 1 : ℕ) : ℝ) ≤ p' := by exact_mod_cast Nat.sub_le p' 1
          exact mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = C' ^ K₂ * ((p * p' : ℕ) : ℝ) ^ (1 - η * K₂) := by
          rw [Real.rpow_sub (by linarith), Real.rpow_one, Real.rpow_neg (by linarith)]
          field_simp
      _ ≤ C' ^ K₂ * 1 := by
          gcongr
          apply Real.rpow_le_one_of_one_le_of_nonpos hN1
          have : 1 / η ≤ ⌈1 / η⌉₊ := Nat.le_ceil _
          rw [div_le_iff₀ hη] at this
          have : (K₂ : ℝ) = ⌈1 / η⌉₊ + 1 := by simp only [K₂]; push_cast; ring
          nlinarith
      _ = C' ^ K₂ := mul_one _
  rw [hsplit, Finset.sum_add_distrib, e00]
  rw [div_eq_mul_one_div (1 + 2 * B₁ + C' ^ K₂), mul_comm]
  rw [show (1 : ℝ) / p * (1 / p') = 1 / (p * p') by field_simp]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

end Erdos10.E0

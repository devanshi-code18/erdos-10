import E5.Vendor.E4Entropy

/-!
# Fixed-weight spheres: Bernoulli normalization and cardinality

For `0 < u < 1` and `K = ⌊u r⌋`, the Binomial(`r`, `u`) mass at `K` is within a factor
`1 / (1 - u)` of the mode, so

* `sphereProb_lower`: `(1 - u) / (r + 1) ≤ C(r, K) u^K (1 - u)^(r - K)`  (`0 < u ≤ 1/2`;
  `sphereProb_lower_of_lt_one` for `0 < u < 1`, `sphereProb_lower_half` with constant `1/2`);
* `sphereCard_lower`: `u · exp (r · h(u)) / (r + 1) ≤ #S(r, K)` for the exact sphere
  `S(r, K) = {t < 2^r : wt t = K}` (`0 < u ≤ 1/2`), and
  `sphereCard_lower_of_lt_one` with constant `min u (1 - u)` for `0 < u < 1`.

Here `h = Real.binEntropy` (natural logarithm), as in `E5.Vendor.E4Entropy`.
-/

namespace E5.Carry

open Real Finset

/-- the exact sphere `{t < 2^r : wt t = K}` -/
def sphere (r K : ℕ) : Finset ℕ := (range (2 ^ r)).filter (fun t => E4.wt t = K)

theorem sphere_card (r K : ℕ) : (sphere r K).card = r.choose K := E4.card_wt_eq r K

/-- the Binomial(`r`, `u`) weight at `j` -/
noncomputable def bw (r : ℕ) (u : ℝ) (j : ℕ) : ℝ :=
  (r.choose j : ℝ) * u ^ j * (1 - u) ^ (r - j)

lemma floor_facts (r : ℕ) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    (⌊u * r⌋₊ : ℝ) ≤ u * r ∧ u * r < ⌊u * r⌋₊ + 1 ∧ ⌊u * r⌋₊ ≤ r := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1 : (⌊u * r⌋₊ : ℝ) ≤ u * r := Nat.floor_le (by positivity)
  refine ⟨h1, Nat.lt_floor_add_one _, ?_⟩
  have : (⌊u * r⌋₊ : ℝ) ≤ r := h1.trans (by nlinarith)
  exact_mod_cast this

/-- every Binomial(`r`, `u`) weight is at most `bw r u ⌊u r⌋ / (1 - u)` -/
theorem bw_le (r : ℕ) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    ∀ j, j ≤ r → bw r u j ≤ bw r u ⌊u * r⌋₊ / (1 - u) := by
  set K := ⌊u * r⌋₊ with hK
  obtain ⟨hK1, hK2, hKr⟩ := floor_facts r u hu0 hu1
  rw [← hK] at hK1 hK2 hKr
  have hq : 0 < 1 - u := by linarith
  have tnn : ∀ j, 0 ≤ bw r u j := fun j => by unfold bw; have := hq.le; positivity
  have up : ∀ j, j < K → bw r u j ≤ bw r u (j + 1) := by
    intro j hj
    have hs := E4.weight_step r j (by omega) u
    have hpos : 0 < (j + 1 : ℝ) * (1 - u) := by positivity
    have hj' : (j : ℝ) + 1 ≤ K := by exact_mod_cast hj
    have hineq : (j + 1 : ℝ) * (1 - u) ≤ (r - j) * u := by nlinarith
    have : bw r u j * ((j + 1) * (1 - u)) ≤ bw r u (j + 1) * ((j + 1) * (1 - u)) := by
      unfold bw; rw [hs]
      exact mul_le_mul_of_nonneg_left hineq (tnn j)
    exact le_of_mul_le_mul_right this hpos
  have down : ∀ j, K + 1 ≤ j → j < r → bw r u (j + 1) ≤ bw r u j := by
    intro j hj hjr
    have hs := E4.weight_step r j hjr u
    have hpos : 0 < (j + 1 : ℝ) * (1 - u) := by positivity
    have hj' : (K : ℝ) + 1 ≤ j := by exact_mod_cast hj
    have hineq : ((r : ℝ) - j) * u ≤ (j + 1) * (1 - u) := by nlinarith
    have : bw r u (j + 1) * ((j + 1) * (1 - u)) ≤ bw r u j * ((j + 1) * (1 - u)) := by
      unfold bw; rw [hs]
      exact mul_le_mul_of_nonneg_left hineq (tnn j)
    exact le_of_mul_le_mul_right this hpos
  have upto : ∀ i j, i ≤ j → j ≤ K → bw r u i ≤ bw r u j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hij ih => intro hj; exact (ih (by omega)).trans (up j (by omega))
  have downto : ∀ j, K + 1 ≤ j → j ≤ r → bw r u j ≤ bw r u (K + 1) := by
    intro j hkj
    induction j, hkj using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hkj ih => intro hj; exact (down j hkj (by omega)).trans (ih (by omega))
  have hKle : bw r u K ≤ bw r u K / (1 - u) := by
    rw [le_div_iff₀ hq]; nlinarith [tnn K]
  intro j hj
  rcases le_or_gt j K with hjK | hjK
  · exact (upto j K hjK le_rfl).trans hKle
  · refine (downto j (by omega) hj).trans ?_
    -- the single step from `K` to `K + 1`
    have hs := E4.weight_step r K (by omega) u
    have hKpos : (0 : ℝ) < K + 1 := by positivity
    have hineq : ((r : ℝ) - K) * u ≤ K + 1 := by
      have : (0 : ℝ) ≤ K * u := by positivity
      nlinarith
    rw [le_div_iff₀ hq]
    have : bw r u (K + 1) * (1 - u) * (K + 1) ≤ bw r u K * (K + 1) := by
      have e : bw r u (K + 1) * (1 - u) * (K + 1) = bw r u K * ((r - K) * u) := by
        unfold bw; rw [← hs]; ring
      rw [e]; exact mul_le_mul_of_nonneg_left hineq (tnn K)
    exact le_of_mul_le_mul_right this hKpos

/-- **Bernoulli fixed-weight normalization**, `0 < u < 1`. -/
theorem sphereProb_lower_of_lt_one (r : ℕ) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    (1 - u) / (r + 1) ≤
      (r.choose ⌊u * r⌋₊ : ℝ) * u ^ ⌊u * r⌋₊ * (1 - u) ^ (r - ⌊u * r⌋₊) := by
  have hq : 0 < 1 - u := by linarith
  have hsum : ∑ j ∈ range (r + 1), bw r u j = 1 := E4.sum_binom_weights r u
  have hb : (1 : ℝ) ≤ (r + 1) * (bw r u ⌊u * r⌋₊ / (1 - u)) := by
    calc (1 : ℝ) = ∑ j ∈ range (r + 1), bw r u j := hsum.symm
      _ ≤ ∑ j ∈ range (r + 1), bw r u ⌊u * r⌋₊ / (1 - u) := by
          apply sum_le_sum; intro j hj
          exact bw_le r u hu0 hu1 j (by simp at hj; omega)
      _ = (r + 1) * (bw r u ⌊u * r⌋₊ / (1 - u)) := by simp
  change (1 - u) / (r + 1) ≤ bw r u ⌊u * r⌋₊
  rw [div_le_iff₀ (by positivity)]
  rw [mul_div_assoc', le_div_iff₀ hq] at hb
  linarith

/-- **Bernoulli fixed-weight normalization**, `0 < u ≤ 1/2`, constant `1 - u`. -/
theorem sphereProb_lower (r : ℕ) (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    (1 - u) / (r + 1) ≤
      (r.choose ⌊u * r⌋₊ : ℝ) * u ^ ⌊u * r⌋₊ * (1 - u) ^ (r - ⌊u * r⌋₊) :=
  sphereProb_lower_of_lt_one r u hu0 (by linarith)

/-- **Bernoulli fixed-weight normalization**, `0 < u ≤ 1/2`, constant `1/2`. -/
theorem sphereProb_lower_half (r : ℕ) (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    (1 / 2) / (r + 1) ≤
      (r.choose ⌊u * r⌋₊ : ℝ) * u ^ ⌊u * r⌋₊ * (1 - u) ^ (r - ⌊u * r⌋₊) := by
  refine le_trans ?_ (sphereProb_lower r u hu0 hu)
  gcongr; linarith

/-- `log` of the weight `u^K (1-u)^(r-K)` plus `r h(u)` equals `(ru - K) (log(1-u) - log u)` -/
lemma weight_mul_exp (r K : ℕ) (hK : K ≤ r) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    u ^ K * (1 - u) ^ (r - K) * exp (r * binEntropy u) =
      exp ((u * r - K) * (log (1 - u) - log u)) := by
  have hq : 0 < 1 - u := by linarith
  rw [← exp_log (pow_pos hu0 K), ← exp_log (pow_pos hq (r - K)), ← exp_add, ← exp_add,
    log_pow, log_pow, binEntropy, log_inv, log_inv, Nat.cast_sub hK]
  congr 1; ring

/-- **Sphere cardinality**, `0 < u ≤ 1/2`: `#S(r, ⌊ur⌋) ≥ u exp (r h(u)) / (r + 1)`. -/
theorem choose_lower (r : ℕ) (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    u * exp (r * binEntropy u) / (r + 1) ≤ (r.choose ⌊u * r⌋₊ : ℝ) := by
  have hu1 : u < 1 := by linarith
  have hq : 0 < 1 - u := by linarith
  obtain ⟨hK1, hK2, hKr⟩ := floor_facts r u hu0 hu1
  set K := ⌊u * r⌋₊
  set C : ℝ := (r.choose K : ℝ)
  set A : ℝ := u ^ K * (1 - u) ^ (r - K)
  set E : ℝ := exp (r * binEntropy u)
  have hP : (1 - u) / (r + 1) ≤ C * A := by
    have := sphereProb_lower r u hu0 hu; simp only [C, A, K] at this ⊢; linarith [this]
  have hlog : log u ≤ log (1 - u) := log_le_log hu0 (by linarith)
  have hAE : A * E ≤ (1 - u) / u := by
    simp only [A, E]
    rw [weight_mul_exp r K hKr u hu0 hu1, ← exp_log (div_pos hq hu0), exp_le_exp,
      log_div hq.ne' hu0.ne']
    have h1 : u * r - K ≤ 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hlog)]
  have hE : 0 < E := exp_pos _
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hr : (0 : ℝ) < r + 1 := by positivity
  rw [div_le_iff₀ hr]
  -- `u E ≤ u E (r+1) C A / (1-u) ≤ C (r+1)`
  have h1 : 1 - u ≤ (r + 1) * (C * A) := by rwa [div_le_iff₀ hr, mul_comm] at hP
  have h2 : u * (A * E) ≤ 1 - u := by rwa [le_div_iff₀ hu0, mul_comm] at hAE
  have h3 : u * E * (1 - u) ≤ u * E * ((r + 1) * (C * A)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : u * E * ((r + 1) * (C * A)) = (r + 1) * C * (u * (A * E)) := by ring
  have h5 : (r + 1) * C * (u * (A * E)) ≤ (r + 1) * C * (1 - u) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h6 : u * E * (1 - u) ≤ C * (r + 1) * (1 - u) := by linarith
  exact le_of_mul_le_mul_right h6 hq

theorem sphereCard_lower (r : ℕ) (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    u * exp (r * binEntropy u) / (r + 1) ≤ ((sphere r ⌊u * r⌋₊).card : ℝ) := by
  rw [sphere_card]; exact choose_lower r u hu0 hu

/-- **Sphere cardinality**, any `0 < u < 1`, constant `min u (1 - u)`. -/
theorem choose_lower_of_lt_one (r : ℕ) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    min u (1 - u) * exp (r * binEntropy u) / (r + 1) ≤ (r.choose ⌊u * r⌋₊ : ℝ) := by
  rcases le_or_gt u (1 / 2) with hu | hu
  · refine le_trans ?_ (choose_lower r u hu0 hu)
    gcongr; exact min_le_left _ _
  have hq : 0 < 1 - u := by linarith
  obtain ⟨hK1, hK2, hKr⟩ := floor_facts r u hu0 hu1
  set K := ⌊u * r⌋₊
  set C : ℝ := (r.choose K : ℝ)
  set A : ℝ := u ^ K * (1 - u) ^ (r - K)
  set E : ℝ := exp (r * binEntropy u)
  have hP : (1 - u) / (r + 1) ≤ C * A := by
    have := sphereProb_lower_of_lt_one r u hu0 hu1; simp only [C, A, K] at this ⊢; linarith [this]
  have hlog : log (1 - u) ≤ log u := log_le_log hq (by linarith)
  have hAE : A * E ≤ 1 := by
    simp only [A, E]
    rw [weight_mul_exp r K hKr u hu0 hu1]
    have h1 : 0 ≤ u * r - K := by linarith
    calc exp ((u * r - K) * (log (1 - u) - log u)) ≤ exp 0 := by
          rw [exp_le_exp]; nlinarith [mul_nonneg h1 (sub_nonneg.mpr hlog)]
      _ = 1 := exp_zero
  have hE : 0 < E := exp_pos _
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hr : (0 : ℝ) < r + 1 := by positivity
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_right u (1 - u)) hE.le) hr.le) ?_
  rw [div_le_iff₀ hr]
  have h1 : 1 - u ≤ (r + 1) * (C * A) := by rwa [div_le_iff₀ hr, mul_comm] at hP
  have h3 : (1 - u) * E ≤ (r + 1) * C * (A * E) := by nlinarith
  have h5 : (r + 1) * C * (A * E) ≤ (r + 1) * C := by
    have := mul_le_mul_of_nonneg_left hAE (show 0 ≤ (r + 1) * C by positivity); linarith
  linarith

theorem sphereCard_lower_of_lt_one (r : ℕ) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    min u (1 - u) * exp (r * binEntropy u) / (r + 1) ≤ ((sphere r ⌊u * r⌋₊).card : ℝ) := by
  rw [sphere_card]; exact choose_lower_of_lt_one r u hu0 hu1

end E5.Carry

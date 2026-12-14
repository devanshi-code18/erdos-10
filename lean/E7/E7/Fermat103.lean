import E7.CapCrit

/-!
# E7 / Theorem 10.3 `thm:barriers-fermat`: the reduction to the numeric core

`fermat_density`: if `Σ_{q∈𝓕} M₃(q) ≤ 0.868` (`FermatSum`; `𝓕` = primes dividing some Fermat number),
then for fixed `k ≥ 3` and every `W` (odd squarefree, all prime factors in `𝓕`) with `log₂ W ≤ CH`, and
every `β`: `|𝒰 ∩ E_k(H)|/C(H,k) ≥ 0.132 − C/log₂(H+1) − ε` for `H ≥ H₀(k, C, ε)`.
The proof is the paper's three-range split (`d_q² ≤ H`, `√H < d_q < H`, `d_q ≥ H`) through
Theorem 10.2 (`capacity_criterion`, `omega_le`, `rho_bounds`).
`FermatSum` is the paper's numeric computation (refereed: `0.8656`); it is carried as a named
hypothesis here (see THEOREMS.md for the cost of discharging it).
-/

open Finset BigOperators Filter Topology

namespace E7.Fermat

open E7.CapCrit E7.Capacity E7.Korobov

/-- primes dividing some Fermat number -/
def FermatPrime (q : ℕ) : Prop := q.Prime ∧ ∃ s : ℕ, q ∣ 2 ^ (2 ^ s) + 1

noncomputable def fM (q : ℕ) : ℝ := by
  classical exact if FermatPrime q then M3 q else 0

/-- **the numeric core of 10.3**: `Σ_{q∈𝓕} M₃(q) ≤ 0.868` -/
def FermatSum : Prop := Summable fM ∧ ∑' q, fM q ≤ 0.868

lemma M3_nonneg (q : ℕ) : 0 ≤ M3 q := by
  unfold M3
  split_ifs with h
  · haveI : NeZero q := ⟨h⟩
    refine le_trans ?_ (conv_le_M q 3 0)
    unfold conv; positivity
  · exact le_rfl

lemma fM_nonneg (q : ℕ) : 0 ≤ fM q := by
  unfold fM; split_ifs
  · exact M3_nonneg q
  · exact le_rfl

lemma fM_eq (q : ℕ) (h : FermatPrime q) : fM q = M3 q := by
  unfold fM; rw [if_pos h]

/-- small tails of the Fermat capacity series -/
lemma tail_small (hs : Summable fM) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℕ, ∀ S : Finset ℕ, (∀ q ∈ S, Y < q) → ∑ q ∈ S, fM q ≤ ε := by
  have hlim := hs.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, fun S hS => ?_⟩
  have hdisj : Disjoint S (range N) := by
    rw [Finset.disjoint_left]
    intro q hq hq0
    have := hS q hq
    have := mem_range.mp hq0
    omega
  have h1 : ∑ q ∈ S ∪ range N, fM q ≤ ∑' q, fM q := hs.sum_le_tsum _ (fun q _ => fM_nonneg q)
  rw [sum_union hdisj] at h1
  have h2 := hN N le_rfl
  rw [Real.dist_eq] at h2
  have := (abs_lt.mp h2).1
  linarith

/-- the envelope `(H/(H+1−k))^k (1 + 1/√H)^k → 1` -/
lemma envelope_tendsto (k : ℕ) :
    Tendsto (fun H : ℕ => ((H : ℝ) / ((H : ℝ) + 1 - k)) ^ k * (1 + 1 / Real.sqrt H) ^ k) atTop (𝓝 1) := by
  have h1 : Tendsto (fun H : ℕ => (H : ℝ) / ((H : ℝ) + 1 - k)) atTop (𝓝 1) := by
    have h' : Tendsto (fun H : ℕ => 1 / (1 + (1 - (k : ℝ)) / H)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
        (by norm_num)
    rw [show (1 : ℝ) / (1 + 0) = 1 by norm_num] at h'
    apply h'.congr'
    filter_upwards [eventually_ge_atTop (k + 1)] with H hH
    have : (k : ℝ) + 1 ≤ H := by exact_mod_cast hH
    have hH0 : (H : ℝ) ≠ 0 := by linarith
    have hH1 : (H : ℝ) + 1 - k ≠ 0 := by linarith
    have e : (1 : ℝ) + (1 - k) / H = ((H : ℝ) + 1 - k) / H := by field_simp; ring
    rw [e, one_div_div]
  have h2 : Tendsto (fun H : ℕ => 1 + 1 / Real.sqrt H) atTop (𝓝 (1 + 0)) := by
    apply tendsto_const_nhds.add
    apply tendsto_const_nhds.div_atTop
    exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  rw [add_zero] at h2
  have := (h1.pow k).mul (h2.pow k)
  simpa using this

/-- **Theorem 10.3, consequence** (modulo the numeric core `FermatSum`) -/
theorem fermat_density (hF : FermatSum) (k : ℕ) (hk : 3 ≤ k) (C : ℝ) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ W : ℕ, Odd W → Squarefree W → (∀ q ∈ W.primeFactors, FermatPrime q) →
      Real.logb 2 W ≤ C * H → ∀ β : ℤ,
        ((((powersetCard k (range H)).filter (fun A => Int.gcd (β - sA A) W = 1)).card : ℝ) /
          (Nat.choose H k : ℝ)) ≥ 0.132 - C / Real.logb 2 (H + 1) - ε := by
  obtain ⟨hsum, hle⟩ := hF
  set δ : ℝ := min (ε / 3) (min (ε / (3 * (C + 1))) 1)
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) one_pos)
  have hδ1 : δ ≤ ε / 3 := min_le_left _ _
  have hδ2 : δ ≤ ε / (3 * (C + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Y, hY⟩ := tail_small hsum (ε / (6 * 2 ^ k)) (by positivity)
  have hev := (tendsto_order.1 (envelope_tendsto k)).2 (1 + δ) (by linarith)
  obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp hev
  refine ⟨max H₁ (max (2 * k) ((Y + 1) ^ 2)), fun H hH W hWodd hWsq hWF hWlog β => ?_⟩
  have hH1 : H₁ ≤ H := le_of_max_le_left hH
  have hH2 : 2 * k ≤ H := le_of_max_le_left (le_of_max_le_right hH)
  have hH3 : (Y + 1) ^ 2 ≤ H := le_of_max_le_right (le_of_max_le_right hH)
  have hkH : k ≤ H := by omega
  have hHpos : 1 ≤ H := by omega
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hHpos
  have hcap := capacity_criterion k H W β hk hH2 hWodd hWsq
  set ρ := (H : ℝ) ^ k / (k.factorial * (Nat.choose H k : ℝ))
  obtain ⟨hρ1, hρ2⟩ := rho_bounds k H hkH
  have hkr : (k : ℝ) ≤ H := by exact_mod_cast hkH
  -- envelope
  have hcast : ((H + 1 - k : ℕ) : ℝ) = (H : ℝ) + 1 - k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have henv := hH₁ H hH1
  rw [← hcast] at henv
  have hsq : 0 < Real.sqrt H := Real.sqrt_pos.mpr (by linarith)
  have hA1 : (1 : ℝ) ≤ (1 + 1 / Real.sqrt H) ^ k := one_le_pow₀ (by have : 0 ≤ 1 / Real.sqrt H := by positivity
                                                                    linarith)
  have hρδ : ρ * (1 + 1 / Real.sqrt H) ^ k ≤ 1 + δ :=
    le_trans (mul_le_mul_of_nonneg_right hρ2 (by positivity)) henv.le
  have hρle : ρ ≤ 1 + δ := le_trans (le_mul_of_one_le_right (by linarith) hA1) hρδ
  -- split the first sum
  set Sq := W.primeFactors.filter (fun q => ordT q < H)
  have hsplit : ∑ q ∈ Sq, (1 + (ordT q : ℝ) / H) ^ k * M3 q ≤
      (1 + 1 / Real.sqrt H) ^ k * ∑ q ∈ W.primeFactors, fM q + 2 ^ k * (ε / (6 * 2 ^ k)) := by
    rw [← sum_filter_add_sum_filter_not Sq (fun q => ordT q * ordT q ≤ H)]
    apply add_le_add
    · calc ∑ q ∈ Sq.filter (fun q => ordT q * ordT q ≤ H), (1 + (ordT q : ℝ) / H) ^ k * M3 q
          ≤ ∑ q ∈ Sq.filter (fun q => ordT q * ordT q ≤ H), (1 + 1 / Real.sqrt H) ^ k * fM q := by
            apply sum_le_sum; intro q hq
            have hqW : q ∈ W.primeFactors := (mem_filter.mp (mem_filter.mp hq).1).1
            rw [fM_eq q (hWF q hqW)]
            apply mul_le_mul_of_nonneg_right _ (M3_nonneg q)
            apply pow_le_pow_left₀ (by positivity)
            have hdd : ((ordT q : ℝ)) * ordT q ≤ H := by exact_mod_cast (mem_filter.mp hq).2
            have hd : (ordT q : ℝ) ≤ Real.sqrt H := Real.le_sqrt_of_sq_le (by nlinarith)
            have : (ordT q : ℝ) / H ≤ 1 / Real.sqrt H := by
              rw [div_le_div_iff₀ (by linarith) hsq]
              calc (ordT q : ℝ) * Real.sqrt H ≤ Real.sqrt H * Real.sqrt H := mul_le_mul_of_nonneg_right hd hsq.le
                _ = 1 * H := by rw [Real.mul_self_sqrt (by linarith), one_mul]
            linarith
        _ = (1 + 1 / Real.sqrt H) ^ k * ∑ q ∈ Sq.filter (fun q => ordT q * ordT q ≤ H), fM q := by rw [mul_sum]
        _ ≤ (1 + 1 / Real.sqrt H) ^ k * ∑ q ∈ W.primeFactors, fM q := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
              (fun q _ _ => fM_nonneg q)
    · calc ∑ q ∈ Sq.filter (fun q => ¬ ordT q * ordT q ≤ H), (1 + (ordT q : ℝ) / H) ^ k * M3 q
          ≤ ∑ q ∈ Sq.filter (fun q => ¬ ordT q * ordT q ≤ H), 2 ^ k * fM q := by
            apply sum_le_sum; intro q hq
            have hqW : q ∈ W.primeFactors := (mem_filter.mp (mem_filter.mp hq).1).1
            rw [fM_eq q (hWF q hqW)]
            apply mul_le_mul_of_nonneg_right _ (M3_nonneg q)
            apply pow_le_pow_left₀ (by positivity)
            have : (ordT q : ℝ) / H ≤ 1 := by
              rw [div_le_one (by linarith)]; exact_mod_cast (mem_filter.mp (mem_filter.mp hq).1).2.le
            linarith
        _ = 2 ^ k * ∑ q ∈ Sq.filter (fun q => ¬ ordT q * ordT q ≤ H), fM q := by rw [mul_sum]
        _ ≤ 2 ^ k * (ε / (6 * 2 ^ k)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply hY
            intro q hq
            have hqW : q ∈ W.primeFactors := (mem_filter.mp (mem_filter.mp hq).1).1
            have hdd := (mem_filter.mp hq).2
            have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqW
            have hdq : ordT q ≤ q := E7.KorobovLevel.ordT_le q hqp.pos
            by_contra hcon; push_neg at hcon
            have : ordT q ≤ Y := hdq.trans hcon
            have : ordT q * ordT q ≤ Y * Y := Nat.mul_le_mul this this
            have : Y * Y < (Y + 1) ^ 2 := by nlinarith
            omega
  -- the full Fermat sum over W
  have hW868 : ∑ q ∈ W.primeFactors, fM q ≤ 0.868 :=
    (hsum.sum_le_tsum _ (fun q _ => fM_nonneg q)).trans hle
  -- ω' term
  have hW0 : W ≠ 0 := hWodd.pos.ne'
  have hom := omega_le H W hHpos hW0
  have hlog1 : 1 ≤ Real.logb 2 (H + 1) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simp; linarith
  have hlogpos : 0 < Real.logb 2 (H + 1) := by linarith
  have hω : ((W.primeFactors.filter (fun q => H ≤ ordT q)).card : ℝ) / H ≤ C / Real.logb 2 (H + 1) := by
    rw [div_le_iff₀ (by linarith)]
    calc ((W.primeFactors.filter (fun q => H ≤ ordT q)).card : ℝ) ≤ Real.logb 2 W / Real.logb 2 (H + 1) := hom
      _ ≤ C * H / Real.logb 2 (H + 1) := div_le_div_of_nonneg_right hWlog hlogpos.le
      _ = C / Real.logb 2 (H + 1) * H := by ring
  -- assemble
  have hCl : C / Real.logb 2 (H + 1) ≤ C := div_le_self hC hlog1
  have hρ0 : 0 ≤ ρ := by linarith
  have hfirst : ρ * ∑ q ∈ Sq, (1 + (ordT q : ℝ) / H) ^ k * M3 q ≤ 0.868 + ε / 3 + ε / 3 := by
    calc ρ * ∑ q ∈ Sq, (1 + (ordT q : ℝ) / H) ^ k * M3 q
        ≤ ρ * ((1 + 1 / Real.sqrt H) ^ k * ∑ q ∈ W.primeFactors, fM q + 2 ^ k * (ε / (6 * 2 ^ k))) :=
          mul_le_mul_of_nonneg_left hsplit hρ0
      _ = ρ * (1 + 1 / Real.sqrt H) ^ k * ∑ q ∈ W.primeFactors, fM q + ρ * (ε / 6) := by
          field_simp
      _ ≤ (1 + δ) * 0.868 + 2 * (ε / 6) := by
          apply add_le_add
          · exact mul_le_mul hρδ hW868 (sum_nonneg (fun q _ => fM_nonneg q)) (by linarith)
          · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 0.868 + ε / 3 + ε / 3 := by nlinarith
  have hsecond : ρ * ((W.primeFactors.filter (fun q => H ≤ ordT q)).card : ℝ) / H ≤
      C / Real.logb 2 (H + 1) + ε / 3 := by
    rw [mul_div_assoc]
    calc ρ * (((W.primeFactors.filter (fun q => H ≤ ordT q)).card : ℝ) / H) ≤ (1 + δ) * (C / Real.logb 2 (H + 1)) :=
          mul_le_mul hρle hω (by positivity) (by linarith)
      _ = C / Real.logb 2 (H + 1) + δ * (C / Real.logb 2 (H + 1)) := by ring
      _ ≤ C / Real.logb 2 (H + 1) + ε / 3 := by
          apply add_le_add le_rfl
          calc δ * (C / Real.logb 2 (H + 1)) ≤ ε / (3 * (C + 1)) * C :=
                mul_le_mul hδ2 hCl (by positivity) (by positivity)
            _ ≤ ε / 3 := by
                rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rw [ge_iff_le] at hcap ⊢
  linarith

end E7.Fermat

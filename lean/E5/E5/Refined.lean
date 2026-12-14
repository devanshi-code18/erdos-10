import E5.CylGen
import E5.Neutral

/-!
# Proposition 6.12, the counting part: the refined window method succeeds when
`(1−ϑ)H₂(u) + κH₂(γ) > 1 − 2ϑ + 2κ`, at cost `u(1−ϑ) + (1/2+η)(ϑ−κ) + γκ`

Windows `B_s = (n − y(s+1), n − ys]`, `y = 2^l`, `l = ⌊ϑL⌋`, indices `s < 2^{L'}` with `wt(s) ≤ uL'`,
`L' = ⌊(1−ϑ)L⌋ − 3`; classes `p ≡ n − t (mod q)`, `q = 2^j`, `j = ⌊κL⌋`, `t < q` with `wt(t) ≤ γj`.
The count of prime-poor pairs is the proposition's premise, taken as the named input `PoorPairs`.
-/

namespace E5.Refined

open Finset Real Filter

/-- the primes of window `s` in the class of `t` -/
def pairPrimes (n l j s t : ℕ) : Finset ℕ :=
  (Ioc (n - 2 ^ l * (s + 1)) (n - 2 ^ l * s)).filter (fun p => p.Prime ∧ (p + t) % 2 ^ j = n % 2 ^ j)

/-- **Named input (the class-averaged second moment under GRH, Proposition 6.12's premise):** with
`L = ⌊log₂ n⌋`, `l = ⌊ϑL⌋`, `j = ⌊κL⌋`, `L' = ⌊(1−ϑ)L⌋ − 3`, there is `c₀ > 0` such that for every `ε > 0`
and all large `n` at most `2^{(1−2ϑ+2κ+ε)L}` pairs `(s, t)`, `s < 2^{L'}`, `t < 2^j`, are prime-poor
(fewer than `c₀ 2^{l−j}/L` primes `p ∈ B_s` with `p ≡ n − t (mod 2^j)`). -/
def PoorPairs (ϑ κ : ℝ) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ((((range (2 ^ (⌊(1 - ϑ) * Nat.log 2 n⌋₊ - 3))) ×ˢ (range (2 ^ ⌊κ * Nat.log 2 n⌋₊))).filter
      (fun st => ((pairPrimes n ⌊ϑ * Nat.log 2 n⌋₊ ⌊κ * Nat.log 2 n⌋₊ st.1 st.2).card : ℝ) <
        c₀ * 2 ^ (⌊ϑ * Nat.log 2 n⌋₊ - ⌊κ * Nat.log 2 n⌋₊) / Nat.log 2 n)).card : ℝ) ≤
      (2 : ℝ) ^ ((1 - 2 * ϑ + 2 * κ + ε) * Nat.log 2 n)

/-- the digits of `n − p` for `p` in a pair: `n − p = ys + t + q r'` -/
lemma pair_decomp (n l j s t p : ℕ) (hjl : j ≤ l) (ht : t < 2 ^ j) (hfit : 2 ^ l * (s + 1) ≤ n)
    (hp : p ∈ pairPrimes n l j s t) :
    (n - p - 2 ^ l * s) / 2 ^ j < 2 ^ (l - j) ∧ n - p = 2 ^ l * s + (2 ^ j * ((n - p - 2 ^ l * s) / 2 ^ j) + t) ∧
      E4.wt (n - p) = E4.wt s + E4.wt t + E4.wt ((n - p - 2 ^ l * s) / 2 ^ j) := by
  simp only [pairPrimes, mem_filter, mem_Ioc] at hp
  obtain ⟨⟨h1, h2⟩, -, hcl⟩ := hp
  set r := n - p - 2 ^ l * s
  have hr : r < 2 ^ l := by
    have : 2 ^ l * (s + 1) = 2 ^ l * s + 2 ^ l := by ring
    simp only [r]; omega
  have hnp : n - p = 2 ^ l * s + r := by simp only [r]; omega
  -- the class: `r ≡ t (mod 2^j)`
  have hq : 2 ^ j ∣ 2 ^ l := pow_dvd_pow 2 hjl
  have hrmod : r % 2 ^ j = t := by
    have e1 : (n - p + p) % 2 ^ j = n % 2 ^ j := by rw [Nat.sub_add_cancel (by omega)]
    have e2 : (p + t) % 2 ^ j = (n - p + p) % 2 ^ j := by rw [e1, hcl]
    have e3 : (p + t) % 2 ^ j = (p + (n - p) % 2 ^ j) % 2 ^ j := by
      rw [e2, Nat.add_mod (n - p), Nat.add_comm, Nat.add_mod p ((n - p) % 2 ^ j), Nat.mod_mod,
        ← Nat.add_mod]
    have e4 : (n - p) % 2 ^ j = t := by
      have := Nat.ModEq.add_left_cancel' p (show p + t ≡ p + (n - p) % 2 ^ j [MOD 2 ^ j] from e3)
      unfold Nat.ModEq at this
      rw [Nat.mod_mod, Nat.mod_eq_of_lt ht] at this; exact this.symm
    rw [hnp] at e4
    obtain ⟨d, hd⟩ := hq
    rw [hd, mul_assoc, Nat.mul_add_mod] at e4
    exact e4
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show l - j + j = l by omega]; exact hr
  · rw [hnp]; congr 1; have := Nat.div_add_mod r (2 ^ j); rw [hrmod] at this; omega
  · rw [hnp, E4.wt_two_pow_mul_add l s r hr]
    have e : r = 2 ^ j * (r / 2 ^ j) + t := by have := Nat.div_add_mod r (2 ^ j); rw [hrmod] at this; omega
    have hw : E4.wt r = E4.wt (r / 2 ^ j) + E4.wt t := by
      conv_lhs => rw [e]
      exact E4.wt_two_pow_mul_add j _ t ht
    omega

/-- **A rich pair contains a prime with few ones in `n − p`.** -/
lemma rich_pair (n l j s t : ℕ) (α : ℝ) (hjl : j ≤ l) (ht : t < 2 ^ j) (hfit : 2 ^ l * (s + 1) ≤ n)
    (hα1 : 1 / 2 ≤ α) (hα2 : α < 1)
    (hrich : Real.exp ((l - j : ℕ) * Real.binEntropy α) < ((pairPrimes n l j s t).card : ℝ)) :
    ∃ p ∈ pairPrimes n l j s t, (E4.wt (n - p) : ℝ) ≤ E4.wt s + E4.wt t + α * (l - j : ℕ) := by
  classical
  set m := l - j
  set k := ⌊α * m⌋₊
  set ρ : ℕ → ℕ := fun p => (n - p - 2 ^ l * s) / 2 ^ j
  set Bd := (pairPrimes n l j s t).filter (fun p => k < E4.wt (ρ p))
  have hinj : Set.InjOn ρ Bd := by
    intro p hp p' hp' he
    simp only [Bd, coe_filter, mem_filter] at hp hp'
    have h1 := (pair_decomp n l j s t p hjl ht hfit hp.1).2.1
    have h2 := (pair_decomp n l j s t p' hjl ht hfit hp'.1).2.1
    simp only [ρ] at he
    rw [he] at h1
    have hp1 : p ≤ n := by
      have := hp.1; simp only [pairPrimes, mem_filter, mem_Ioc] at this; omega
    have hp2 : p' ≤ n := by
      have := hp'.1; simp only [pairPrimes, mem_filter, mem_Ioc] at this; omega
    omega
  have hmaps : ∀ p ∈ Bd, ρ p ∈ (range (2 ^ m)).filter (fun r => k < E4.wt r) := by
    intro p hp
    simp only [Bd, mem_filter] at hp
    simp only [mem_filter, mem_range]
    exact ⟨(pair_decomp n l j s t p hjl ht hfit hp.1).1, hp.2⟩
  have hc1 := card_le_card_of_injOn _ hmaps hinj
  rw [E4.card_wt_gt] at hc1
  have hfilt : (range (m + 1)).filter (fun j => k < j) = (range (m + 1)).filter (fun j : ℕ => α * m < j) := by
    apply filter_congr; intro i _
    exact Nat.floor_lt (by positivity)
  rw [hfilt] at hc1
  have hsum := E4.sum_choose_gt_le m α hα1 hα2
  have hBd : (Bd.card : ℝ) ≤ Real.exp (m * Real.binEntropy α) := by
    calc (Bd.card : ℝ) ≤ ((∑ i ∈ (range (m + 1)).filter (fun i : ℕ => α * m < i), m.choose i : ℕ) : ℝ) := by
          exact_mod_cast hc1
      _ = ∑ i ∈ (range (m + 1)).filter (fun i : ℕ => α * m < i), (m.choose i : ℝ) := by push_cast; rfl
      _ ≤ _ := hsum
  have hlt : Bd.card < (pairPrimes n l j s t).card := by
    have : (Bd.card : ℝ) < ((pairPrimes n l j s t).card : ℝ) := lt_of_le_of_lt hBd hrich
    exact_mod_cast this
  obtain ⟨p, hp, hpB⟩ : ∃ p ∈ pairPrimes n l j s t, p ∉ Bd := by
    by_contra hc; push Not at hc
    exact absurd (card_le_card (fun x hx => hc x hx)) (by omega)
  simp only [Bd, mem_filter, not_and, not_lt] at hpB
  have hk := hpB hp
  refine ⟨p, hp, ?_⟩
  rw [(pair_decomp n l j s t p hjl ht hfit hp).2.2]
  push_cast
  have : (E4.wt (ρ p) : ℝ) ≤ α * m := le_trans (by exact_mod_cast hk) (Nat.floor_le (by positivity))
  simp only [ρ] at this
  linarith

end E5.Refined

namespace E5.Refined

open Finset Real Filter

lemma log_le_two_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have hs : 0 < √x := Real.sqrt_pos.2 hx
  have h1 : Real.log x = 2 * Real.log (√x) := by
    rw [← Real.log_rpow hs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hx.le]
  have h2 : Real.log (√x) ≤ √x - 1 := Real.log_le_sub_one_of_pos hs
  linarith

/-- the asymptotic conditions -/
lemma eventually_refined (c₁ c₀ a κ₂ ε b d1 d2 : ℝ) (hc₁ : 0 < c₁) (hc₀ : 0 < c₀) (ha : 0 < a) (hκ₂ : 0 < κ₂)
    (hε : 0 < ε) (hd1 : 0 < d1) (hd2 : 0 < d2) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      2 * Real.log ((L : ℝ) + 1) + 5 * Real.log 2 < c₁ * L ∧
      (L : ℝ) < c₀ * Real.exp ((a * L - 2) * κ₂) ∧ b ≤ ε * L ∧ d1 ≤ L ∧ d2 ≤ L := by
  set B : ℝ := 144 / c₁ ^ 2 + 8 / c₁ + 4 / a + 8 / (c₀ * (a * κ₂) ^ 2) + |b| / ε + d1 + d2 + 2
  refine ⟨⌈B⌉₊, fun L hL => ?_⟩
  have hB := Nat.le_ceil B
  have hLB : B ≤ L := le_trans hB (by exact_mod_cast hL)
  have t1 : 0 ≤ 144 / c₁ ^ 2 := by positivity
  have t2 : 0 ≤ 8 / c₁ := by positivity
  have t3 : 0 ≤ 4 / a := by positivity
  have t4 : 0 ≤ 8 / (c₀ * (a * κ₂) ^ 2) := by positivity
  have t5 : 0 ≤ |b| / ε := by positivity
  have hL2 : (2 : ℝ) ≤ L := by simp only [B] at hLB; linarith
  have hL0 : (0 : ℝ) < L := by linarith
  refine ⟨?_, ?_, ?_, by simp only [B] at hLB; linarith, by simp only [B] at hLB; linarith⟩
  · have hl := log_le_two_sqrt ((L : ℝ) + 1) (by linarith)
    have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hs : √((L : ℝ) + 1) ≤ 2 * √(L : ℝ) := by
      rw [show (2 : ℝ) * √(L : ℝ) = √(4 * L) by rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h144 : 144 / c₁ ^ 2 ≤ L := by simp only [B] at hLB; linarith
    have h8 : 8 / c₁ ≤ L := by simp only [B] at hLB; linarith
    have hsq : 12 / c₁ ≤ √(L : ℝ) := by
      rw [Real.le_sqrt (by positivity) hL0.le, div_pow]; norm_num at h144 ⊢; linarith
    have hs0 : 0 ≤ √(L : ℝ) := Real.sqrt_nonneg _
    have hss : √(L : ℝ) * √(L : ℝ) = L := Real.mul_self_sqrt hL0.le
    have k1 : 12 ≤ c₁ * √(L : ℝ) := by rw [div_le_iff₀ hc₁] at hsq; linarith
    have k2 : 12 * √(L : ℝ) ≤ c₁ * L := by nlinarith
    have k3 : 8 ≤ c₁ * L := by rw [div_le_iff₀ hc₁] at h8; linarith
    nlinarith
  · have h4 : 4 / a ≤ L := by simp only [B] at hLB; linarith
    rw [div_le_iff₀ ha] at h4
    have hx : a * L * κ₂ / 2 ≤ (a * L - 2) * κ₂ := by nlinarith
    have hx0 : 0 ≤ (a * L - 2) * κ₂ := le_trans (by positivity) hx
    have he := Real.quadratic_le_exp_of_nonneg hx0
    have hsq : (a * L * κ₂ / 2) ^ 2 ≤ ((a * L - 2) * κ₂) ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    have h8 : 8 / (c₀ * (a * κ₂) ^ 2) < L := by simp only [B] at hLB; linarith
    rw [div_lt_iff₀ (by positivity)] at h8
    have : (L : ℝ) < c₀ * (((a * L - 2) * κ₂) ^ 2 / 2) := by nlinarith
    nlinarith
  · have : |b| / ε ≤ L := by simp only [B] at hLB; linarith
    rw [div_le_iff₀ hε] at this; linarith [le_abs_self b]

end E5.Refined

namespace E5.Refined

open Finset Real Filter

/-- `C(N, ⌊cN⌋) ≥ exp(N H(c''))/(N+1)` for `c'' ≤ ⌊cN⌋/N`, `c ≤ 1/2` -/
lemma choose_floor_ge (N : ℕ) (c c'' : ℝ) (hN : 1 ≤ N) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) (hc''0 : 0 ≤ c'')
    (hc'' : c'' ≤ (⌊c * N⌋₊ : ℝ) / N) :
    Real.exp (N * Real.binEntropy c'') / (N + 1) ≤ (N.choose ⌊c * N⌋₊ : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : (⌊c * N⌋₊ : ℝ) ≤ c * N := Nat.floor_le (by positivity)
  have hkN : ⌊c * N⌋₊ ≤ N := by
    have : (⌊c * N⌋₊ : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hratio : (⌊c * N⌋₊ : ℝ) / N ≤ 2⁻¹ := by rw [div_le_iff₀ hNr]; nlinarith
  have hmono : Real.binEntropy c'' ≤ Real.binEntropy ((⌊c * N⌋₊ : ℝ) / N) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hc''0, by linarith⟩ ⟨by positivity, hratio⟩ hc''
  refine le_trans ?_ (E4.choose_ge N _ hkN)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hmono hNr.le)

set_option maxHeartbeats 4000000 in
/-- **Proposition 6.12 (counting part).** For feasible `(ϑ, κ, u, γ, η)` and the poor-pair count
(the proposition's GRH premise), for every `ε > 0` and all large `n` there is a prime `p ≤ n` with
`wt(n − p) ≤ (u(1−ϑ) + (1/2+η)(ϑ−κ) + γκ + ε) log₂ n`. -/
theorem refined_method (ϑ κ u γ η : ℝ) (hF : RefFeasible ϑ κ u γ η) (hP : PoorPairs ϑ κ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      (E4.wt (n - p) : ℝ) ≤ (refCost ϑ κ u γ η + ε) * Nat.log 2 n := by
  classical
  obtain ⟨hκ0, hκϑ, hϑ, hu0, hu1, hγ0, hγ1, hη, hfeas⟩ := hF
  obtain ⟨c₀, hc₀, hPP⟩ := hP
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set H := Real.binEntropy
  set δ₀ := (1 - ϑ) * E4.H2 u + κ * E4.H2 γ - (1 - 2 * ϑ + 2 * κ)
  have hδ₀ : 0 < δ₀ := by simp only [δ₀]; linarith
  set τ := δ₀ * Real.log 2 / 4
  have hτ : 0 < τ := by positivity
  -- continuity of `H` at `u` and at `γ`
  obtain ⟨ρu, hρu, hu⟩ := Metric.continuousAt_iff.1 (Real.binEntropy_continuous.continuousAt (x := u)) τ hτ
  obtain ⟨ργ, hργ, hγ⟩ := Metric.continuousAt_iff.1 (Real.binEntropy_continuous.continuousAt (x := γ)) τ hτ
  set δ₁ := min (min ρu ργ) 1 / 2
  have hδ₁ : 0 < δ₁ := by simp only [δ₁]; positivity
  have hδ₁u : δ₁ < ρu := by simp only [δ₁]; have := min_le_left (min ρu ργ) 1; have := min_le_left ρu ργ; linarith
  have hδ₁γ : δ₁ < ργ := by simp only [δ₁]; have := min_le_left (min ρu ργ) 1; have := min_le_right ρu ργ; linarith
  have hδ₁1 : δ₁ ≤ 1 / 2 := by simp only [δ₁]; have := min_le_right (min ρu ργ) 1; linarith
  set u'' := max (u - δ₁) 0
  set γ'' := max (γ - δ₁) 0
  have hHu : H u - τ < H u'' := by
    have := hu (x := u'') (by
      rw [Real.dist_eq]; simp only [u'']
      rcases le_total (u - δ₁) 0 with h | h
      · rw [max_eq_right h, zero_sub, abs_neg, abs_of_nonneg hu0.le]; linarith
      · rw [max_eq_left h, show u - δ₁ - u = -δ₁ by ring, abs_neg, abs_of_pos hδ₁]; exact hδ₁u)
    rw [Real.dist_eq] at this; have := (abs_lt.1 this).1; simp only [H]; linarith
  have hHγ : H γ - τ < H γ'' := by
    have := hγ (x := γ'') (by
      rw [Real.dist_eq]; simp only [γ'']
      rcases le_total (γ - δ₁) 0 with h | h
      · rw [max_eq_right h, zero_sub, abs_neg, abs_of_nonneg hγ0]; linarith
      · rw [max_eq_left h, show γ - δ₁ - γ = -δ₁ by ring, abs_neg, abs_of_pos hδ₁]; exact hδ₁γ)
    rw [Real.dist_eq] at this; have := (abs_lt.1 this).1; simp only [H]; linarith
  have hH0u : 0 ≤ H u'' := Real.binEntropy_nonneg (le_max_right _ _) (by simp only [u'']; apply max_le <;> linarith)
  have hH0γ : 0 ≤ H γ'' := Real.binEntropy_nonneg (le_max_right _ _) (by simp only [γ'']; apply max_le <;> linarith)
  have hHu2 : H u'' ≤ Real.log 2 := Real.binEntropy_le_log_two
  have hHγ2 : H γ'' ≤ Real.log 2 := Real.binEntropy_le_log_two
  -- the margin in nats: `(1−ϑ)H(u'') + κH(γ'') ≥ log 2 (1 − 2ϑ + 2κ + 3δ₀/4)`
  have hmargin : Real.log 2 * (1 - 2 * ϑ + 2 * κ + 3 * δ₀ / 4) ≤ (1 - ϑ) * H u'' + κ * H γ'' := by
    have e : (1 - ϑ) * E4.H2 u + κ * E4.H2 γ = ((1 - ϑ) * H u + κ * H γ) / Real.log 2 := by
      simp only [E4.H2, H]; field_simp
    have h1 : Real.log 2 * (1 - 2 * ϑ + 2 * κ + δ₀) = (1 - ϑ) * H u + κ * H γ := by
      have : 1 - 2 * ϑ + 2 * κ + δ₀ = ((1 - ϑ) * H u + κ * H γ) / Real.log 2 := by simp only [δ₀]; rw [← e]; ring
      rw [this]; field_simp
    have h2 : (1 - ϑ) * (H u - τ) + κ * (H γ - τ) ≤ (1 - ϑ) * H u'' + κ * H γ'' := by
      have := mul_le_mul_of_nonneg_left hHu.le (show 0 ≤ 1 - ϑ by linarith)
      have := mul_le_mul_of_nonneg_left hHγ.le hκ0.le
      linarith
    have h3 : (1 - ϑ + κ) * τ ≤ τ := by
      have : 1 - ϑ + κ ≤ 1 := by linarith
      nlinarith
    have e4 : (1 - ϑ) * (H u - τ) + κ * (H γ - τ) = (1 - ϑ) * H u + κ * H γ - (1 - ϑ + κ) * τ := by ring
    have e5 : Real.log 2 * (1 - 2 * ϑ + 2 * κ + 3 * δ₀ / 4) = Real.log 2 * (1 - 2 * ϑ + 2 * κ + δ₀) - τ := by
      simp only [τ]; ring
    rw [e5]
    linarith
  -- the heavy-residue rate
  set η' := min η (1 / 4)
  have hη' : 0 < η' := lt_min hη (by norm_num)
  set α := 1 / 2 + η'
  have hα1 : α < 1 := by have := min_le_right η (1 / 4); simp only [α]; linarith
  have hαh : 1 / 2 ≤ α := by simp only [α]; linarith
  have hαη : α ≤ 1 / 2 + η := by have := min_le_left η (1 / 4); simp only [α]; linarith
  set κ₂ := Real.log 2 - H α
  have hκ₂ : 0 < κ₂ := by
    have : H α < Real.log 2 := Real.binEntropy_lt_log_two.2 (by simp only [α]; intro h; linarith)
    simp only [κ₂]; linarith
  -- the asymptotic conditions
  have h1ϑ' : 0 < 1 - ϑ := by linarith
  obtain ⟨L₀, hL₀⟩ := eventually_refined (δ₀ * Real.log 2 / 2) c₀ (ϑ - κ) κ₂ ε (1 / 2 + η)
    (1 / δ₁ / (1 - ϑ) + 5 / (1 - ϑ)) (1 / δ₁ / κ + 2 / κ) (by positivity) hc₀ (by linarith) hκ₂ hε
    (add_pos (div_pos (div_pos one_pos hδ₁) h1ϑ') (div_pos (by norm_num) h1ϑ'))
    (add_pos (div_pos (div_pos one_pos hδ₁) hκ0) (div_pos (by norm_num) hκ0))
  filter_upwards [hPP (δ₀ / 4) (by positivity), eventually_ge_atTop (2 ^ L₀)] with n hpoor hn
  set L := Nat.log 2 n
  have hLL₀ : L₀ ≤ L := Nat.le_log_of_pow_le (by norm_num) hn
  obtain ⟨hA, hB, hC, hD1, hD2⟩ := hL₀ L hLL₀
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
  have hnL : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hLr : (0 : ℝ) < L := by
    have : 0 < 1 / δ₁ / κ + 2 / κ := add_pos (div_pos (div_pos one_pos hδ₁) hκ0) (div_pos (by norm_num) hκ0)
    linarith
  set l := ⌊ϑ * L⌋₊
  set j := ⌊κ * L⌋₊
  set L' := ⌊(1 - ϑ) * L⌋₊ - 3
  have hfl := Nat.floor_le (show 0 ≤ ϑ * L from mul_nonneg (by linarith) hLr.le)
  have hfl2 := Nat.lt_floor_add_one (ϑ * L)
  have hfj := Nat.floor_le (show 0 ≤ κ * L from mul_nonneg hκ0.le hLr.le)
  have hfj2 := Nat.lt_floor_add_one (κ * L)
  have hfL := Nat.floor_le (show 0 ≤ (1 - ϑ) * L by nlinarith)
  have hfL2 := Nat.lt_floor_add_one ((1 - ϑ) * L)
  have hjl : j ≤ l := Nat.floor_le_floor (by nlinarith)
  have h1ϑ : 0 < 1 - ϑ := by linarith
  -- `L' ≥ 1/δ₁ + 1`, `j ≥ 1/δ₁ + 1`
  have hL'big : 1 / δ₁ + 1 ≤ (L' : ℝ) := by
    have h5 : 1 / δ₁ + 5 ≤ (1 - ϑ) * L := by
      have : (1 / δ₁ / (1 - ϑ) + 5 / (1 - ϑ)) * (1 - ϑ) = 1 / δ₁ + 5 := by field_simp
      nlinarith
    have : (⌊(1 - ϑ) * L⌋₊ : ℝ) ≥ 1 / δ₁ + 4 := by linarith
    have hδpos : 0 < 1 / δ₁ := by positivity
    have hge : 3 ≤ ⌊(1 - ϑ) * L⌋₊ := by
      have h3r : (3 : ℝ) ≤ ⌊(1 - ϑ) * L⌋₊ := by linarith
      exact_mod_cast h3r
    simp only [L']; rw [Nat.cast_sub hge]; push_cast; linarith
  have hjbig : 1 / δ₁ + 1 ≤ (j : ℝ) := by
    have h2 : 1 / δ₁ + 2 ≤ κ * L := by
      have : (1 / δ₁ / κ + 2 / κ) * κ = 1 / δ₁ + 2 := by field_simp
      nlinarith
    linarith
  have hδinv : 1 ≤ 1 / δ₁ := by rw [le_div_iff₀ hδ₁]; linarith
  have hL'1r : (1 : ℝ) ≤ L' := by linarith
  have hL'1 : 1 ≤ L' := by exact_mod_cast hL'1r
  have hj1r : (1 : ℝ) ≤ j := by linarith
  have hj1 : 1 ≤ j := by exact_mod_cast hj1r
  have hL'r : (L' : ℝ) ≤ (1 - ϑ) * L - 3 := by
    have hge : 3 ≤ ⌊(1 - ϑ) * L⌋₊ := by omega
    simp only [L']; rw [Nat.cast_sub hge]; push_cast; linarith
  have hL'r2 : (1 - ϑ) * L - 4 ≤ (L' : ℝ) := by
    have hge : 3 ≤ ⌊(1 - ϑ) * L⌋₊ := by omega
    simp only [L']; rw [Nat.cast_sub hge]; push_cast; linarith
  -- the window fit: `2^l 2^{L'} ≤ n`
  have hlL : l + L' ≤ L := by
    have : (l : ℝ) + L' ≤ L := by linarith
    exact_mod_cast this
  have hfit : ∀ s < 2 ^ L', 2 ^ l * (s + 1) ≤ n := by
    intro s hs
    calc 2 ^ l * (s + 1) ≤ 2 ^ l * 2 ^ L' := Nat.mul_le_mul_left _ hs
      _ = 2 ^ (l + L') := by rw [pow_add]
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hlL
      _ ≤ n := hnL
  -- the families
  set ks := ⌊u * L'⌋₊
  set kt := ⌊γ * j⌋₊
  set S' := (range (2 ^ L')).filter (fun s => E4.wt s = ks)
  set Tt := (range (2 ^ j)).filter (fun t => E4.wt t = kt)
  have hS' : (S'.card : ℝ) = L'.choose ks := by exact_mod_cast E4.card_wt_eq L' ks
  have hT' : (Tt.card : ℝ) = j.choose kt := by exact_mod_cast E4.card_wt_eq j kt
  have hrat : ∀ (N : ℕ) (c : ℝ), 0 ≤ c → (1 / δ₁ + 1 ≤ (N : ℝ)) → max (c - δ₁) 0 ≤ (⌊c * N⌋₊ : ℝ) / N := by
    intro N c hc hN
    have hNr : (0 : ℝ) < N := by linarith
    apply max_le _ (by positivity)
    rw [le_div_iff₀ hNr]
    have := Nat.lt_floor_add_one (c * N)
    have h1 : 1 ≤ δ₁ * N := by
      have := mul_le_mul_of_nonneg_left hN hδ₁.le
      have e : δ₁ * (1 / δ₁ + 1) = 1 + δ₁ := by field_simp
      linarith
    nlinarith
  have hSc := choose_floor_ge L' u u'' hL'1 hu0.le hu1 (le_max_right _ _) (hrat L' u hu0.le hL'big)
  have hTc := choose_floor_ge j γ γ'' hj1 hγ0 hγ1 (le_max_right _ _) (hrat j γ hγ0 hjbig)
  -- the number of pairs beats the poor pairs
  have hpairs : (2 : ℝ) ^ ((1 - 2 * ϑ + 2 * κ + δ₀ / 4) * L) < ((S' ×ˢ Tt).card : ℝ) := by
    rw [card_product]; push_cast; rw [hS', hT']
    have hprod : Real.exp (L' * H u'') / (L' + 1) * (Real.exp (j * H γ'') / (j + 1)) ≤
        (L'.choose ks : ℝ) * (j.choose kt : ℝ) := mul_le_mul hSc hTc (by positivity) (by positivity)
    refine lt_of_lt_of_le ?_ hprod
    have hL'L : (L' : ℝ) + 1 ≤ L + 1 := by linarith
    have hjL : (j : ℝ) + 1 ≤ L + 1 := by nlinarith
    have hexp : Real.exp (L' * H u'') * Real.exp (j * H γ'') ≥
        Real.exp (L * Real.log 2 * (1 - 2 * ϑ + 2 * κ + 3 * δ₀ / 4) - 5 * Real.log 2) := by
      rw [← Real.exp_add, ge_iff_le, Real.exp_le_exp]
      have a1 : ((1 - ϑ) * L - 4) * H u'' ≤ L' * H u'' := mul_le_mul_of_nonneg_right hL'r2 hH0u
      have a2 : (κ * L - 1) * H γ'' ≤ j * H γ'' := mul_le_mul_of_nonneg_right (by linarith) hH0γ
      have a3 : L * (Real.log 2 * (1 - 2 * ϑ + 2 * κ + 3 * δ₀ / 4)) ≤ L * ((1 - ϑ) * H u'' + κ * H γ'') :=
        mul_le_mul_of_nonneg_left hmargin hLr.le
      nlinarith
    have hdenom : ((L' : ℝ) + 1) * (j + 1) ≤ ((L : ℝ) + 1) ^ 2 := by
      rw [sq]; exact mul_le_mul hL'L hjL (by positivity) (by positivity)
    rw [div_mul_div_comm, lt_div_iff₀ (by positivity)]
    have hrp : (2 : ℝ) ^ ((1 - 2 * ϑ + 2 * κ + δ₀ / 4) * L) = Real.exp ((1 - 2 * ϑ + 2 * κ + δ₀ / 4) * L * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
    rw [hrp]
    have hlogL : ((L : ℝ) + 1) ^ 2 = Real.exp (2 * Real.log ((L : ℝ) + 1)) := by
      rw [show 2 * Real.log ((L : ℝ) + 1) = Real.log (((L : ℝ) + 1) ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    calc Real.exp ((1 - 2 * ϑ + 2 * κ + δ₀ / 4) * L * Real.log 2) * (((L' : ℝ) + 1) * (j + 1))
        ≤ Real.exp ((1 - 2 * ϑ + 2 * κ + δ₀ / 4) * L * Real.log 2) * ((L : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hdenom (by positivity)
      _ = Real.exp ((1 - 2 * ϑ + 2 * κ + δ₀ / 4) * L * Real.log 2 + 2 * Real.log ((L : ℝ) + 1)) := by
          rw [hlogL, ← Real.exp_add]
      _ < Real.exp (L * Real.log 2 * (1 - 2 * ϑ + 2 * κ + 3 * δ₀ / 4) - 5 * Real.log 2) := by
          rw [Real.exp_lt_exp]; nlinarith
      _ ≤ _ := hexp
  -- a rich pair
  set poor := (((range (2 ^ L')) ×ˢ (range (2 ^ j))).filter
      (fun st => ((pairPrimes n l j st.1 st.2).card : ℝ) < c₀ * 2 ^ (l - j) / L))
  have hpoor' : (poor.card : ℝ) ≤ (2 : ℝ) ^ ((1 - 2 * ϑ + 2 * κ + δ₀ / 4) * L) := hpoor
  obtain ⟨⟨s, t⟩, hst, hrich⟩ : ∃ st ∈ S' ×ˢ Tt, st ∉ poor := by
    by_contra hc; push Not at hc
    have := card_le_card (fun x hx => hc x hx)
    have : ((S' ×ˢ Tt).card : ℝ) ≤ poor.card := by exact_mod_cast this
    linarith
  simp only [mem_product, S', Tt, mem_filter, mem_range] at hst
  obtain ⟨⟨hs, hws⟩, ⟨ht, hwt⟩⟩ := hst
  simp only [poor, mem_filter, mem_product, mem_range, not_and, not_lt] at hrich
  have hrich' := hrich ⟨hs, ht⟩
  -- the heavy residues are fewer than the primes of the pair
  have hm : ((l - j : ℕ) : ℝ) ≥ (ϑ - κ) * L - 1 := by rw [Nat.cast_sub hjl]; linarith
  have hheavy : Real.exp ((l - j : ℕ) * H α) < ((pairPrimes n l j s t).card : ℝ) := by
    refine lt_of_lt_of_le ?_ hrich'
    rw [lt_div_iff₀ hLr]
    have e : (2 : ℝ) ^ (l - j) = Real.exp ((l - j : ℕ) * H α) * Real.exp ((l - j : ℕ) * κ₂) := by
      rw [← Real.exp_add, show ((l - j : ℕ) : ℝ) * H α + (l - j : ℕ) * κ₂ = (l - j : ℕ) * Real.log 2 by
        simp only [κ₂]; ring, ← Real.log_rpow (by norm_num), Real.exp_log (by positivity), Real.rpow_natCast]
    rw [e]
    have hB' : (L : ℝ) < c₀ * Real.exp (((l - j : ℕ) : ℝ) * κ₂) := by
      refine lt_of_lt_of_le hB (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc₀.le)
      exact mul_le_mul_of_nonneg_right (by linarith) hκ₂.le
    have hpos := Real.exp_pos ((l - j : ℕ) * H α)
    nlinarith
  obtain ⟨p, hp, hwp⟩ := rich_pair n l j s t α hjl ht (hfit s hs) hαh hα1 hheavy
  simp only [pairPrimes, mem_filter, mem_Ioc] at hp
  refine ⟨p, hp.2.1, by omega, ?_⟩
  -- the cost
  have hks : (ks : ℝ) ≤ u * L' := Nat.floor_le (by positivity)
  have hkt : (kt : ℝ) ≤ γ * j := Nat.floor_le (by positivity)
  have hws' : (E4.wt s : ℝ) = ks := by exact_mod_cast hws
  have hwt' : (E4.wt t : ℝ) = kt := by exact_mod_cast hwt
  have hm2 : ((l - j : ℕ) : ℝ) ≤ (ϑ - κ) * L + 1 := by rw [Nat.cast_sub hjl]; linarith
  have hm0 : (0 : ℝ) ≤ ((l - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have e1 : u * L' ≤ u * ((1 - ϑ) * L) := mul_le_mul_of_nonneg_left (by linarith) hu0.le
  have e2 : γ * j ≤ γ * (κ * L) := mul_le_mul_of_nonneg_left hfj hγ0
  have e3 : α * ((l - j : ℕ) : ℝ) ≤ (1 / 2 + η) * ((ϑ - κ) * L + 1) :=
    mul_le_mul hαη hm2 hm0 (by linarith)
  unfold refCost
  nlinarith

end E5.Refined

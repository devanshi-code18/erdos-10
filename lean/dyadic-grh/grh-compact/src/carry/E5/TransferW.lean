import E5.Transfer
import E5.Vendor.E4Entropy

/-!
# Theorem 6.10, consequence: `f(n) ≤ ((1−c)/2 + o(1)) log₂ n`

One run `T = [1, t]`, `t = ⌊c(L−1)⌋ − 3`, with `v = 0`. On the free positions `F = [t+1, L−3]` the map
`p ↦ ((n−p)_i)_{i∈F}` is injective on the cylinder (the borrow rule), so all but
`Σ_{j > α|F|} C(|F|, j) ≤ exp(|F| h(α))` of its members have at most `α|F|` ones on `F` (`α = 1/2 + η`),
while its primes number `≫ 2^{|F|}/L`.
-/

namespace E5.Transfer

open Finset

/-- **Injectivity on the free positions** (Lemma barriers-borrow): two `p, p' ≤ n` below `2^M` that agree
off `F` and give the same digits of `n − p` on `F` are equal. -/
theorem free_inj (n M : ℕ) (F : Finset ℕ) (p p' : ℕ) (hp : p < 2 ^ M) (hp' : p' < 2 ^ M)
    (hpn : p ≤ n) (hpn' : p' ≤ n) (hoff : ∀ i, i < M → i ∉ F → p.testBit i = p'.testBit i)
    (hF : ∀ i ∈ F, (n - p).testBit i = (n - p').testBit i) : p = p' := by
  classical
  by_contra hne
  have hex : ∃ i, p.testBit i ≠ p'.testBit i := by
    by_contra h; push Not at h; exact hne (Nat.eq_of_testBit_eq h)
  set i₀ := Nat.find hex
  have hi₀ : p.testBit i₀ ≠ p'.testBit i₀ := Nat.find_spec hex
  have hlow : ∀ j < i₀, p.testBit j = p'.testBit j := fun j hj => by
    have := Nat.find_min hex hj; push Not at this; exact this
  have hiM : i₀ < M := by
    by_contra h; push Not at h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) h)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hp' (Nat.pow_le_pow_right (by norm_num) h))] at hi₀
    exact hi₀ rfl
  have hiF : i₀ ∈ F := by
    by_contra h; exact hi₀ (hoff i₀ hiM h)
  have hmod : p % 2 ^ i₀ = p' % 2 ^ i₀ := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hj : j < i₀
    · simp [hj, hlow j hj]
    · simp [hj]
  have hb : bor n p i₀ = bor n p' i₀ := by unfold bor; rw [hmod]
  have := hF i₀ hiF
  rw [testBit_sub n p i₀ hpn, testBit_sub n p' i₀ hpn', hb] at this
  apply hi₀
  cases h1 : p.testBit i₀ <;> cases h2 : p'.testBit i₀ <;> cases n.testBit i₀ <;> cases bor n p' i₀ <;>
    simp_all

/-- the digits of `n − p` on `[s, s+d)` as a number -/
def blk (s d r : ℕ) : ℕ := r / 2 ^ s % 2 ^ d

lemma testBit_blk (s d r j : ℕ) (hj : j < d) : (blk s d r).testBit j = r.testBit (j + s) := by
  unfold blk; rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]; simp [hj]

/-- `wt r ≤ wt(r mod 2^s) + wt(blk) + wt(r / 2^{s+d})` (an equality) -/
lemma wt_split (s d r : ℕ) :
    E4.wt r = E4.wt (r % 2 ^ s) + E4.wt (blk s d r) + E4.wt (r / 2 ^ (s + d)) := by
  have e1 := Nat.mod_add_div r (2 ^ s)
  have e2 := Nat.mod_add_div (r / 2 ^ s) (2 ^ d)
  rw [Nat.div_div_eq_div_mul, ← pow_add] at e2
  have h1 : E4.wt r = E4.wt (r / 2 ^ s) + E4.wt (r % 2 ^ s) := by
    conv_lhs => rw [← e1]
    rw [add_comm]; exact E4.wt_two_pow_mul_add s _ _ (Nat.mod_lt _ (by positivity))
  have h2 : E4.wt (r / 2 ^ s) = E4.wt (r / 2 ^ (s + d)) + E4.wt (blk s d r) := by
    conv_lhs => rw [← e2]
    rw [add_comm]; exact E4.wt_two_pow_mul_add d _ _ (Nat.mod_lt _ (by positivity))
  rw [h1, h2]; ring

end E5.Transfer

namespace E5.Transfer

open Finset

/-- the asymptotic conditions on `L` -/
lemma eventually_L (c δ κ α : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 < δ) (hκ : 0 < κ) (hα0 : 0 ≤ α)
    (hαδ : α ≤ 1 / 2 + δ / 2) :
    ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L →
      (∀ d : ℝ, (1 - c) * (L - 1) - 2 ≤ d → (L - 1 : ℝ) * Real.log 2 < Real.exp (d * κ)) ∧
      (5 ≤ c * (L - 1)) ∧ (2 ≤ L) ∧
      (∀ d : ℝ, d ≤ (1 - c) * (L - 1) + 2 → 3 + α * d ≤ ((1 - c) / 2 + δ) * (L - 1)) := by
  set a := (1 - c) / 2
  have ha : 0 < a := by simp only [a]; linarith
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set B : ℝ := 4 / (1 - c) + 2 * Real.log 2 / (a * κ) ^ 2 + 5 / c + 2 * (3 + 2 * α) / δ
  refine ⟨⌈B⌉₊ + 2, fun L hL => ?_⟩
  have hL' : ((⌈B⌉₊ + 2 : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
  have hceil := Nat.le_ceil B
  push_cast at hL'
  set X : ℝ := (L - 1 : ℝ)
  have hX : B + 1 ≤ X := by show B + 1 ≤ (L : ℝ) - 1; linarith
  have h1 : 0 ≤ 4 / (1 - c) := by apply div_nonneg (by norm_num); linarith
  have h2 : 0 ≤ 2 * Real.log 2 / (a * κ) ^ 2 := by positivity
  have h3 : 0 ≤ 5 / c := by positivity
  have h4 : 0 ≤ 2 * (3 + 2 * α) / δ := by positivity
  have hX0 : 0 < X := by simp only [B] at hX; linarith
  refine ⟨fun d hd => ?_, ?_, ?_, fun d hd => ?_⟩
  · -- `d ≥ aX`
    have hX4 : 4 / (1 - c) ≤ X := by simp only [B] at hX; linarith
    have hda : a * X ≤ d := by
      rw [div_le_iff₀ (by linarith)] at hX4
      simp only [a]; nlinarith
    have hd0 : 0 ≤ d := le_trans (by positivity) hda
    have hy : 0 ≤ d * κ := mul_nonneg hd0 hκ.le
    have hexp := Real.quadratic_le_exp_of_nonneg hy
    have hXl : 2 * Real.log 2 / (a * κ) ^ 2 < X := by simp only [B] at hX; linarith
    rw [div_lt_iff₀ (by positivity)] at hXl
    have hdk : a * X * κ ≤ d * κ := mul_le_mul_of_nonneg_right hda hκ.le
    have hsq : (a * X * κ) ^ 2 ≤ (d * κ) ^ 2 := pow_le_pow_left₀ (by positivity) hdk 2
    have : X * Real.log 2 < (d * κ) ^ 2 / 2 := by
      have e : (a * X * κ) ^ 2 = X * (X * (a * κ) ^ 2) := by ring
      nlinarith
    nlinarith
  · have : 5 / c ≤ X := by simp only [B] at hX; linarith
    rw [div_le_iff₀ hc0] at this; linarith
  · have : (1 : ℝ) ≤ X := by simp only [B] at hX; linarith
    have : (2 : ℝ) ≤ L := by simp only [X] at this; linarith
    exact_mod_cast this
  · have hX5 : 2 * (3 + 2 * α) / δ ≤ X := by simp only [B] at hX; linarith
    rw [div_le_iff₀ hδ] at hX5
    have hαc : α * (1 - c) ≤ (1 - c) / 2 + δ / 2 := by nlinarith
    have : α * d ≤ α * ((1 - c) * X + 2) := mul_le_mul_of_nonneg_left hd hα0
    have h6 := mul_le_mul_of_nonneg_right hαc hX0.le
    have e : α * ((1 - c) * X + 2) = α * (1 - c) * X + 2 * α := by ring
    have ha' : a = (1 - c) / 2 := rfl
    have e2 : ((1 - c) / 2 + δ / 2) * X = (1 - c) / 2 * X + δ / 2 * X := by ring
    have e3 : (a + δ) * X = (1 - c) / 2 * X + δ * X := by rw [ha']; ring
    have e4 : X * δ = δ * X := by ring
    rw [e3]
    linarith

end E5.Transfer

namespace E5.Transfer

open Finset

lemma helpers_Icc (t : ℕ) : helpers (Icc 1 t) = ∅ := by
  unfold helpers
  rw [image_eq_empty, filter_eq_empty_iff]
  intro s hs ⟨h2, h3⟩
  apply h3; simp only [mem_Icc] at hs ⊢; omega

set_option maxHeartbeats 2000000 in
/-- **Theorem 6.10, consequence.** If `c ∈ (0,1)` is admissible for prescribed binary digits, then for every
`δ > 0` and every large `n` there is a prime `p ≤ n` with `wt(n − p) ≤ ((1−c)/2 + δ) log₂ n`; so
`f(n) ≤ ((1−c)/2 + o(1)) log₂ n`. -/
theorem transfer_weight (c : ℝ) (hc : PrescribedDigits c) (hc0 : 0 < c) (hc1 : c < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      (E4.wt (n - p) : ℝ) ≤ ((1 - c) / 2 + δ) * Real.logb 2 n := by
  classical
  set η : ℝ := min (δ / 2) (1 / 4)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  set α : ℝ := 1 / 2 + η
  have hα1 : α < 1 := by have := min_le_right (δ / 2) (1 / 4); simp only [α]; linarith
  have hαδ : α ≤ 1 / 2 + δ / 2 := by have := min_le_left (δ / 2) (1 / 4); simp only [α]; linarith
  have hαh : 1 / 2 ≤ α := by simp only [α]; linarith
  set κ : ℝ := Real.log 2 - Real.binEntropy α
  have hκ : 0 < κ := by
    have : Real.binEntropy α < Real.log 2 := Real.binEntropy_lt_log_two.2 (by simp only [α]; intro h; linarith)
    simp only [κ]; linarith
  obtain ⟨M₀, hM₀⟩ := hc (1 / 2) (by norm_num)
  obtain ⟨L₁, hL₁⟩ := eventually_L c δ κ α hc0 hc1 hδ hκ (by linarith) hαδ
  refine ⟨2 ^ (max L₁ (M₀ + 1)), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
  set L := Nat.log 2 n + 1
  have hnL1 : 2 ^ (L - 1) ≤ n := by simp only [L, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 (by omega)
  have hnL2 : n < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) n
  have hLbig : max L₁ (M₀ + 1) ≤ L - 1 := by
    simp only [L, Nat.add_sub_cancel]
    exact Nat.le_log_of_pow_le (by norm_num) hn
  obtain ⟨hexp, hc5, hL2, hwt⟩ := hL₁ L (by omega)
  set M := L - 1
  have hMr : (M : ℝ) = (L : ℝ) - 1 := by simp only [M]; rw [Nat.cast_sub (by omega)]; simp
  have hL2r : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  -- the run `[1, t]`
  set t := ⌊c * (L - 1)⌋₊ - 3
  have hcL0 : 0 ≤ c * ((L : ℝ) - 1) := by nlinarith
  have hfl := Nat.floor_le hcL0
  have hfl2 := Nat.lt_floor_add_one (c * ((L : ℝ) - 1))
  have ht1 : 1 ≤ t := by
    have : (5 : ℝ) ≤ ⌊c * ((L : ℝ) - 1)⌋₊ + 1 := by linarith
    have : 4 ≤ ⌊c * ((L : ℝ) - 1)⌋₊ := by exact_mod_cast (show (4 : ℝ) ≤ ⌊c * ((L : ℝ) - 1)⌋₊ by linarith)
    simp only [t]; omega
  have htdef : t = ⌊c * ((L : ℝ) - 1)⌋₊ - 3 := rfl
  have htr : (t : ℝ) + 3 ≤ c * (L - 1) := by
    have h3 : t + 3 ≤ ⌊c * ((L : ℝ) - 1)⌋₊ := by omega
    have : ((t + 3 : ℕ) : ℝ) ≤ ⌊c * ((L : ℝ) - 1)⌋₊ := by exact_mod_cast h3
    push_cast at this; linarith
  have htr2 : c * (L - 1) - 4 ≤ (t : ℝ) := by
    have h3 : ⌊c * ((L : ℝ) - 1)⌋₊ ≤ t + 3 := by omega
    have : (⌊c * ((L : ℝ) - 1)⌋₊ : ℝ) ≤ t + 3 := by exact_mod_cast h3
    linarith
  have htL : t + 4 ≤ M := by
    have : (t : ℝ) + 3 < M := by
      have : c * ((L : ℝ) - 1) < (L : ℝ) - 1 := by
        have : (1 : ℝ) ≤ L - 1 := by linarith
        nlinarith
      rw [hMr]; linarith
    have : t + 3 < M := by exact_mod_cast this
    omega
  set T := Icc 1 t
  set d := L - 3 - t
  have hd : d + t + 2 = M := by simp only [d, M]; omega
  set v : ℕ → Bool := fun _ => false
  set P := posP L T
  set val := valP n L T v
  have hH : helpers T = ∅ := helpers_Icc t
  have hTsub : ∀ i ∈ T, 1 ≤ i ∧ i ≤ t := fun i hi => mem_Icc.1 hi
  -- the cylinder data
  have hPsub : P ⊆ range M := by
    intro i hi
    simp only [P, posP, hH, union_empty, mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · exact mem_range.2 (by omega)
    · exact mem_range.2 (by omega)
    · exact mem_range.2 (by have := hTsub i hi; omega)
  have hPcard : P.card ≤ t + 2 := by
    have := posP_card L T
    unfold runs at this
    have hr : (T.filter (fun s => s - 1 ∉ T)).card ≤ 1 := by
      apply card_le_one.2
      intro a ha b hb
      simp only [mem_filter, T, mem_Icc] at ha hb
      have : a = 1 := by by_contra h; exact ha.2 ⟨by omega, by omega⟩
      have : b = 1 := by by_contra h; exact hb.2 ⟨by omega, by omega⟩
      omega
    simp only [P, posP, hH, union_empty]
    refine (card_insert_le _ _).trans ?_
    have := card_insert_le (L - 2) T
    simp only [T, Nat.card_Icc] at this ⊢
    omega
  have hP0 : 0 ∈ P := mem_insert_self _ _
  have hPM : M - 1 ∈ P := by simp only [P, posP, mem_insert]; right; left; omega
  have hv0 : val 0 = true := by simp [val, valP]
  have hvM : val (M - 1) = true := by simp only [val, valP]; rw [if_pos (Or.inr (by omega))]
  have hPc : ((P.card : ℕ) : ℝ) ≤ c * M := by
    rw [hMr]
    have : ((P.card : ℕ) : ℝ) ≤ t + 2 := by exact_mod_cast hPcard
    linarith
  have hcount := hM₀ M (by omega) P val hPsub hP0 hPM hv0 hvM hPc
  set Cy := cyl M P val
  have hCyc : (2 : ℝ) ^ d ≤ Cy.card := by
    rw [card_cyl M P val hPsub]; push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hMpos : (0 : ℝ) < M * Real.log 2 := by
    have : (0 : ℝ) < M := by rw [hMr]; linarith
    positivity
  have hprimes : (2 : ℝ) ^ d / (M * Real.log 2) ≤ ((Cy.filter Nat.Prime).card : ℝ) := by
    have := (abs_le.1 hcount).1
    have h2 : (2 : ℝ) ^ d / (M * Real.log 2) ≤ Cy.card / (M * Real.log 2) :=
      div_le_div_of_nonneg_right hCyc hMpos.le
    have h3 : (Cy.card : ℝ) / (M * Real.log 2) = 2 * Cy.card / (M * Real.log 2) - 1 / 2 * (2 * Cy.card / (M * Real.log 2)) := by ring
    linarith
  -- members of the cylinder
  have hmem : ∀ x ∈ Cy, x < 2 ^ M ∧ InCyl n T v L x ∧ x ≤ n := by
    intro x hx
    simp only [Cy, cyl, mem_filter, mem_range] at hx
    obtain ⟨hxM, hxP⟩ := hx
    have hcyl : InCyl n T v L x := by
      refine ⟨by rw [hxP 0 hP0, hv0], ?_, fun i hi => ?_, fun h hh => by simp [hH] at hh⟩
      · have := hxP (L - 2) (by simp [P, posP]); rw [this]; simp [val, valP]
      · have := hxP i (by simp only [P, posP, mem_insert, mem_union]; right; right; left; exact hi)
        rw [this]; simp only [val, valP]
        have := hTsub i hi
        rw [if_neg (by omega), if_pos hi]
    exact ⟨hxM, hcyl, by omega⟩
  -- the bad set
  set k := ⌊α * d⌋₊
  set Bd := (Cy.filter Nat.Prime).filter (fun p => k < E4.wt (blk (t + 1) d (n - p)))
  have hBd : (Bd.card : ℝ) ≤ Real.exp (d * Real.binEntropy α) := by
    have hinj : Set.InjOn (fun p => blk (t + 1) d (n - p)) Bd := by
      intro p hp p' hp' he
      simp only [Bd, mem_filter, coe_filter] at hp hp'
      obtain ⟨hpM, hpc, hpn⟩ := hmem p hp.1.1
      obtain ⟨hpM', hpc', hpn'⟩ := hmem p' hp'.1.1
      have hbits : ∀ i, i < M → i ∉ Ico (t + 1) (t + 1 + d) → p.testBit i = p'.testBit i := by
        intro i hiM hiF
        simp only [mem_Ico, not_and_or, not_le, not_lt] at hiF
        have hiP : i ∈ P := by
          simp only [P, posP, hH, union_empty, mem_insert, T, mem_Icc]; omega
        have h1 := (mem_filter.1 hp.1.1).2 i hiP
        have h2 := (mem_filter.1 hp'.1.1).2 i hiP
        rw [h1, h2]
      refine free_inj n M (Ico (t + 1) (t + 1 + d)) p p' hpM hpM' hpn hpn' hbits (fun i hi => ?_)
      simp only [mem_Ico] at hi
      have h1 := testBit_blk (t + 1) d (n - p) (i - (t + 1)) (by omega)
      have h2 := testBit_blk (t + 1) d (n - p') (i - (t + 1)) (by omega)
      rw [show i - (t + 1) + (t + 1) = i by omega] at h1 h2
      rw [← h1, ← h2]; simp only at he; rw [he]
    have hmaps : ∀ p ∈ Bd, blk (t + 1) d (n - p) ∈ (range (2 ^ d)).filter (fun r => k < E4.wt r) := by
      intro p hp
      simp only [Bd, mem_filter] at hp
      simp only [mem_filter, mem_range]
      exact ⟨Nat.mod_lt _ (by positivity), hp.2⟩
    have hc1 := card_le_card_of_injOn _ hmaps hinj
    rw [E4.card_wt_gt] at hc1
    have hfilt : (range (d + 1)).filter (fun j => k < j) = (range (d + 1)).filter (fun j : ℕ => α * d < j) := by
      apply filter_congr; intro j _
      exact Nat.floor_lt (by positivity)
    rw [hfilt] at hc1
    have := E4.sum_choose_gt_le d α hαh hα1
    calc (Bd.card : ℝ) ≤ ((∑ j ∈ (range (d + 1)).filter (fun j : ℕ => α * d < j), d.choose j : ℕ) : ℝ) := by
          exact_mod_cast hc1
      _ = ∑ j ∈ (range (d + 1)).filter (fun j : ℕ => α * d < j), (d.choose j : ℝ) := by push_cast; rfl
      _ ≤ _ := this
  -- the bad set is smaller than the primes
  have hdr : (1 - c) * ((L : ℝ) - 1) - 2 ≤ (d : ℝ) := by
    have : (d : ℝ) = (L : ℝ) - 1 - t - 2 := by
      have : ((d + t + 2 : ℕ) : ℝ) = M := by rw [hd]
      push_cast at this; rw [hMr] at this; linarith
    nlinarith
  have hsmall : Real.exp (d * Real.binEntropy α) < (2 : ℝ) ^ d / (M * Real.log 2) := by
    rw [lt_div_iff₀ hMpos]
    have h1 := hexp d hdr
    have e : (2 : ℝ) ^ d = Real.exp (d * Real.binEntropy α) * Real.exp (d * κ) := by
      rw [← Real.exp_add, show d * Real.binEntropy α + d * κ = d * Real.log 2 by simp only [κ]; ring,
        ← Real.log_rpow (by norm_num) , Real.exp_log (by positivity), Real.rpow_natCast]
    rw [e, hMr]
    exact mul_lt_mul_of_pos_left h1 (Real.exp_pos _)
  have hlt : (Bd.card : ℝ) < ((Cy.filter Nat.Prime).card : ℝ) := by linarith
  have hlt' : Bd.card < (Cy.filter Nat.Prime).card := by exact_mod_cast hlt
  obtain ⟨p, hp, hpB⟩ : ∃ p ∈ Cy.filter Nat.Prime, p ∉ Bd := by
    by_contra h; push Not at h
    exact absurd (card_le_card (fun x hx => h x hx)) (by omega)
  simp only [Bd, mem_filter, not_and, not_lt] at hpB
  have hpC := (mem_filter.1 hp).1
  have hpp := (mem_filter.1 hp).2
  obtain ⟨hpM, hpc, hpn⟩ := hmem p hpC
  refine ⟨p, hpp, hpn, ?_⟩
  -- the weight
  have hk := hpB ⟨hpC, hpp⟩
  have hforced := digits_forced n T v L p (fun i hi => (hTsub i hi).1) hpc hpn
  set r := n - p
  have hrL : r < 2 ^ L := by simp only [r]; omega
  have hlowpart : E4.wt (r % 2 ^ (t + 1)) ≤ 1 := by
    have : r % 2 ^ (t + 1) < 2 ^ 1 := by
      apply Nat.lt_pow_two_of_testBit; intro i hi
      rw [Nat.testBit_mod_two_pow]
      by_cases hit : i < t + 1
      · have := hforced i (by simp only [T, mem_Icc]; omega); simp [hit, this, v]
      · simp [hit]
    have := E4.wt_le 1 _ this; simpa using this
  have hhigh : E4.wt (r / 2 ^ (t + 1 + d)) ≤ 2 := by
    have : r / 2 ^ (t + 1 + d) < 2 ^ 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 2 + (t + 1 + d) = L by omega]; exact hrL
    exact E4.wt_le 2 _ this
  have hsplit := wt_split (t + 1) d r
  have hmid : (E4.wt (blk (t + 1) d r) : ℝ) ≤ α * d := by
    have : E4.wt (blk (t + 1) d r) ≤ k := hk
    exact le_trans (by exact_mod_cast this) (Nat.floor_le (by positivity))
  have hdr2 : (d : ℝ) ≤ (1 - c) * ((L : ℝ) - 1) + 2 := by
    have : (d : ℝ) = (L : ℝ) - 1 - t - 2 := by
      have : ((d + t + 2 : ℕ) : ℝ) = M := by rw [hd]
      push_cast at this; rw [hMr] at this; linarith
    nlinarith
  have hfin := hwt d hdr2
  have hlog : (L : ℝ) - 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hn1)]
    have : (2 : ℝ) ^ ((L : ℝ) - 1) = ((2 ^ (L - 1) : ℕ) : ℝ) := by
      rw [show ((L : ℝ) - 1) = ((L - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; simp, Real.rpow_natCast]
      push_cast; rfl
    rw [this]; exact_mod_cast hnL1
  have hcoef : 0 ≤ (1 - c) / 2 + δ := by linarith
  calc (E4.wt r : ℝ) = E4.wt (r % 2 ^ (t + 1)) + E4.wt (blk (t + 1) d r) + E4.wt (r / 2 ^ (t + 1 + d)) := by
        rw [hsplit]; push_cast; ring
    _ ≤ 3 + α * d := by
        have h1 : (E4.wt (r % 2 ^ (t + 1)) : ℝ) ≤ 1 := by exact_mod_cast hlowpart
        have h2 : (E4.wt (r / 2 ^ (t + 1 + d)) : ℝ) ≤ 2 := by exact_mod_cast hhigh
        linarith
    _ ≤ ((1 - c) / 2 + δ) * ((L : ℝ) - 1) := hfin
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog hcoef

end E5.Transfer

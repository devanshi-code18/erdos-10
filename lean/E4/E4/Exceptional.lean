import E4.Main

/-!
# Corollary 6.7(ii) (`cor:growing-ones`): exceptional sets at budget `c log₂ n`

`exceptional_cL`: from the mean value `∫_X^{2X}(ψ(x+h) - ψ(x) - h)² ≪ h X (log X)^k` for
`X^θ ≤ h ≤ X`, for every `c ∈ (θ/2, 1/4]` and `ε > 0`,
`#{n ≤ X : no prime p ≤ n has wt(n - p) ≤ c log₂ n} ≪ X^{1 - 2c + ε}`.
`exceptional_finite`: for `c > c_RH` the exceptional set is finite (Theorem 6.6).

Proof: windows `(n - 2^l, n]`, `2^l ≈ n^ϑ`, `θ < ϑ < 2c`; a window with more primes than residues
`r < 2^l` of weight `> α l` gives `wt(n - p) ≤ α l ≤ c log₂ n`; the poor `n` in a dyadic block
are split into residue classes mod `2^l`, where their windows are disjoint, and counted by the
mean value (`card_le_of_selberg`).
-/

namespace E4

open Real Finset Chebyshev Filter

noncomputable section

/-- a window `(n - 2^l, n]` with more primes than heavy residues gives a witness -/
lemma rich_witness (n l T : ℕ) (hyn : 2 ^ l ≤ n)
    (hcard : ((range (2 ^ l)).filter (fun r => T < wt r)).card <
      ((Ioc (n - 2 ^ l) n).filter Nat.Prime).card) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ wt (n - p) ≤ T := by
  have hb : blockPrimes n (2 ^ l) 0 = (Ioc (n - 2 ^ l) n).filter Nat.Prime := by
    simp [blockPrimes]
  obtain ⟨p, hp, hw⟩ := good_witness n l 0 T (by simpa using hyn) (by rw [hb]; exact hcard)
  rw [hb] at hp
  simp only [mem_filter, mem_Ioc] at hp
  exact ⟨p, hp.2, hp.1.2, by simpa [wt_zero] using hw⟩

/-- in a poor window, `ψ` grows by at most `h/2` over every subinterval of length `h = 2^l/2` -/
lemma poor_psi (n l R N : ℕ) (hyn : 2 ^ l ≤ n) (hnN : n ≤ N)
    (hbad : ((Ioc (n - 2 ^ l) n).filter Nat.Prime).card ≤ R)
    (htail : ((R : ℝ) + (Nat.log 2 N : ℝ) * (Nat.sqrt (2 ^ l) + 1)) * log N ≤ (2 : ℝ) ^ l / 4) :
    ∀ x ∈ Set.Icc ((n : ℝ) - 2 ^ l) ((n : ℝ) - 2 ^ l + (2 : ℝ) ^ l / 2),
      ψ (x + (2 : ℝ) ^ l / 2) - ψ x ≤ (2 : ℝ) ^ l / 2 / 2 := by
  intro x hx
  set y := 2 ^ l with hy
  set A := n - y with hA
  have hyR : ((y : ℕ) : ℝ) = (2 : ℝ) ^ l := by simp [hy]
  have hAR : (A : ℝ) = (n : ℝ) - 2 ^ l := by rw [hA, Nat.cast_sub hyn, hyR]
  have hAy : A + y = n := by omega
  have hy1 : 1 ≤ y := Nat.one_le_two_pow
  have hstep := psi_sub_le_sum x ((2 : ℝ) ^ l / 2) A y (by positivity) (by rw [hAR]; exact hx.1)
    (by rw [hAR, hyR]; linarith [hx.2])
  have hsum := sum_vonMangoldt_le A y (by omega)
  rw [hAy] at hsum hstep
  have hpp := card_primePow_le A y
  rw [hAy] at hpp
  have hK : Nat.log 2 n ≤ Nat.log 2 N := Nat.log_mono_right hnN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn : Real.log n ≤ Real.log N :=
    log_le_log (by linarith) (by exact_mod_cast hnN)
  have hlog0 : 0 ≤ log (n : ℝ) := log_nonneg hn1
  have c1 : (((Ioc A n).filter Nat.Prime).card : ℝ) ≤ R := by exact_mod_cast hbad
  have c2 : (((Ioc A n).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card : ℝ) ≤
      (Nat.log 2 N : ℝ) * (Nat.sqrt (2 ^ l) + 1) := by
    have : ((Ioc A n).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card ≤
        Nat.log 2 N * (Nat.sqrt (2 ^ l) + 1) := hpp.trans (Nat.mul_le_mul_right _ hK)
    exact_mod_cast this
  have hR0 : (0 : ℝ) ≤ R + (Nat.log 2 N : ℝ) * (Nat.sqrt (2 ^ l) + 1) := by positivity
  calc ψ (x + (2 : ℝ) ^ l / 2) - ψ x ≤ _ := hstep
    _ ≤ _ := hsum
    _ ≤ ((R : ℝ) + (Nat.log 2 N : ℝ) * (Nat.sqrt (2 ^ l) + 1)) * log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (add_le_add c1 c2) hlog0
    _ ≤ ((R : ℝ) + (Nat.log 2 N : ℝ) * (Nat.sqrt (2 ^ l) + 1)) * log N :=
        mul_le_mul_of_nonneg_left hlogn hR0
    _ ≤ (2 : ℝ) ^ l / 4 := htail
    _ = (2 : ℝ) ^ l / 2 / 2 := by ring

lemma add_le_of_mod_eq (a b m : ℕ) (hab : a < b) (h : a % m = b % m) (hm : 0 < m) : a + m ≤ b := by
  have h1 : (b - a) % m = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  have h2 : m ∣ b - a := Nat.dvd_of_mod_eq_zero h1
  have h3 := Nat.le_of_dvd (by omega) h2
  omega

/-- the poor `n` of a dyadic block, counted by the mean value through residue classes -/
theorem poor_count (C : ℝ) (k j l R : ℕ) (hl : 1 ≤ l) (hlj : l + 1 ≤ j)
    (hsel : ∫ x in ((2 : ℝ) ^ j)..2 * (2 : ℝ) ^ j,
        (ψ (x + (2 : ℝ) ^ l / 2) - ψ x - (2 : ℝ) ^ l / 2) ^ 2 ≤
        C * ((2 : ℝ) ^ l / 2) * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k)
    (htail : ((R : ℝ) + (Nat.log 2 (2 ^ (j + 1)) : ℝ) * (Nat.sqrt (2 ^ l) + 1)) *
        log ((2 ^ (j + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ l / 4) :
    (((Ioc (2 ^ j + 2 ^ l) (2 ^ (j + 1))).filter
        (fun n => ((Ioc (n - 2 ^ l) n).filter Nat.Prime).card ≤ R)).card : ℝ) *
        ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ l / 2 / 2) ^ 2 ≤
      (2 : ℝ) ^ l * (C * ((2 : ℝ) ^ l / 2) * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k) := by
  set S := (Ioc (2 ^ j + 2 ^ l) (2 ^ (j + 1))).filter
    (fun n => ((Ioc (n - 2 ^ l) n).filter Nat.Prime).card ≤ R) with hS
  set h : ℝ := (2 : ℝ) ^ l / 2 with hh
  have hy2 : (2 : ℝ) ≤ 2 ^ l := by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
    simpa using this
  have hh0 : 0 < h := by rw [hh]; linarith
  have hpos : 0 < 2 ^ l := Nat.two_pow_pos l
  -- residue classes
  have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := range (2 ^ l)) (f := fun n => n % 2 ^ l)
    (fun n _ => by simp only [coe_range, Set.mem_Iio]; exact Nat.mod_lt _ hpos)
  have hclass : ∀ ρ ∈ range (2 ^ l), ((S.filter (fun n => n % 2 ^ l = ρ)).card : ℝ) * h * (h / 2) ^ 2 ≤
      C * h * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k := by
    intro ρ _
    apply card_le_of_selberg C ((2 : ℝ) ^ j) h k (by positivity) hh0 hsel
      (S.filter (fun n => n % 2 ^ l = ρ)) (fun n => (n : ℝ) - 2 ^ l)
    · intro n hn x hx
      simp only [hS, mem_filter, mem_Ioc] at hn
      have h1 : ((2 ^ j + 2 ^ l + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn.1.1.1
      have h2 : (n : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hn.1.1.2
      push_cast at h1 h2
      rw [pow_succ] at h2
      simp only [Set.mem_Icc] at hx ⊢
      constructor <;> linarith [hx.1, hx.2]
    · intro n hn n' hn' hne
      simp only [Function.onFun]
      rw [Set.disjoint_left]
      intro x hx hx'
      simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hn hn'
      simp only [Set.mem_Icc] at hx hx'
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := add_le_of_mod_eq n n' (2 ^ l) hlt (hn.2.trans hn'.2.symm) hpos
        have : (n : ℝ) + 2 ^ l ≤ n' := by exact_mod_cast this
        rw [hh] at hx hx'; linarith [hx.2, hx'.1]
      · have := add_le_of_mod_eq n' n (2 ^ l) hlt (hn'.2.trans hn.2.symm) hpos
        have : (n' : ℝ) + 2 ^ l ≤ n := by exact_mod_cast this
        rw [hh] at hx hx'; linarith [hx.1, hx'.2]
    · intro n hn
      simp only [hS, mem_filter, mem_Ioc] at hn
      have hyn : 2 ^ l ≤ n := by omega
      exact poor_psi n l R (2 ^ (j + 1)) hyn hn.1.1.2 hn.1.2 htail
  have hsum : (S.card : ℝ) * h * (h / 2) ^ 2 =
      ∑ ρ ∈ range (2 ^ l), ((S.filter (fun n => n % 2 ^ l = ρ)).card : ℝ) * h * (h / 2) ^ 2 := by
    rw [hfib]; push_cast; rw [Finset.sum_mul, Finset.sum_mul]
  rw [hsum]
  calc _ ≤ ∑ ρ ∈ range (2 ^ l), C * h * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k :=
        Finset.sum_le_sum hclass
    _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- the tail estimate of the block argument, in terms of `L ≥ log₂ N` -/
lemma tail_bound (N l T : ℕ) (α L : ℝ) (hα1 : 1 / 2 < α) (hα2 : α < 1) (hT : T = ⌊α * l⌋₊)
    (hK : (Nat.log 2 N : ℝ) ≤ L) (hlogN : log N ≤ L * log 2) (hL0 : 0 ≤ L)
    (F4 : 8 * L * log 2 ≤ exp ((log 2 - binEntropy α) * l))
    (F5 : 16 * L ^ 2 * log 2 ≤ exp (log 2 / 2 * l)) :
    ((((range (2 ^ l)).filter (fun r => T < wt r)).card : ℝ) +
      (Nat.log 2 N : ℝ) * (Nat.sqrt (2 ^ l) + 1)) * log N ≤ (2 : ℝ) ^ l / 4 := by
  set R := ((range (2 ^ l)).filter (fun r => T < wt r)).card with hR
  have hRle : (R : ℝ) ≤ exp (l * binEntropy α) := by
    rw [hR, card_wt_gt]
    push_cast
    refine le_trans ?_ (sum_choose_gt_le l α hα1.le hα2)
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [mem_filter, mem_range] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have := Nat.lt_floor_add_one (α * l)
      have h2 : (T : ℝ) + 1 ≤ j := by exact_mod_cast hj.2
      rw [hT] at h2; linarith
    · intro j _ _; positivity
  set γ := log 2 - binEntropy α with hγdef
  have hlog2 := log_pos one_lt_two
  have hyR : (2 : ℝ) ^ l = exp (l * log 2) := two_pow_eq_exp l
  have hN0 : 0 ≤ log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact log_nonneg (by exact_mod_cast h)
  have hT1 : (R : ℝ) * log N ≤ (2 : ℝ) ^ l / 8 := by
    have e : exp (l * binEntropy α) = exp (l * log 2) * exp (-(γ * l)) := by
      rw [← exp_add]; congr 1; rw [hγdef]; ring
    have h5 : exp (-(γ * l)) * exp (γ * l) = 1 := by rw [← exp_add]; simp
    rw [hyR]
    calc (R : ℝ) * log N ≤ exp (l * binEntropy α) * (L * log 2) :=
          mul_le_mul hRle hlogN hN0 (by positivity)
      _ = exp (l * log 2) * (exp (-(γ * l)) * (8 * L * log 2)) / 8 := by rw [e]; ring
      _ ≤ exp (l * log 2) * (exp (-(γ * l)) * exp (γ * l)) / 8 := by gcongr
      _ = exp (l * log 2) / 8 := by rw [h5]; ring
  have hT2 : (Nat.log 2 N : ℝ) * (Nat.sqrt (2 ^ l) + 1) * log N ≤ (2 : ℝ) ^ l / 8 := by
    have hsq : (Nat.sqrt (2 ^ l) : ℝ) ≤ exp (l * log 2 / 2) := by
      have := Real.nat_sqrt_le_real_sqrt (a := 2 ^ l)
      push_cast at this
      rwa [hyR, ← Real.exp_half] at this
    have hone : (1 : ℝ) ≤ exp (l * log 2 / 2) := one_le_exp (by positivity)
    have e2 : exp (log 2 / 2 * l) = exp (l * log 2 / 2) := by ring_nf
    rw [e2] at F5
    rw [hyR]
    have hE : exp (l * log 2) = exp (l * log 2 / 2) * exp (l * log 2 / 2) := by
      rw [← exp_add]; ring_nf
    have hK0 : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
    calc (Nat.log 2 N : ℝ) * (Nat.sqrt (2 ^ l) + 1) * log N
        ≤ L * (2 * exp (l * log 2 / 2)) * (L * log 2) := by
          apply mul_le_mul _ hlogN hN0 (by positivity)
          apply mul_le_mul hK (by linarith) (by positivity) hL0
      _ = (16 * L ^ 2 * log 2) * exp (l * log 2 / 2) / 8 := by ring
      _ ≤ exp (l * log 2 / 2) * exp (l * log 2 / 2) / 8 := by gcongr
      _ = exp (l * log 2) / 8 := by rw [hE]
  rw [add_mul]; linarith

/-- `n` is exceptional at budget `c log₂ n` -/
def Exc (c : ℝ) (n : ℕ) : Prop := ¬ ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (wt (n - p) : ℝ) ≤ c * logb 2 n

open Classical in
/-- the exceptional `n` of the dyadic block `(2^j, 2^{j+1}]` -/
theorem block_bound (C : ℝ) (k j l T : ℕ) (c : ℝ) (hc : 0 ≤ c) (hl : 1 ≤ l) (hlj : l + 1 ≤ j)
    (hsel : ∫ x in ((2 : ℝ) ^ j)..2 * (2 : ℝ) ^ j,
        (ψ (x + (2 : ℝ) ^ l / 2) - ψ x - (2 : ℝ) ^ l / 2) ^ 2 ≤
        C * ((2 : ℝ) ^ l / 2) * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k)
    (htail : ((((range (2 ^ l)).filter (fun r => T < wt r)).card : ℝ) +
        (Nat.log 2 (2 ^ (j + 1)) : ℝ) * (Nat.sqrt (2 ^ l) + 1)) *
        log ((2 ^ (j + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ l / 4)
    (hT : (T : ℝ) ≤ c * j) :
    (((Ioc (2 ^ j) (2 ^ (j + 1))).filter (Exc c)).card : ℝ) ≤
      (2 : ℝ) ^ l + 16 * C * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k / (2 : ℝ) ^ l := by
  set R := ((range (2 ^ l)).filter (fun r => T < wt r)).card with hR
  set P := (Ioc (2 ^ j + 2 ^ l) (2 ^ (j + 1))).filter
    (fun n => ((Ioc (n - 2 ^ l) n).filter Nat.Prime).card ≤ R) with hP
  have hsub : (Ioc (2 ^ j) (2 ^ (j + 1))).filter (Exc c) ⊆ Ioc (2 ^ j) (2 ^ j + 2 ^ l) ∪ P := by
    intro n hn
    simp only [mem_filter, mem_Ioc] at hn
    simp only [mem_union, mem_Ioc, hP, mem_filter]
    by_cases h1 : n ≤ 2 ^ j + 2 ^ l
    · left; exact ⟨hn.1.1, h1⟩
    · right
      refine ⟨⟨by omega, hn.1.2⟩, ?_⟩
      by_contra hrich
      push Not at hrich
      have hyn : 2 ^ l ≤ n := by omega
      obtain ⟨p, hp, hpn, hw⟩ := rich_witness n l T hyn hrich
      apply hn.2
      refine ⟨p, hp, hpn, ?_⟩
      have hj : (j : ℝ) ≤ logb 2 n := by
        have : (2 : ℝ) ^ j ≤ n := by exact_mod_cast hn.1.1.le
        rw [Real.le_logb_iff_rpow_le one_lt_two (by
          have : (0 : ℝ) < 2 ^ j := by positivity
          linarith)]
        rw [Real.rpow_natCast]; exact this
      have : (wt (n - p) : ℝ) ≤ T := by exact_mod_cast hw
      calc (wt (n - p) : ℝ) ≤ c * j := this.trans hT
        _ ≤ c * logb 2 n := mul_le_mul_of_nonneg_left hj hc
  have hpc := poor_count C k j l R hl hlj hsel htail
  rw [← hP] at hpc
  have hy2 : (2 : ℝ) ≤ 2 ^ l := by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
    simpa using this
  have hPc : (P.card : ℝ) ≤ 16 * C * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k / (2 : ℝ) ^ l := by
    have hpos : 0 < ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ l / 2 / 2) ^ 2 := by positivity
    rw [le_div_iff₀ (by positivity)]
    have e : (P.card : ℝ) * ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ l / 2 / 2) ^ 2 =
        (P.card : ℝ) * (2 : ℝ) ^ l * ((2 : ℝ) ^ l) ^ 2 / 32 := by ring
    have e2 : (2 : ℝ) ^ l * (C * ((2 : ℝ) ^ l / 2) * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k) =
        16 * C * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k * ((2 : ℝ) ^ l) ^ 2 / 32 := by ring
    rw [e, e2] at hpc
    have h3 : 0 < ((2 : ℝ) ^ l) ^ 2 / 32 := by positivity
    nlinarith
  calc (((Ioc (2 ^ j) (2 ^ (j + 1))).filter (Exc c)).card : ℝ)
      ≤ ((Ioc (2 ^ j) (2 ^ j + 2 ^ l) ∪ P).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ((Ioc (2 ^ j) (2 ^ j + 2 ^ l)).card : ℝ) + P.card := by exact_mod_cast card_union_le _ _
    _ ≤ _ := by
        rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
        push_cast; linarith

open Classical in
set_option maxHeartbeats 1000000 in
/-- for large `j` the dyadic block `(2^j, 2^{j+1}]` has `≤ K j^k 2^{(1-ϑ)j}` exceptional `n` -/
theorem block_eventually (k : ℕ) (th : ℝ) (hS : SelbergMeanValueR k th) (c ϑ α : ℝ)
    (hc : 0 ≤ c) (hϑ0 : 0 < ϑ) (hϑ : th < ϑ) (hϑ2 : ϑ ≤ 1 / 2) (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hαϑ : α * ϑ ≤ c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ j0 : ℕ, 1 ≤ j0 ∧ ∀ j ≥ j0,
      (((Ioc (2 ^ j) (2 ^ (j + 1))).filter (Exc c)).card : ℝ) ≤
        K * (j : ℝ) ^ k * (2 : ℝ) ^ ((1 - ϑ) * j) := by
  obtain ⟨C, X₀, hC⟩ := hS
  have hlog2 := log_pos one_lt_two
  have hlog21 : log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set γ := log 2 - binEntropy α with hγdef
  have hγ : 0 < γ := by
    have : binEntropy α < log 2 := binEntropy_lt_log_two.2 (by
      intro h; rw [h] at hα1; norm_num at hα1)
    linarith
  refine ⟨1 + 32 * C', by positivity, ?_⟩
  have G1 : ∀ᶠ L : ℝ in atTop, 2 ≤ ϑ * L := by
    filter_upwards [eventually_log_lt ϑ 2 0 hϑ0] with L hL; linarith
  have G2 : ∀ᶠ L : ℝ in atTop, 4 ≤ (1 - ϑ) * L := by
    filter_upwards [eventually_log_lt (1 - ϑ) 4 0 (by linarith)] with L hL; linarith
  have G4 : ∀ᶠ L : ℝ in atTop, 2 ≤ (ϑ - th) * L := by
    filter_upwards [eventually_log_lt (ϑ - th) 2 0 (by linarith)] with L hL; linarith
  have G5 : ∀ᶠ L : ℝ in atTop, 8 * (L + 1) * log 2 ≤ exp (γ * (ϑ * L - 1)) := by
    filter_upwards [eventually_log_lt (γ * ϑ) (log (16 * log 2) + γ) 1 (by positivity),
      eventually_ge_atTop 1] with L hL hL1
    apply le_exp_of_log (by positivity)
    have h1 : 8 * (L + 1) * log 2 ≤ (16 * log 2) * L := by nlinarith
    have h2 : log (8 * (L + 1) * log 2) ≤ log (16 * log 2) + log L := by
      rw [← log_mul (by positivity) (by positivity)]
      exact log_le_log (by positivity) h1
    have e2 : γ * (ϑ * L - 1) = γ * ϑ * L - γ := by ring
    rw [e2]; linarith
  have G6 : ∀ᶠ L : ℝ in atTop, 16 * (L + 1) ^ 2 * log 2 ≤ exp (log 2 / 2 * (ϑ * L - 1)) := by
    filter_upwards [eventually_log_lt (log 2 / 2 * ϑ) (log (64 * log 2) + log 2 / 2) 2
      (by positivity), eventually_ge_atTop 1] with L hL hL1
    apply le_exp_of_log (by positivity)
    have h1 : 16 * (L + 1) ^ 2 * log 2 ≤ (64 * log 2) * L ^ 2 := by
      have h0 : (L + 1) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h0 (show (0 : ℝ) ≤ 16 * log 2 by positivity)
      linarith
    have h2 : log (16 * (L + 1) ^ 2 * log 2) ≤ log (64 * log 2) + 2 * log L := by
      rw [show 2 * log L = log (L ^ 2) by rw [log_pow]; push_cast; ring,
        ← log_mul (by positivity) (by positivity)]
      exact log_le_log (by positivity) h1
    have e2 : log 2 / 2 * (ϑ * L - 1) = log 2 / 2 * ϑ * L - log 2 / 2 := by ring
    rw [e2]; linarith
  have EL := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (G1.and (G2.and (G4.and (G5.and (G6.and (eventually_ge_atTop (1 : ℝ)))))))
  have EX : ∀ᶠ j : ℕ in atTop, X₀ ≤ (2 : ℝ) ^ j := by
    have := (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two).eventually_ge_atTop X₀
    exact this
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 (EL.and (EX.and (eventually_ge_atTop 1)))
  refine ⟨j0, (hj0 j0 le_rfl).2.2, fun j hj => ?_⟩
  obtain ⟨⟨F1, F2, F4, F5, F6, F7⟩, F3, hj1⟩ := hj0 j hj
  set l := ⌊ϑ * j⌋₊ with hl
  set T := ⌊α * l⌋₊ with hT
  have hl1 : ϑ * j - 1 ≤ l := by have := Nat.lt_floor_add_one (ϑ * (j : ℝ)); linarith
  have hl2 : (l : ℝ) ≤ ϑ * j := Nat.floor_le (by positivity)
  have hlge1 : 1 ≤ l := by
    have : (1 : ℝ) ≤ l := by linarith
    exact_mod_cast this
  have hlj : l + 1 ≤ j := by
    have : (l : ℝ) + 1 ≤ j := by linarith
    exact_mod_cast this
  have hy2 : (2 : ℝ) ≤ 2 ^ l := by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hlge1
    simpa using this
  -- the mean value at `X = 2^j`, `h = 2^l/2`
  have hthh : ((2 : ℝ) ^ j) ^ th ≤ (2 : ℝ) ^ l / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h1 : (2 : ℝ) ^ ((j : ℝ) * th) ≤ (2 : ℝ) ^ ((l : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have h2 : (2 : ℝ) ^ ((l : ℝ) - 1) = (2 : ℝ) ^ l / 2 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast]
    linarith
  have hhX : (2 : ℝ) ^ l / 2 ≤ (2 : ℝ) ^ j := by
    have : (2 : ℝ) ^ l ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hsel := hC ((2 : ℝ) ^ j) ((2 : ℝ) ^ l / 2) F3 hthh (by linarith) hhX
  -- the tail
  have htail := tail_bound (2 ^ (j + 1)) l T α ((j : ℝ) + 1) hα1 hα2 hT
    (by rw [Nat.log_pow (by norm_num)]; push_cast; rfl)
    (by push_cast; rw [log_pow]; push_cast; rfl) (by positivity)
    (F5.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left hl1 hγ.le)))
    (F6.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left hl1 (by positivity))))
  have hTc : (T : ℝ) ≤ c * j := by
    have h1 : (T : ℝ) ≤ α * l := Nat.floor_le (by positivity)
    have h2 : α * l ≤ α * (ϑ * j) := mul_le_mul_of_nonneg_left hl2 (by linarith)
    have h3 : α * (ϑ * j) ≤ c * j := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hαϑ (Nat.cast_nonneg j)
    linarith
  have hb := block_bound C k j l T c hc hlge1 hlj hsel htail hTc
  refine hb.trans ?_
  -- numerics
  have hj1R : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjk : (1 : ℝ) ≤ (j : ℝ) ^ k := one_le_pow₀ hj1R
  have hr : (2 : ℝ) ^ ((1 - ϑ) * j) = (2 : ℝ) ^ j / (2 : ℝ) ^ (ϑ * j) := by
    rw [sub_mul, one_mul, Real.rpow_sub (by norm_num), Real.rpow_natCast]
  have hlpow1 : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ (ϑ * j) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hl2
  have hlpow2 : (2 : ℝ) ^ (ϑ * j) ≤ 2 * (2 : ℝ) ^ l := by
    have : (2 : ℝ) ^ (ϑ * j) ≤ (2 : ℝ) ^ ((l : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast] at this; linarith
  have hϑj : (2 : ℝ) ^ (ϑ * j) ≤ (2 : ℝ) ^ ((1 - ϑ) * j) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hpos : 0 < (2 : ℝ) ^ (ϑ * j) := by positivity
  have h2l : 0 < (2 : ℝ) ^ l := by positivity
  have hlogj : log ((2 : ℝ) ^ j) ^ k ≤ (j : ℝ) ^ k := by
    rw [log_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : (j : ℝ) * log 2 ≤ j * 1 := mul_le_mul_of_nonneg_left hlog21 (by positivity)
    push_cast; linarith
  have t1 : (2 : ℝ) ^ l ≤ (j : ℝ) ^ k * (2 : ℝ) ^ ((1 - ϑ) * j) := by
    calc (2 : ℝ) ^ l ≤ (2 : ℝ) ^ ((1 - ϑ) * j) := hlpow1.trans hϑj
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hjk
  have t2 : 16 * C * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k / (2 : ℝ) ^ l ≤
      32 * C' * (j : ℝ) ^ k * (2 : ℝ) ^ ((1 - ϑ) * j) := by
    rw [hr, div_le_iff₀ h2l]
    have hCC : C ≤ C' := le_max_left _ _
    have h1 : 16 * C * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k ≤ 16 * C' * (2 : ℝ) ^ j * (j : ℝ) ^ k := by
      have : 0 ≤ log ((2 : ℝ) ^ j) ^ k := by
        apply pow_nonneg; exact log_nonneg (one_le_pow₀ (by norm_num))
      calc 16 * C * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k
          ≤ 16 * C' * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k := by gcongr
        _ ≤ 16 * C' * (2 : ℝ) ^ j * (j : ℝ) ^ k := by gcongr
    have h2 : 16 * C' * (2 : ℝ) ^ j * (j : ℝ) ^ k =
        32 * C' * (j : ℝ) ^ k * ((2 : ℝ) ^ j / (2 : ℝ) ^ (ϑ * j)) * ((2 : ℝ) ^ (ϑ * j) / 2) := by
      field_simp; ring
    rw [h2] at h1
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  calc (2 : ℝ) ^ l + 16 * C * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k / (2 : ℝ) ^ l
      ≤ (j : ℝ) ^ k * (2 : ℝ) ^ ((1 - ϑ) * j) + 32 * C' * (j : ℝ) ^ k * (2 : ℝ) ^ ((1 - ϑ) * j) :=
        add_le_add t1 t2
    _ = (1 + 32 * C') * (j : ℝ) ^ k * (2 : ℝ) ^ ((1 - ϑ) * j) := by ring

lemma logb_pow_le_rpow (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, logb 2 X ^ k ≤ X ^ δ := by
  have hlog2 := log_pos one_lt_two
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hδ).bound (show 0 < log 2 ^ k by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with X hX hX1
  have hl0 : 0 ≤ log X := log_nonneg hX1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_natCast] at hX
  rw [Real.logb, div_pow, div_le_iff₀ (by positivity)]
  linarith

open Classical in
set_option maxHeartbeats 1000000 in
/-- **Corollary 6.7(ii), first half**: from the mean value bound for `X^θ ≤ h ≤ X`
(`SelbergMeanValueR k θ`), for every `c ∈ (θ/2, 1/4]` and `ε > 0`,
`#{n ≤ X : n is exceptional at budget c log₂ n} ≤ A X^{1-2c+ε}` for large `X`. -/
theorem exceptional_cL (k : ℕ) (th : ℝ) (hth0 : 0 ≤ th) (hS : SelbergMeanValueR k th) (c : ℝ)
    (hc1 : th / 2 < c) (hc2 : c ≤ 1 / 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ A X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      (((range (⌊X⌋₊ + 1)).filter (Exc c)).card : ℝ) ≤ A * X ^ (1 - 2 * c + ε) := by
  have hc0 : 0 < c := by linarith
  set m0 := max th (2 * c - ε / 2) with hm0
  set ϑ := (m0 + 2 * c) / 2 with hϑdef
  have hm0c : m0 < 2 * c := max_lt (by linarith) (by linarith)
  have hm00 : 0 ≤ m0 := le_trans hth0 (le_max_left _ _)
  have hϑ1 : th < ϑ := by have := le_max_left th (2 * c - ε / 2); rw [hϑdef]; linarith
  have hϑ2 : 2 * c - ε / 2 < ϑ := by
    have := le_max_right th (2 * c - ε / 2); rw [hϑdef]; linarith
  have hϑ3 : ϑ < 2 * c := by rw [hϑdef]; linarith
  have hϑ0 : 0 < ϑ := by rw [hϑdef]; linarith
  have hϑh : ϑ ≤ 1 / 2 := by linarith
  set α := min (c / ϑ) (3 / 4) with hαdef
  have hα1 : 1 / 2 < α := by
    apply lt_min _ (by norm_num)
    rw [lt_div_iff₀ hϑ0]; linarith
  have hα2 : α < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hαϑ : α * ϑ ≤ c := by
    have : α ≤ c / ϑ := min_le_left _ _
    calc α * ϑ ≤ c / ϑ * ϑ := mul_le_mul_of_nonneg_right this hϑ0.le
      _ = c := by field_simp
  obtain ⟨K, hK0, j0, hj01, hB⟩ :=
    block_eventually k th hS c ϑ α hc0.le hϑ0 hϑ1 hϑh hα1 hα2 hαϑ
  set r : ℝ := (2 : ℝ) ^ (1 - ϑ) with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith)
  have hrj : ∀ j : ℕ, (2 : ℝ) ^ ((1 - ϑ) * j) = r ^ j := by
    intro j; rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  obtain ⟨Xe, hXe⟩ := eventually_atTop.1 (logb_pow_le_rpow k (ε / 2) (by positivity))
  set A := (2 : ℝ) ^ j0 + 1 + K * r / (r - 1) with hA
  refine ⟨A, max (max ((2 : ℝ) ^ (j0 + 1)) Xe) 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXj : (2 : ℝ) ^ (j0 + 1) ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXe' : Xe ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  set N := ⌊X⌋₊ with hN
  have hNj : 2 ^ (j0 + 1) ≤ N := by
    rw [hN]; apply Nat.le_floor; exact_mod_cast hXj
  have hNX : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
  set J := Nat.log 2 N with hJ
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := j0 + 1); omega
  -- the cover
  have hsub : (range (N + 1)).filter (Exc c) ⊆
      range (2 ^ j0 + 1) ∪ (Icc j0 J).biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter (Exc c)) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    simp only [mem_union, mem_range, mem_biUnion, mem_Icc, mem_filter, mem_Ioc]
    by_cases h : n ≤ 2 ^ j0
    · left; omega
    · right
      have hn1 : n - 1 ≠ 0 := by have := Nat.one_le_two_pow (n := j0); omega
      refine ⟨Nat.log 2 (n - 1), ⟨?_, ?_⟩, ⟨?_, ?_⟩, hn.2⟩
      · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
      · exact Nat.log_mono_right (by omega)
      · have := Nat.pow_log_le_self 2 hn1; omega
      · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n - 1); omega
  have hcard : (((range (N + 1)).filter (Exc c)).card : ℝ) ≤
      ((2 : ℝ) ^ j0 + 1) + ∑ j ∈ Icc j0 J, K * (j : ℝ) ^ k * r ^ j := by
    calc (((range (N + 1)).filter (Exc c)).card : ℝ)
        ≤ ((range (2 ^ j0 + 1) ∪ (Icc j0 J).biUnion
            (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter (Exc c))).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ((range (2 ^ j0 + 1)).card : ℝ) + ((Icc j0 J).biUnion
            (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter (Exc c))).card := by
          exact_mod_cast card_union_le _ _
      _ ≤ ((range (2 ^ j0 + 1)).card : ℝ) + ∑ j ∈ Icc j0 J,
            (((Ioc (2 ^ j) (2 ^ (j + 1))).filter (Exc c)).card : ℝ) := by
          gcongr; exact_mod_cast card_biUnion_le
      _ ≤ _ := by
          rw [card_range]; push_cast
          gcongr with j hj
          rw [← hrj]; exact hB j (mem_Icc.1 hj).1
  -- the sum
  have hJX : (J : ℝ) ≤ logb 2 X := by
    calc (J : ℝ) ≤ logb 2 N := natLog_le_logb N 2
      _ ≤ logb 2 X := Real.logb_le_logb_of_le one_lt_two (by
          have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN0
          linarith) hNX
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hJk : (J : ℝ) ^ k ≤ X ^ (ε / 2) :=
    (pow_le_pow_left₀ hJ0 hJX k).trans (hXe X hXe')
  have hrJ : r ^ J ≤ X ^ (1 - ϑ) := by
    have h2J : (2 : ℝ) ^ J ≤ X := by
      have := Nat.pow_log_le_self 2 hN0
      have : ((2 ^ J : ℕ) : ℝ) ≤ N := by exact_mod_cast this
      push_cast at this; linarith
    rw [← hrj, mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) h2J (by linarith)
  have hgeom : ∑ j ∈ Icc j0 J, K * (j : ℝ) ^ k * r ^ j ≤ K * (J : ℝ) ^ k * (r * r ^ J / (r - 1)) := by
    have hr0 : 0 < r - 1 := by linarith
    calc ∑ j ∈ Icc j0 J, K * (j : ℝ) ^ k * r ^ j ≤ ∑ j ∈ Icc j0 J, K * (J : ℝ) ^ k * r ^ j := by
          apply Finset.sum_le_sum; intro j hj
          have : (j : ℝ) ≤ J := by exact_mod_cast (mem_Icc.1 hj).2
          gcongr
      _ ≤ ∑ j ∈ range (J + 1), K * (J : ℝ) ^ k * r ^ j := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj; simp only [mem_Icc] at hj; simp only [mem_range]; omega
          · intro j _ _; have : 0 < r := by linarith
            positivity
      _ = K * (J : ℝ) ^ k * ∑ j ∈ range (J + 1), r ^ j := by rw [Finset.mul_sum]
      _ ≤ K * (J : ℝ) ^ k * (r * r ^ J / (r - 1)) := by
          gcongr
          rw [geom_sum_eq hr1.ne', div_le_div_iff_of_pos_right hr0, pow_succ]
          nlinarith [pow_pos (show (0 : ℝ) < r by linarith) J]
  have hXa : 1 ≤ X ^ (1 - 2 * c + ε) := Real.one_le_rpow hX1 (by linarith)
  have hexp : X ^ (ε / 2) * X ^ (1 - ϑ) ≤ X ^ (1 - 2 * c + ε) := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hr0 : 0 < r - 1 := by linarith
  have hKr : 0 ≤ K * r / (r - 1) := by have : 0 < r := by linarith
                                       positivity
  calc (((range (N + 1)).filter (Exc c)).card : ℝ)
      ≤ ((2 : ℝ) ^ j0 + 1) + K * (J : ℝ) ^ k * (r * r ^ J / (r - 1)) := hcard.trans (by linarith)
    _ ≤ ((2 : ℝ) ^ j0 + 1) + K * r / (r - 1) * (X ^ (ε / 2) * X ^ (1 - ϑ)) := by
        have e : K * (J : ℝ) ^ k * (r * r ^ J / (r - 1)) = K * r / (r - 1) * ((J : ℝ) ^ k * r ^ J) := by
          ring
        rw [e]
        gcongr
    _ ≤ ((2 : ℝ) ^ j0 + 1) * X ^ (1 - 2 * c + ε) + K * r / (r - 1) * X ^ (1 - 2 * c + ε) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hXa
    _ = A * X ^ (1 - 2 * c + ε) := by rw [hA]; ring

/-- **Corollary 6.7(i), many ones**, from any source of Theorem 6.6: for every `ε > 0` and every
large `L` there is a prime with exactly `L` binary digits and at least
`(1/2 + 1/(2 log₂(2+√3)) - ε) L` ones. -/
theorem many_ones_of (hG : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧
      (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧ (wt (n - p) : ℝ) ≤ (cRH + ε) * logb 2 n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ p : ℕ, p.Prime ∧ 2 ^ (L - 1) ≤ p ∧ p < 2 ^ L ∧
      (1 / 2 + 1 / (2 * logb 2 (2 + √3)) - ε) * L ≤ (wt p : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := hG ε hε
  refine ⟨n₀ + 2, fun L hL => ?_⟩
  set n := 2 ^ L - 1 with hn
  have hL2 : 2 ≤ L := by omega
  have hpow : n₀ + 2 ≤ 2 ^ L := le_trans hL (Nat.lt_two_pow_self).le
  obtain ⟨p, hp, hp1, hp2, hp3⟩ := hn₀ n (by omega)
  have h2L : (1 : ℕ) ≤ 2 ^ L := Nat.one_le_two_pow
  have hnR : (n : ℝ) = 2 ^ L - 1 := by rw [hn, Nat.cast_sub h2L]; push_cast; ring
  have hplt : p < 2 ^ L := by omega
  have hpge : 2 ^ (L - 1) ≤ p := by
    have h4 : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h7 : (2 : ℝ) ^ (L - 1) ≤ 7 * (n : ℝ) / 8 := by
      rw [hnR, h4]
      have : (2 : ℝ) ≤ 2 ^ (L - 1) := by
        have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 1 ≤ L - 1 by omega)
        simpa using this
      nlinarith
    have : (2 : ℝ) ^ (L - 1) < p := lt_of_le_of_lt h7 hp1
    exact_mod_cast this.le
  refine ⟨p, hp, hpge, hplt, ?_⟩
  -- `n - p` is the complement of `p` in `L` bits
  have hcompl := wt_compl L p hplt
  have hlog : logb 2 (n : ℝ) ≤ L := by
    have hn1 : (1 : ℝ) ≤ n := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    rw [Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
    rw [Real.rpow_natCast, hnR]; linarith
  have hc0 : 0 ≤ cRH + ε := by linarith [cRH_bounds.1]
  have hwt : (wt (n - p) : ℝ) ≤ (cRH + ε) * L :=
    hp3.trans (mul_le_mul_of_nonneg_left hlog hc0)
  have hsum : (wt (n - p) : ℝ) + wt p = L := by exact_mod_cast hcompl
  have hc : 1 / 2 + 1 / (2 * logb 2 (2 + √3)) = 1 - cRH := by unfold cRH; ring
  rw [hc]
  nlinarith

/-- **Corollary 6.7(ii), second half**: for `c > c_RH` only finitely many `n` are exceptional at
budget `c log₂ n` (from any source of Theorem 6.6). -/
theorem exceptional_finite (hG : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧
      (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧ (wt (n - p) : ℝ) ≤ (cRH + ε) * logb 2 n)
    (c : ℝ) (hc : cRH < c) : {n : ℕ | Exc c n}.Finite := by
  obtain ⟨n₀, h⟩ := hG (c - cRH) (by linarith)
  apply (Set.finite_lt_nat n₀).subset
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp, -, hpn, hw⟩ := h n hlt
  exact hn ⟨p, hp, hpn, by rwa [show cRH + (c - cRH) = c by ring] at hw⟩

end

end E4

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Step 6 of the growing-budget theorem: exact constants and final counting

The analytic coefficient and energy estimates are local hypotheses, not axioms declared by
this file. The results below do not formalize Steps 1–5 or prove Theorem 6.1 from only its
literature inputs.
-/

namespace E8.Assembly

open Finset
open scoped BigOperators

/-- The number of bits in each of the two binary blocks. -/
def blockBits (k : ℕ) : ℕ := (k - 1) / 25

/-- The number of powers in the long average. -/
def longBudget (k : ℕ) : ℕ := k - 1 - 2 * blockBits k

lemma budget_exact {k : ℕ} (hk : 1 ≤ k) :
    longBudget k + 2 * blockBits k + 1 = k := by
  unfold longBudget blockBits
  omega

lemma budget_bounds {k : ℕ} (hk : 3 ≤ k) :
    2 ≤ longBudget k ∧ 25 * longBudget k ≥ 23 * (k - 1) ∧
      k ≤ 25 * blockBits k + 25 := by
  unfold longBudget blockBits
  omega

noncomputable def decay (k : ℕ) : ℝ := Real.exp (-(k : ℝ) / 200)

/-- The four terms in the local odd exceptional-set bound. -/
noncomputable def loss (k : ℕ) (Y : ℝ) : ℝ :=
  (1 - (1 : ℝ) / 350) ^ (2 * longBudget k - 2) +
  ((2 : ℝ) ^ blockBits k) ^ (-(1 / 4 : ℝ)) +
  ((2 : ℝ) ^ blockBits k) ^ (-(1 / 2 : ℝ)) + Y ^ (-(7 / 1000 : ℝ))

private lemma log_two_bounds : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have h := Real.add_one_lt_exp (x := -Real.log 2) (by
    have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith)
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  constructor
  · linarith
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith

/-- The three budget-dependent rates and the retained-shell rate strictly exceed `1/200`. -/
lemma decay_rate_margins :
    (1 / 200 : ℝ) < 23 / 4375 ∧
    (1 / 200 : ℝ) < Real.log 2 / 100 ∧
    (1 / 200 : ℝ) < Real.log 2 / 50 ∧
    (1 / 200 : ℝ) < (99 / 100) * (7 / 1000) := by
  have h := log_two_bounds.1
  refine ⟨by norm_num, by linarith, by linarith, by norm_num⟩

/-- The lower edge of the last retained shell, expressed in logarithms. -/
lemma dyadic_log_lower {X Y : ℝ} (hX : 0 < X)
    (hY : X ^ (99 / 100 : ℝ) / 2 ≤ Y) :
    (99 / 100 : ℝ) * Real.log X - Real.log 2 ≤ Real.log Y := by
  have h := Real.log_le_log (by positivity : 0 < X ^ (99 / 100 : ℝ) / 2) hY
  rwa [Real.log_div (by positivity) (by norm_num), Real.log_rpow hX] at h

lemma local_log_budgets {X Y : ℝ} {k : ℕ} (hX : 0 < X) (hk : 3 ≤ k)
    (hkX : (k : ℝ) ≤ Real.log X) (hY : X ^ (99 / 100 : ℝ) / 2 ≤ Y) :
    (longBudget k : ℝ) ≤ (11 / 10 : ℝ) * Real.log Y ∧
      (blockBits k : ℝ) ≤ (2 / 5 : ℝ) * Real.log Y := by
  have ha := dyadic_log_lower hX hY
  have hb := log_two_bounds.2
  have hc : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hd := budget_exact (k := k) (by omega)
  have hd' : (longBudget k : ℝ) + 2 * blockBits k + 1 = k := by exact_mod_cast hd
  have he : (0 : ℝ) ≤ longBudget k := by positivity
  have hf : (0 : ℝ) ≤ blockBits k := by positivity
  have hg : 25 * (blockBits k : ℝ) + 1 ≤ k := by
    exact_mod_cast (show 25 * blockBits k + 1 ≤ k by unfold blockBits; omega)
  constructor <;> linarith

lemma loss_le {X Y : ℝ} {k : ℕ} (hX : 0 < X) (hk : 3 ≤ k)
    (hkX : (k : ℝ) ≤ Real.log X) (hY : X ^ (99 / 100 : ℝ) / 2 ≤ Y) :
    loss k Y ≤ 4 * Real.exp (1 / 8) * decay k := by
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hY
  obtain ⟨hh, hh', hb⟩ := budget_bounds hk
  have hk1 : 1 ≤ k := by omega
  have hhR : 23 * ((k : ℝ) - 1) ≤ 25 * (longBudget k : ℝ) := by
    have hcast : (23 : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ 25 * (longBudget k : ℝ) := by
      exact_mod_cast hh'
    simpa only [Nat.cast_sub hk1, Nat.cast_one] using hcast
  have hbR : (k : ℝ) ≤ 25 * (blockBits k : ℝ) + 25 := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ blockBits k := by positivity
  have hLog2 := log_two_bounds
  have hbit := mul_le_mul_of_nonneg_left hLog2.1.le hb0
  have hTiny := dyadic_log_lower hX hY
  let E := Real.exp (1 / 8 - (k : ℝ) / 200)
  have hA : (1 - (1 : ℝ) / 350) ^ (2 * longBudget k - 2) ≤ E := by
    calc
      _ ≤ Real.exp (-(1 : ℝ) / 350) ^ (2 * longBudget k - 2) :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 : ℝ) / 350)]) _
      _ = Real.exp ((-(1 : ℝ) / 350) * ((2 * longBudget k - 2 : ℕ) : ℝ)) := by
        rw [mul_comm (-(1 : ℝ) / 350), Real.exp_nat_mul]
      _ ≤ E := by
        apply Real.exp_le_exp.mpr
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * longBudget k)]
        push_cast
        linarith
  have hB (r : ℝ) (hr : r = 1 / 4 ∨ r = 1 / 2) :
      ((2 : ℝ) ^ blockBits k) ^ (-r) ≤ E := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    apply Real.exp_le_exp.mpr
    have hr0 : 0 ≤ r := by rcases hr with rfl | rfl <;> norm_num
    calc
      _ ≤ ((blockBits k : ℝ) * (1 / 2)) * (-r) :=
        mul_le_mul_of_nonpos_right hbit (neg_nonpos.mpr hr0)
      _ ≤ _ := by rcases hr with rfl | rfl <;> linarith
  have hD : Y ^ (-(7 / 1000 : ℝ)) ≤ E := by
    rw [Real.rpow_def_of_pos hy]
    apply Real.exp_le_exp.mpr
    linarith
  calc
    loss k Y ≤ 4 * E := by
      unfold loss
      linarith [hB (1 / 4) (Or.inl rfl), hB (1 / 2) (Or.inr rfl)]
    _ = _ := by
      dsimp [E, decay]
      rw [sub_eq_add_neg, Real.exp_add, neg_div]
      ring

/-- The omitted range is at most one copy of the desired global bound. -/
lemma cutoff_le {X : ℝ} {k : ℕ} (hX : 0 < X) (hkX : (k : ℝ) ≤ Real.log X) :
    X ^ (99 / 100 : ℝ) ≤ X * decay k := by
  have hlog : 0 ≤ Real.log X := le_trans (by positivity : 0 ≤ (k : ℝ)) hkX
  rw [Real.rpow_def_of_pos hX]
  calc
    _ ≤ Real.exp (Real.log X + (-(k : ℝ) / 200)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log hX, decay]

/-- One prime and at most `k` powers of 2. The list allows repeated powers and `2^0`. -/
def Representable (k n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ es : List ℕ, es.length ≤ k ∧ n = p + (es.map (fun e => 2 ^ e)).sum

lemma representable_mono {k K n : ℕ} (h : k ≤ K) (hr : Representable k n) :
    Representable K n := by
  obtain ⟨p, hp, es, hlen, heq⟩ := hr
  exact ⟨p, hp, es, hlen.trans h, heq⟩

/-- Adjoin a single `2^0` to represent the successor. -/
lemma representable_succ {k n : ℕ} (hr : Representable k n) : Representable (k + 1) (n + 1) := by
  obtain ⟨p, hp, es, hlen, heq⟩ := hr
  refine ⟨p, hp, 0 :: es, ?_, ?_⟩
  · simpa only [List.length_cons] using Nat.succ_le_succ hlen
  · simp only [List.map_cons, List.sum_cons, pow_zero]
    omega

noncomputable def bad (k N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (fun n => ¬ Representable k n)

noncomputable def oddBad (k N : ℕ) : Finset ℕ := by
  classical
  exact (bad k N).filter Odd

/-- Real shell endpoints avoid rounding the dyadic scale when `N` is odd. -/
noncomputable def oddShell (k N : ℕ) (Y : ℝ) : Finset ℕ := by
  classical
  exact (oddBad k N).filter (fun n => Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)

lemma bad_card_le (k N : ℕ) : (bad k N).card ≤ N := by
  classical
  unfold bad
  simpa [Nat.card_Icc] using (Finset.card_filter_le (s := Icc 1 N) (fun n => ¬ Representable k n))

lemma oddBad_card_le (k N : ℕ) : (oddBad k N).card ≤ N := by
  classical
  exact (Finset.card_filter_le (s := bad k N) Odd).trans (bad_card_le k N)

/-- Every exception at budget `k` is either an odd exception at budget `k-1`, or the
successor of one. Both parity classes are counted; the proof does not assume that even
and odd counts are equal. -/
lemma bad_card_le_twice_odd {k N : ℕ} (hk : 1 ≤ k) :
    (bad k N).card ≤ 2 * (oddBad (k - 1) N).card := by
  classical
  have hsubset : bad k N ⊆ oddBad (k - 1) N ∪ (oddBad (k - 1) N).image Nat.succ := by
    intro n hn
    obtain ⟨⟨hn1', hnN'⟩, hnr⟩ :=
      (by simpa only [bad, Finset.mem_filter, Finset.mem_Icc] using hn :
        (1 ≤ n ∧ n ≤ N) ∧ ¬ Representable k n)
    rcases Nat.even_or_odd n with he | ho
    · apply Finset.mem_union.mpr
      right
      have hPred : n - 1 + 1 = n := by omega
      have ho' : Odd (n - 1) := by
        obtain ⟨t, ht⟩ := he
        refine ⟨t - 1, ?_⟩
        omega
      have hnr' : ¬ Representable (k - 1) (n - 1) := by
        intro hr
        have hh := representable_succ hr
        have hK : k - 1 + 1 = k := by omega
        rw [hK, hPred] at hh
        exact hnr hh
      apply Finset.mem_image.mpr
      refine ⟨n - 1, ?_, hPred⟩
      simp only [oddBad, bad, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨by obtain ⟨t, ht⟩ := he; omega, by omega⟩, hnr'⟩, ho'⟩
    · apply Finset.mem_union.mpr
      left
      simp only [oddBad, bad, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨hn1', hnN'⟩, fun hr => hnr (representable_mono (Nat.sub_le _ _) hr)⟩, ho⟩
  calc
    _ ≤ (oddBad (k - 1) N ∪ (oddBad (k - 1) N).image Nat.succ).card := Finset.card_le_card hsubset
    _ ≤ (oddBad (k - 1) N).card + ((oddBad (k - 1) N).image Nat.succ).card := Finset.card_union_le _ _
    _ ≤ _ := by have h : ((oddBad (k - 1) N).image Nat.succ).card ≤ (oddBad (k - 1) N).card := Finset.card_image_le; omega

/-- The analytic inputs at one shell. `full` and `removed` are the Fourier coefficients before
and after isolating (but not yet subtracting) the low-zero piece, respectively. `energy` is
the squared norm after subtraction. The last field assumes the result of combining the
energy bounds of Steps 1–5; the preceding field is the required Parseval/Bessel bound. -/
def LocalVariance (k N : ℕ) (Y C : ℝ) : Prop :=
  ∃ (full removed : ℕ → ℂ) (energy : ℝ),
    (∀ n ∈ oddShell (k - 1) N Y, full n = -2) ∧
    (∀ n ∈ oddShell (k - 1) N Y, ‖removed n‖ ≤ 1 / 2) ∧
    (∑ n ∈ oddShell (k - 1) N Y, ‖full n - removed n‖ ^ 2) ≤ energy ∧
    energy ≤ C * Y * loss k Y

/-- Remove a coefficient of norm at most `1/2` from `-2`; each exception then costs at
least `9/4` of corrected squared energy. -/
lemma oddShell_bound {k N : ℕ} {Y C : ℝ} (hV : LocalVariance k N Y C) :
    ((oddShell (k - 1) N Y).card : ℝ) ≤ C * Y * loss k Y := by
  classical
  obtain ⟨full, low, energy, hfull, hlow, hparseval, henergy⟩ := hV
  have hterm (n : ℕ) (hn : n ∈ oddShell (k - 1) N Y) :
      (9 / 4 : ℝ) ≤ ‖full n - low n‖ ^ 2 := by
    have htri := norm_add_le (full n - low n) (low n)
    rw [sub_add_cancel, hfull n hn, norm_neg, Complex.norm_ofNat] at htri
    have hge : (3 / 2 : ℝ) ≤ ‖full n - low n‖ := by
      rw [hfull n hn]
      linarith [hlow n hn]
    nlinarith [sq_nonneg (‖full n - low n‖ - 3 / 2)]
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (0 : ℝ) ≤ (oddShell (k - 1) N Y).card := by positivity
  linarith

/-- Dyadic summation by strong induction on the top endpoint. Passing from `N` to
`N/2` uses natural division in the count and real division in the shell width. The
result pays the omitted range only once, including for odd top endpoints. -/
theorem oddBad_dyadic {r B : ℕ} {cutoff scale : ℝ} (hcutoff : 0 ≤ cutoff) (hscale : 0 ≤ scale)
    (hblock : ∀ N : ℕ, N ≤ B → cutoff ≤ (N : ℝ) →
      ((oddShell r N ((N : ℝ) / 2)).card : ℝ) ≤ (N : ℝ) / 2 * scale) :
    ((oddBad r B).card : ℝ) ≤ (B : ℝ) * scale + cutoff := by
  classical
  have hmain (N : ℕ) : N ≤ B → ((oddBad r N).card : ℝ) ≤ (N : ℝ) * scale + cutoff := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro hNB
      by_cases hcut : cutoff ≤ (N : ℝ)
      · by_cases hN : N = 0
        · subst N
          simpa [oddBad, bad] using hcutoff
        have hhalf : N / 2 < N := by omega
        have hrec := ih (N / 2) hhalf (by omega)
        have hlocal := hblock N hNB hcut
        have hsub : oddBad r N ⊆ oddBad r (N / 2) ∪ oddShell r N ((N : ℝ) / 2) := by
          intro n hn
          obtain ⟨⟨⟨hn1, hnN⟩, hnr⟩, ho⟩ :=
            (by simpa only [oddBad, bad, Finset.mem_filter, Finset.mem_Icc] using hn :
              ((1 ≤ n ∧ n ≤ N) ∧ ¬ Representable r n) ∧ Odd n)
          apply Finset.mem_union.mpr
          by_cases hnHalf : n ≤ N / 2
          · left
            simpa only [oddBad, bad, Finset.mem_filter, Finset.mem_Icc] using ⟨⟨⟨hn1, hnHalf⟩, hnr⟩, ho⟩
          · right
            have hlo : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show N ≤ 2 * n by omega)
            have hhi : (n : ℝ) ≤ N := by exact_mod_cast hnN
            exact Finset.mem_filter.mpr ⟨hn, by constructor <;> linarith⟩
        have hadd := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have haddR : ((oddBad r N).card : ℝ) ≤
            ((oddBad r (N / 2)).card : ℝ) + ((oddShell r N ((N : ℝ) / 2)).card : ℝ) := by
          exact_mod_cast hadd
        have hdiv : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
          have hh : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ N := by
            exact_mod_cast (show 2 * (N / 2) ≤ N by omega)
          linarith
        linarith [mul_le_mul_of_nonneg_right hdiv hscale]
      · have htriv : ((oddBad r N).card : ℝ) ≤ N := by exact_mod_cast (oddBad_card_le r N)
        have hnonneg : (0 : ℝ) ≤ (N : ℝ) * scale := by positivity
        linarith
  exact hmain B le_rfl

/-- Uniform conditional conclusion. `K₀` is the minimum budget at which the local
analytic inputs are available. The bound uses absolute constant
`2 * (4 * C * exp (1/8) + 1) + exp (K₀/200)`; small budgets use the trivial count.
The theorem is conditional on `LocalVariance`, not only on the paper's literature inputs. -/
theorem exceptional_bound_of_localVariance {C X₀ : ℝ} (hC : 0 ≤ C) (K₀ : ℕ)
    (hLocal : ∀ (X : ℝ) (k N : ℕ), X₀ ≤ X → 0 < X → 3 ≤ k → K₀ ≤ k →
      (k : ℝ) ≤ Real.log X → (N : ℝ) ≤ X → X ^ (99 / 100 : ℝ) ≤ (N : ℝ) →
      LocalVariance k N ((N : ℝ) / 2) C) :
    ∀ (X : ℝ) (k : ℕ), X₀ ≤ X → 0 < X → 3 ≤ k → (k : ℝ) ≤ Real.log X →
      ((bad k ⌊X⌋₊).card : ℝ) ≤
        (2 * (4 * C * Real.exp (1 / 8) + 1) + Real.exp ((K₀ : ℝ) / 200)) * X * decay k := by
  intro X k hX₀ hX hk hkX
  let B := ⌊X⌋₊
  let A := 4 * C * Real.exp (1 / 8)
  have hB : (B : ℝ) ≤ X := Nat.floor_le hX.le
  have hD : 0 ≤ decay k := (Real.exp_pos _).le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAX : 0 ≤ 2 * (A + 1) * X * decay k := by positivity
  change ((bad k B).card : ℝ) ≤ (2 * (A + 1) + Real.exp ((K₀ : ℝ) / 200)) * X * decay k
  by_cases hK : K₀ ≤ k
  · have hscale : 0 ≤ A * decay k := mul_nonneg hA hD
    have hdy := oddBad_dyadic (r := k - 1) (B := B) (cutoff := X ^ (99 / 100 : ℝ))
      (by positivity) hscale
    have ht := hdy (by
      intro N hNB hcut
      have hNX : (N : ℝ) ≤ X := (by exact_mod_cast hNB : (N : ℝ) ≤ B).trans hB
      have hvar := oddShell_bound (hLocal X k N hX₀ hX hk hK hkX hNX hcut)
      have hY : X ^ (99 / 100 : ℝ) / 2 ≤ (N : ℝ) / 2 := by linarith
      have hd := loss_le hX hk hkX hY
      calc
        _ ≤ C * ((N : ℝ) / 2) * loss k ((N : ℝ) / 2) := hvar
        _ ≤ C * ((N : ℝ) / 2) * (4 * Real.exp (1 / 8) * decay k) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
        _ = _ := by dsimp [A]; ring)
    have hLift : ((bad k B).card : ℝ) ≤ 2 * ((oddBad (k - 1) B).card : ℝ) := by
      exact_mod_cast (bad_card_le_twice_odd (N := B) (k := k) (by omega))
    have hM := mul_le_mul_of_nonneg_right hB hscale
    have hE : 0 ≤ Real.exp ((K₀ : ℝ) / 200) * X * decay k := by positivity
    linarith [cutoff_le hX hkX]
  · have hsmall : ((k : ℝ) / 200) ≤ (K₀ : ℝ) / 200 := by
      have hh : (k : ℝ) ≤ K₀ := by exact_mod_cast (show k ≤ K₀ by omega)
      linarith
    have hOne : 1 ≤ Real.exp ((K₀ : ℝ) / 200) * decay k := by
      rw [decay, ← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hTriv : ((bad k B).card : ℝ) ≤ B := by exact_mod_cast (bad_card_le k B)
    linarith [mul_le_mul_of_nonneg_left hOne hX.le]

end E8.Assembly

import E5.WeightedMomentBarrierScaleSums

/-!
# Prescribed-digit cylinders: the perturbation is exponentially small

`cylinderPerturbation_of_compensation`: for a compensation `(S, w)` at `c < cRH` with the cell count,
`|Σ_{p ∈ Cyl prime} (w p − 1)| ≤ C e^{−δL} |Cyl| / L` uniformly over cylinders of codimension `≤ 0.0021 L`
(fixed leading bit), with `e^{−δ} = 99/100`.

* Only band `L` can carry modified primes (the leading bit is prescribed); `|w p − 1| ≤ 1`.
* Long cells (`len > 2^{⌊L/4⌋}`): at most `C 2^L L² / 2^{⌊L/4⌋}` integers (`long_cells_len_le`).
* Short cells: each touches a forbidden prime `p₀` (`L − wt p₀ ≤ cL < L/4`), and shares the bits
  `≥ ⌊L/4⌋` with it, so the free bits `F = [⌊L/4⌋, L) ∖ P` of an affected integer contain at most `⌊L/4⌋`
  zeros. Chernoff at `z = 3/4` over the cylinder (`sum_prod_bits`): at most `(4/3)^{⌊L/4⌋}(7/8)^{|F|} |Cyl|`.
* Numerics by `400`-th powers: `(4/3)^{100}(7/8)^{299} ≤ (49/50)^{400}` and `2^{-99} ≤ (49/50)^{400}`.
-/

namespace Erdos10.WeightedBarrier

open Filter Finset
open scoped Classical Topology

noncomputable section

namespace Cyl

/-! ### Bits -/

lemma testBit_two_mul_add (t : ℕ) (b : Bool) :
    (2 * t + b.toNat).testBit 0 = b ∧ ∀ i, (2 * t + b.toNat).testBit (i + 1) = t.testBit i := by
  constructor
  · rw [Nat.testBit_zero]; cases b <;> simp <;> omega
  · intro i
    rw [Nat.testBit_succ]
    congr 1
    cases b <;> simp <;> omega

/-- **Product formula over the binary digits.** -/
theorem sum_prod_bits (L : ℕ) : ∀ f : ℕ → Bool → ℝ,
    ∑ p ∈ range (2 ^ L), ∏ i ∈ range L, f i (p.testBit i) = ∏ i ∈ range L, (f i false + f i true) := by
  induction L with
  | zero => intro f; simp
  | succ L ih =>
    intro f
    rw [pow_succ', E4.sum_range_two_mul, Finset.prod_range_succ']
    have h0 := testBit_two_mul_add
    have e : ∀ t, ∏ i ∈ range (L + 1), f i ((2 * t).testBit i) =
        f 0 false * ∏ i ∈ range L, f (i + 1) (t.testBit i) := by
      intro t
      have := h0 t false
      simp only [Bool.toNat_false, add_zero] at this
      rw [Finset.prod_range_succ', this.1, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [this.2]
    have e' : ∀ t, ∏ i ∈ range (L + 1), f i ((2 * t + 1).testBit i) =
        f 0 true * ∏ i ∈ range L, f (i + 1) (t.testBit i) := by
      intro t
      have := h0 t true
      simp only [Bool.toNat_true] at this
      rw [Finset.prod_range_succ', this.1, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [this.2]
    simp only [e, e', ← add_mul, ← Finset.mul_sum]
    rw [ih (fun i b => f (i + 1) b), mul_comm]

lemma card_testBit (L : ℕ) : ∀ n : ℕ, n < 2 ^ L → ((range L).filter (fun i => n.testBit i)).card = E4.wt n := by
  induction L with
  | zero => intro n hn; simp at hn; subst hn; simp [E4.wt_zero]
  | succ L ih =>
    intro n hn
    have hn2 : n / 2 < 2 ^ L := by rw [pow_succ] at hn; omega
    rw [Finset.card_filter, Finset.sum_range_succ', E4.wt_def n, ← ih (n / 2) hn2, Finset.card_filter]
    have e1 : ∀ i, n.testBit (i + 1) = (n / 2).testBit i := fun i => Nat.testBit_succ n i
    simp only [e1, Nat.testBit_zero]
    rw [add_comm]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

lemma card_not_testBit {L n : ℕ} (hn : n < 2 ^ L) :
    ((range L).filter (fun i => n.testBit i = false)).card = L - E4.wt n := by
  have h := Finset.card_filter_add_card_filter_not (s := range L) (fun i => n.testBit i = true)
  rw [card_testBit L n hn, card_range] at h
  have e : (range L).filter (fun i => n.testBit i = false) = (range L).filter (fun i => ¬ n.testBit i = true) := by
    ext i; simp
  rw [e]; omega

lemma testBit_eq_of_div {p q j i : ℕ} (h : p / 2 ^ j = q / 2 ^ j) (hji : j ≤ i) :
    p.testBit i = q.testBit i := by
  have e : i = (i - j) + j := by omega
  rw [e, ← Nat.testBit_div_two_pow, ← Nat.testBit_div_two_pow, h]

lemma div_eq_of_mem {J : Cell} {n : ℕ} (h : n ∈ J.points) : n / 2 ^ J.level = J.index := by
  have h2 : 0 < 2 ^ J.level := by positivity
  simp only [Cell.points, Cell.lo, Cell.hi, Cell.len, Finset.mem_Ico] at h
  apply le_antisymm
  · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul h2).2 h.2)
  · exact (Nat.le_div_iff_mul_le h2).2 h.1

lemma band_unique {L L' p : ℕ} (hL : 0 < L) (hL' : 0 < L') (h1 : 2 ^ (L - 1) ≤ p) (h2 : p < 2 ^ L)
    (h1' : 2 ^ (L' - 1) ≤ p) (h2' : p < 2 ^ L') : L = L' := by
  have hp : p ≠ 0 := by have := Nat.one_le_two_pow (n := L - 1); omega
  have a := (Nat.log_eq_iff (b := 2) (m := L - 1) (n := p) (Or.inr ⟨by norm_num, hp⟩)).2
    ⟨h1, by rw [show L - 1 + 1 = L by omega]; exact h2⟩
  have b := (Nat.log_eq_iff (b := 2) (m := L' - 1) (n := p) (Or.inr ⟨by norm_num, hp⟩)).2
    ⟨h1', by rw [show L' - 1 + 1 = L' by omega]; exact h2'⟩
  omega

/-! ### The cylinder sums -/

/-- indicator form of the cylinder constraint at one digit -/
def cylF (P : Finset ℕ) (v : ℕ → Bool) (i : ℕ) (b : Bool) : ℝ := if i ∈ P then (if b = v i then 1 else 0) else 1

/-- the Chernoff weight at one digit -/
def chF (F : Finset ℕ) (i : ℕ) (b : Bool) : ℝ := if i ∈ F ∧ b = false then 3 / 4 else 1

lemma prod_cylF (L : ℕ) (P : Finset ℕ) (v : ℕ → Bool) (hP : P ⊆ range L) (p : ℕ) :
    ∏ i ∈ range L, cylF P v i (p.testBit i) = if (∀ i ∈ P, p.testBit i = v i) then 1 else 0 := by
  split_ifs with h
  · apply Finset.prod_eq_one
    intro i _
    unfold cylF
    split_ifs with h1 h2 <;> first | rfl | exact absurd (h i h1) h2
  · push_neg at h
    obtain ⟨i, hi, hne⟩ := h
    apply Finset.prod_eq_zero (hP hi)
    unfold cylF
    rw [if_pos hi, if_neg hne]

lemma prod_chF (L : ℕ) (F : Finset ℕ) (p : ℕ) :
    ∏ i ∈ range L, chF F i (p.testBit i) =
      (3 / 4 : ℝ) ^ ((range L).filter (fun i => i ∈ F ∧ p.testBit i = false)).card := by
  unfold chF
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- the cylinder of the interface -/
lemma card_cylinder (L : ℕ) (P : Finset ℕ) (v : ℕ → Bool) (hP : P ⊆ range L) :
    ((cylinder L P v).card : ℝ) = ∏ i ∈ range L, (cylF P v i false + cylF P v i true) := by
  rw [← sum_prod_bits L (cylF P v)]
  simp only [prod_cylF L P v hP]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

lemma card_cylinder_eq (L : ℕ) (P : Finset ℕ) (v : ℕ → Bool) (hP : P ⊆ range L) :
    ((cylinder L P v).card : ℝ) = 2 ^ (L - P.card) := by
  rw [card_cylinder L P v hP]
  have e : ∀ i ∈ range L, cylF P v i false + cylF P v i true = if i ∈ P then 1 else 2 := by
    intro i _
    unfold cylF
    by_cases h1 : i ∈ P
    · rw [if_pos h1, if_pos h1, if_pos h1]; cases v i <;> norm_num
    · rw [if_neg h1, if_neg h1, if_neg h1]; norm_num
  rw [Finset.prod_congr rfl e, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have h := Finset.card_filter_add_card_filter_not (s := range L) (fun i => i ∈ P)
  have hf : (range L).filter (fun i => i ∈ P) = P := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨fun h => h.2, fun h => ⟨mem_range.1 (hP h), h⟩⟩
  rw [hf, card_range] at h
  omega

/-- **Chernoff over a cylinder.** -/
theorem chernoff_cyl (L : ℕ) (P : Finset ℕ) (v : ℕ → Bool) (hP : P ⊆ range L) (F : Finset ℕ)
    (hF : F ⊆ range L) (hPF : Disjoint P F) (K : ℕ) :
    (((cylinder L P v).filter (fun p => ((range L).filter (fun i => i ∈ F ∧ p.testBit i = false)).card ≤ K)).card : ℝ) ≤
      (4 / 3 : ℝ) ^ K * (7 / 8 : ℝ) ^ F.card * (cylinder L P v).card := by
  set z : ℕ → ℕ := fun p => ((range L).filter (fun i => i ∈ F ∧ p.testBit i = false)).card with hz
  -- the generating sum
  have hgen : ∑ p ∈ cylinder L P v, (3 / 4 : ℝ) ^ z p = (7 / 8 : ℝ) ^ F.card * (cylinder L P v).card := by
    have h1 : ∑ p ∈ cylinder L P v, (3 / 4 : ℝ) ^ z p =
        ∑ p ∈ range (2 ^ L), ∏ i ∈ range L, (cylF P v i (p.testBit i) * chF F i (p.testBit i)) := by
      unfold cylinder
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.prod_mul_distrib, prod_cylF L P v hP, prod_chF]
      split_ifs <;> simp [hz]
    rw [h1, sum_prod_bits L (fun i b => cylF P v i b * chF F i b), card_cylinder L P v hP]
    have e : ∀ i ∈ range L, cylF P v i false * chF F i false + cylF P v i true * chF F i true =
        (if i ∈ F then 7 / 8 else 1) * (cylF P v i false + cylF P v i true) := by
      intro i _
      unfold cylF chF
      by_cases hiF : i ∈ F
      · have hiP : i ∉ P := Finset.disjoint_right.1 hPF hiF
        simp [hiF, hiP]; norm_num
      · simp [hiF]
    rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one]
    congr 2
    have : (range L).filter (fun i => i ∈ F) = F := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨fun h => h.2, fun h => ⟨mem_range.1 (hF h), h⟩⟩
    rw [this]
  calc (((cylinder L P v).filter (fun p => z p ≤ K)).card : ℝ)
      = ∑ p ∈ (cylinder L P v).filter (fun p => z p ≤ K), (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ p ∈ (cylinder L P v).filter (fun p => z p ≤ K), (4 / 3 : ℝ) ^ K * (3 / 4 : ℝ) ^ z p := by
        apply Finset.sum_le_sum
        intro p hp
        have hk := (Finset.mem_filter.1 hp).2
        have h1 : (3 / 4 : ℝ) ^ K ≤ (3 / 4 : ℝ) ^ z p := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        have h2 : (4 / 3 : ℝ) ^ K * (3 / 4 : ℝ) ^ K = 1 := by rw [← mul_pow]; norm_num
        nlinarith [pow_pos (show (0 : ℝ) < 4 / 3 by norm_num) K]
    _ ≤ ∑ p ∈ cylinder L P v, (4 / 3 : ℝ) ^ K * (3 / 4 : ℝ) ^ z p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (4 / 3 : ℝ) ^ K * (7 / 8 : ℝ) ^ F.card * (cylinder L P v).card := by
        rw [← Finset.mul_sum, hgen, mul_assoc]

/-! ### Numerics -/

set_option exponentiation.threshold 1000 in
lemma num_short {L K n : ℕ} (hK : 4 * K ≤ L) (hn : 299 * L ≤ 400 * n) :
    (4 / 3 : ℝ) ^ K * (7 / 8 : ℝ) ^ n ≤ (49 / 50 : ℝ) ^ L := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (400 : ℕ) ≠ 0)]
  have h1 : ((4 / 3 : ℝ) ^ K) ^ 400 ≤ ((4 / 3 : ℝ) ^ 100) ^ L := by
    rw [← pow_mul, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : ((7 / 8 : ℝ) ^ n) ^ 400 ≤ ((7 / 8 : ℝ) ^ 299) ^ L := by
    rw [← pow_mul, ← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3 : (4 / 3 : ℝ) ^ 100 * (7 / 8 : ℝ) ^ 299 ≤ (49 / 50 : ℝ) ^ 400 := by norm_num
  calc ((4 / 3 : ℝ) ^ K * (7 / 8 : ℝ) ^ n) ^ 400 = ((4 / 3 : ℝ) ^ K) ^ 400 * ((7 / 8 : ℝ) ^ n) ^ 400 := by
        rw [mul_pow]
    _ ≤ ((4 / 3 : ℝ) ^ 100) ^ L * ((7 / 8 : ℝ) ^ 299) ^ L := by gcongr
    _ = ((4 / 3 : ℝ) ^ 100 * (7 / 8 : ℝ) ^ 299) ^ L := by rw [mul_pow]
    _ ≤ ((49 / 50 : ℝ) ^ 400) ^ L := pow_le_pow_left₀ (by positivity) h3 L
    _ = ((49 / 50 : ℝ) ^ L) ^ 400 := by rw [← pow_mul, ← pow_mul, mul_comm]

set_option exponentiation.threshold 1000 in
lemma num_long {L k : ℕ} (hk : 400 * k ≤ L) :
    (2 : ℝ) ^ k / 2 ^ (L / 4) ≤ 2 * (49 / 50 : ℝ) ^ L := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (400 : ℕ) ≠ 0)]
  have hd : (0 : ℝ) < (2 ^ (L / 4)) ^ 400 := by positivity
  rw [div_pow, div_le_iff₀ hd, mul_pow]
  have h1 : ((2 : ℝ) ^ k) ^ 400 ≤ (2 : ℝ) ^ L := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ (100 * L) ≤ (2 ^ (L / 4)) ^ 400 * 2 ^ 300 := by
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (1 / 2 ^ 99 : ℝ) ≤ (49 / 50 : ℝ) ^ 400 := by norm_num
  have e1 : (2 : ℝ) ^ L * 2 ^ (99 * L) = 2 ^ (100 * L) := by rw [← pow_add]; congr 1; ring
  have e2 : ((49 / 50 : ℝ) ^ L) ^ 400 = ((49 / 50 : ℝ) ^ 400) ^ L := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h4 : (1 : ℝ) ≤ ((49 / 50 : ℝ) ^ 400) ^ L * 2 ^ (99 * L) := by
    have : (1 / 2 ^ 99 : ℝ) ^ L ≤ ((49 / 50 : ℝ) ^ 400) ^ L := pow_le_pow_left₀ (by positivity) h3 L
    have e3 : (1 / 2 ^ 99 : ℝ) ^ L * 2 ^ (99 * L) = 1 := by
      rw [div_pow, one_pow, ← pow_mul, div_mul_cancel₀ _ (by positivity)]
    have : (1 / 2 ^ 99 : ℝ) ^ L * 2 ^ (99 * L) ≤ ((49 / 50 : ℝ) ^ 400) ^ L * 2 ^ (99 * L) :=
      mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  have h5 : (2 : ℝ) ^ 300 ≤ 2 ^ 400 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [e2]
  set Q := ((49 / 50 : ℝ) ^ 400) ^ L with hQ
  set D := ((2 : ℝ) ^ (L / 4)) ^ 400 with hD
  have hQ0 : 0 ≤ Q := by positivity
  calc ((2 : ℝ) ^ k) ^ 400 ≤ 2 ^ L := h1
    _ ≤ 2 ^ L * (Q * 2 ^ (99 * L)) := le_mul_of_one_le_right (by positivity) h4
    _ = Q * 2 ^ (100 * L) := by rw [← e1]; ring
    _ ≤ Q * (D * 2 ^ 300) := mul_le_mul_of_nonneg_left h2 hQ0
    _ ≤ Q * (D * 2 ^ 400) := by gcongr
    _ = 2 ^ 400 * Q * D := by ring

/-! ### Cells -/

lemma card_points' (J : Cell) : J.points.card = J.len := by
  unfold Cell.points; rw [Nat.card_Ico, Cell.hi_eq]; omega

lemma mem_band {L : ℕ} {J : Cell} (h : inBand L J) {p : ℕ} (hp : p ∈ J.points) :
    2 ^ (L - 1) ≤ p ∧ p < 2 ^ L := by
  obtain ⟨_, h1, h2⟩ := h
  simp only [Cell.points, Finset.mem_Ico] at hp
  simp only [bandBase] at h1
  exact ⟨h1.trans hp.1, lt_of_lt_of_le hp.2 h2⟩

lemma level_le_of_len {J : Cell} {k : ℕ} (h : (J.len : ℝ) ≤ (2 : ℝ) ^ k) : J.level ≤ k := by
  unfold Cell.len at h
  have : 2 ^ J.level ≤ 2 ^ k := by exact_mod_cast h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

lemma mem_cyl {L : ℕ} {P : Finset ℕ} {v : ℕ → Bool} {p : ℕ} (hp : p ∈ cylinder L P v) :
    p < 2 ^ L ∧ ∀ i ∈ P, p.testBit i = v i := by
  unfold cylinder at hp
  rw [Finset.mem_filter, Finset.mem_range] at hp
  exact hp

/-- **Short cells.** An integer of a short selected cell has few zeros among the high bits. -/
lemma short_zeros {c : ℝ} (hc : c < 1 / 4) {L : ℕ} (hL : 0 < L) {T : Finset Cell} (hv : ValidCells c L T)
    {J : Cell} (hJ : J ∈ T) (hlev : J.level ≤ L / 4) {p : ℕ} (hp : p ∈ J.points) (F : Finset ℕ)
    (hF : F ⊆ Finset.Ico (L / 4) L) :
    ((range L).filter (fun i => i ∈ F ∧ p.testBit i = false)).card ≤ L / 4 := by
  obtain ⟨p₀, hp₀, _, hf⟩ := hv.touchesForbidden J hJ
  have hband := mem_band (hv.inside J hJ) hp₀
  have hdiv : p / 2 ^ J.level = p₀ / 2 ^ J.level := by rw [div_eq_of_mem hp, div_eq_of_mem hp₀]
  have h1 : ((range L).filter (fun i => i ∈ F ∧ p.testBit i = false)) ⊆
      (range L).filter (fun i => p₀.testBit i = false) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    obtain ⟨hiL, hiF, hb⟩ := hi
    have hi4 : L / 4 ≤ i := (Finset.mem_Ico.1 (hF hiF)).1
    refine ⟨hiL, ?_⟩
    rw [← testBit_eq_of_div hdiv (hlev.trans hi4)]; exact hb
  have h2 := Finset.card_le_card h1
  rw [card_not_testBit hband.2] at h2
  unfold forbidden at hf
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have h3 : ((L - E4.wt p₀ : ℕ) : ℝ) < L / 4 := by nlinarith
  have h4 : 4 * (L - E4.wt p₀) < L := by
    have : ((4 * (L - E4.wt p₀) : ℕ) : ℝ) < L := by push_cast; linarith
    exact_mod_cast this
  omega

/-! ### The estimate at one length -/

set_option maxHeartbeats 1600000 in
theorem cyl_bound {c : ℝ} (hc : c < 1 / 4) {S : ℕ → Finset Cell} {w : Weights}
    (hw : Compensation c S w) {L : ℕ} (hL : 1 ≤ L) {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hcnt : ∀ j : ℕ, (((S L).filter (fun J => J.level = j)).card : ℝ) * (2 : ℝ) ^ (2 * j) ≤
      Cc * (bandBase L : ℝ) * (Real.log (bandBase L : ℝ)) ^ 2)
    {P : Finset ℕ} {v : ℕ → Bool} (hR : CylinderRange L P v) :
    |cylinderCount w L P v - cylinderCount unitWeights L P v| ≤
      (1 + 2 * Cc * (L : ℝ) ^ 2) * (49 / 50 : ℝ) ^ L * (cylinder L P v).card := by
  obtain ⟨hP, _, hLP, _, hvL, hcard⟩ := hR
  have hL0 : 0 < L := hL
  set cyl := cylinder L P v with hcyl
  set U := (S L).biUnion Cell.points with hU
  -- elements of the cylinder lie in band `L`
  have hcyl_band : ∀ p ∈ cyl, 2 ^ (L - 1) ≤ p ∧ p < 2 ^ L := by
    intro p hp
    obtain ⟨hlt, hbits⟩ := mem_cyl hp
    exact ⟨Nat.ge_two_pow_of_testBit ((hbits _ hLP).trans hvL), hlt⟩
  -- Step 1: the difference is carried by `U`
  have hstep1 : |cylinderCount w L P v - cylinderCount unitWeights L P v| ≤ (cyl.filter (· ∈ U)).card := by
    unfold cylinderCount
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ p ∈ cyl.filter Nat.Prime, |w p - unitWeights p| ≤ if p ∈ U then 1 else 0 := by
      intro p hp
      obtain ⟨hpc, hpr⟩ := Finset.mem_filter.1 hp
      have hb := hw.bounded p hpr
      split_ifs with hpU
      · simp only [unitWeights]; rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
      · have : w p = 1 := by
          apply hw.matchesOff p hpr
          intro L' J hJ hpJ
          by_cases hLL : L' = L
          · subst hLL; exact hpU (Finset.mem_biUnion.2 ⟨J, hJ, hpJ⟩)
          · have hin := (hw.valid L').inside J hJ
            have h1 := mem_band hin hpJ
            exact hLL (band_unique hin.1 hL0 h1.1 h1.2 (hcyl_band p hpc).1 (hcyl_band p hpc).2)
        simp [this, unitWeights]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (cyl.filter Nat.Prime).filter (· ∈ U) ⊆ cyl.filter (· ∈ U) := by
      intro p hp; simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1.1, hp.2⟩
    exact_mod_cast Finset.card_le_card hsub
  -- Step 2: split into short and long cells
  set F := Finset.Ico (L / 4) L \ P with hF
  set z : ℕ → ℕ := fun p => ((range L).filter (fun i => i ∈ F ∧ p.testBit i = false)).card with hz
  set Long := (S L).filter (fun J => (2 : ℝ) ^ (L / 4) < (J.len : ℝ)) with hLong
  have hsplit : cyl.filter (· ∈ U) ⊆ cyl.filter (fun p => z p ≤ L / 4) ∪ Long.biUnion Cell.points := by
    intro p hp
    obtain ⟨hpc, hpU⟩ := Finset.mem_filter.1 hp
    obtain ⟨J, hJ, hpJ⟩ := Finset.mem_biUnion.1 hpU
    rw [Finset.mem_union]
    by_cases hlen : (2 : ℝ) ^ (L / 4) < (J.len : ℝ)
    · right; exact Finset.mem_biUnion.2 ⟨J, Finset.mem_filter.2 ⟨hJ, hlen⟩, hpJ⟩
    · left
      push_neg at hlen
      refine Finset.mem_filter.2 ⟨hpc, ?_⟩
      exact short_zeros hc hL0 (hw.valid L) hJ (level_le_of_len hlen) hpJ F Finset.sdiff_subset
  -- Step 3: Chernoff on the short part
  have hFL : F ⊆ range L := fun i hi => by
    rw [Finset.mem_range]; exact (Finset.mem_Ico.1 (Finset.sdiff_subset hi)).2
  have hPF : Disjoint P F := Finset.disjoint_sdiff
  have hshort := chernoff_cyl L P v hP F hFL hPF (L / 4)
  have hPcard : 400 * P.card ≤ L := by
    have : ((400 * P.card : ℕ) : ℝ) ≤ L := by push_cast; nlinarith
    exact_mod_cast this
  have hFcard : 299 * L ≤ 400 * F.card := by
    have h1 : (Finset.Ico (L / 4) L).card - P.card ≤ F.card := Finset.le_card_sdiff P _
    rw [Nat.card_Ico] at h1
    have : L / 4 * 4 ≤ L := Nat.div_mul_le_self L 4
    omega
  have hnum1 := num_short (show 4 * (L / 4) ≤ L by omega) hFcard
  have hcyl0 : (0 : ℝ) ≤ cyl.card := by positivity
  have hshort' : ((cyl.filter (fun p => z p ≤ L / 4)).card : ℝ) ≤ (49 / 50 : ℝ) ^ L * cyl.card :=
    hshort.trans (mul_le_mul_of_nonneg_right hnum1 hcyl0)
  -- Step 4: the long part
  set A := Cc * (bandBase L : ℝ) * (Real.log (bandBase L : ℝ)) ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have hlong := long_cells_len_le (S L) hA0 (show (0 : ℝ) < 2 ^ (L / 4) by positivity) hcnt
  have hlongcard : ((Long.biUnion Cell.points).card : ℝ) ≤ 2 * A / 2 ^ (L / 4) := by
    refine le_trans ?_ hlong
    have := Finset.card_biUnion_le (s := Long) (t := Cell.points)
    have e : ∑ J ∈ Long, (J.points.card : ℝ) = ∑ J ∈ Long, (J.len : ℝ) :=
      Finset.sum_congr rfl fun J _ => by rw [card_points']
    rw [← e]
    exact_mod_cast this
  have hbase : (bandBase L : ℝ) = 2 ^ L / 2 := by
    unfold bandBase
    have : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    push_cast; rw [this]; ring
  have hlog : (Real.log (bandBase L : ℝ)) ^ 2 ≤ (L : ℝ) ^ 2 := by
    unfold bandBase
    push_cast
    rw [Real.log_pow]
    have h1 : (0 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) * Real.log 2 := by positivity
    have h2 : ((L - 1 : ℕ) : ℝ) * Real.log 2 ≤ L := by
      have := Real.log_two_lt_d9
      have : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
      nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    exact pow_le_pow_left₀ h1 h2 2
  have hcylc : (cyl.card : ℝ) = 2 ^ (L - P.card) := card_cylinder_eq L P v hP
  have hPL : P.card ≤ L := by
    have := Finset.card_le_card hP; rwa [card_range] at this
  have h2L : (2 : ℝ) ^ L = 2 ^ P.card * cyl.card := by
    rw [hcylc, ← pow_add]; congr 1; omega
  have hnum2 := num_long hPcard
  have hlong' : ((Long.biUnion Cell.points).card : ℝ) ≤ 2 * Cc * (L : ℝ) ^ 2 * (49 / 50 : ℝ) ^ L * cyl.card := by
    refine hlongcard.trans ?_
    have hd : (0 : ℝ) < 2 ^ (L / 4) := by positivity
    rw [div_le_iff₀ hd]
    have h1 : 2 * A ≤ Cc * (L : ℝ) ^ 2 * 2 ^ L := by
      have e : 2 * A = Cc * (2 * (bandBase L : ℝ)) * (Real.log (bandBase L : ℝ)) ^ 2 := by rw [hA]; ring
      have e2 : 2 * (bandBase L : ℝ) = 2 ^ L := by rw [hbase]; ring
      rw [e, e2]
      calc Cc * 2 ^ L * Real.log (bandBase L : ℝ) ^ 2 ≤ Cc * 2 ^ L * (L : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = _ := by ring
    have h2 : (2 : ℝ) ^ P.card ≤ 2 * (49 / 50 : ℝ) ^ L * 2 ^ (L / 4) := by
      rw [div_le_iff₀ hd] at hnum2; exact hnum2
    calc 2 * A ≤ Cc * (L : ℝ) ^ 2 * 2 ^ L := h1
      _ = Cc * (L : ℝ) ^ 2 * cyl.card * 2 ^ P.card := by rw [h2L]; ring
      _ ≤ Cc * (L : ℝ) ^ 2 * cyl.card * (2 * (49 / 50 : ℝ) ^ L * 2 ^ (L / 4)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  -- Step 5: assemble
  calc |cylinderCount w L P v - cylinderCount unitWeights L P v| ≤ (cyl.filter (· ∈ U)).card := hstep1
    _ ≤ ((cyl.filter (fun p => z p ≤ L / 4) ∪ Long.biUnion Cell.points).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsplit
    _ ≤ ((cyl.filter (fun p => z p ≤ L / 4)).card : ℝ) + (Long.biUnion Cell.points).card := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ (49 / 50 : ℝ) ^ L * cyl.card + 2 * Cc * (L : ℝ) ^ 2 * (49 / 50 : ℝ) ^ L * cyl.card :=
        add_le_add hshort' hlong'
    _ = (1 + 2 * Cc * (L : ℝ) ^ 2) * (49 / 50 : ℝ) ^ L * cyl.card := by ring

end Cyl

/-- **The cylinder perturbation is exponentially small.** -/
theorem cylinderPerturbation_of_compensation {c : ℝ} (hc : c < E4.cRH) {S : ℕ → Finset Cell}
    {w : Weights} (hw : Compensation c S w) (hcount : CellCount S) : CylinderPerturbation w := by
  have hc4 : c < 1 / 4 := by
    have := E4.cRH_bounds.2
    norm_num at this ⊢
    linarith
  obtain ⟨Cc, hCc, hev⟩ := hcount
  refine ⟨Real.log (100 / 99), 1 + 2 * Cc, Real.log_pos (by norm_num), by positivity, ?_⟩
  have hE := (tendsto_pow_const_div_const_pow_of_one_lt 3 (show (1 : ℝ) < 99 / 98 by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hev, hE, eventually_ge_atTop 1] with L hcnt hpoly hL P v hR
  have hb := Cyl.cyl_bound hc4 hw hL hCc (hcnt) hR
  refine hb.trans ?_
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hexp : Real.exp (-Real.log (100 / 99) * (L : ℝ)) = (99 / 100 : ℝ) ^ L := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [hexp]
  have hp3 : (L : ℝ) ^ 3 < (99 / 98 : ℝ) ^ L := by
    rw [div_lt_one (by positivity)] at hpoly; exact hpoly
  have h3 : (L : ℝ) ^ 3 * (49 / 50 : ℝ) ^ L ≤ (99 / 100 : ℝ) ^ L := by
    have e : (99 / 100 : ℝ) ^ L = (99 / 98 : ℝ) ^ L * (49 / 50 : ℝ) ^ L := by rw [← mul_pow]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right hp3.le (by positivity)
  have hcyl0 : (0 : ℝ) ≤ (cylinder L P v).card := by positivity
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have h1 : 1 + 2 * Cc * (L : ℝ) ^ 2 ≤ (1 + 2 * Cc) * (L : ℝ) ^ 2 := by nlinarith
  rw [le_div_iff₀ hL0]
  calc (1 + 2 * Cc * (L : ℝ) ^ 2) * (49 / 50 : ℝ) ^ L * (cylinder L P v).card * L
      ≤ (1 + 2 * Cc) * (L : ℝ) ^ 2 * (49 / 50 : ℝ) ^ L * (cylinder L P v).card * L := by gcongr
    _ = (1 + 2 * Cc) * ((L : ℝ) ^ 3 * (49 / 50 : ℝ) ^ L) * (cylinder L P v).card := by ring
    _ ≤ (1 + 2 * Cc) * (99 / 100 : ℝ) ^ L * (cylinder L P v).card := by gcongr

end

end Erdos10.WeightedBarrier

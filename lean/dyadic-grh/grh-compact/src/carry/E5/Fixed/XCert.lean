import E5.Fixed.CertGen

/-!
# Proposition 8.10: exact certificates for the phase-box weights `exp(t·max_φ cos 2π(y − φ))`

Parameters (`XParams`): `n = 2^m`; the phase box `[pa/(2n), pb/(2n)]` (in turns); `t = tN/tD ≤ 1`;
an upper bound `eN/eD ≥ e^t`; the entry scale `S`; the rate `λ = lamN/lamD`.

The checker `certXOK` verifies, in exact integer arithmetic:
* `e^t ≤ eN/eD` through the Taylor bound `|e^t − Σ_{i<8} t^i/i!| ≤ t^8·9/(8!·8)`;
* for every interval `a` of the `2n`-grid, `E_a/S ≥ e^t / T_8(2tσ_a)`, where `σ_a` is an exact rational lower
  bound for `sin²(πs)` over the window of `s = y − φ` (`sinLo`, `E5/Cert.lean`) and `T_8` is the degree-8
  Taylor polynomial of `exp` (so `exp(t cos 2πs) = e^t e^{−2t sin²πs} ≤ e^t/T_8(2tσ_a)`);
* the rows `λ h_i ≥ (E_i h_{i/2} + E_{n+i} h_{(n+i)/2})/S` and `hLo ≤ h_i ≤ hHi`.
-/

namespace E5

open Real Finset

structure XParams where
  m : ℕ
  pa : ℤ
  pb : ℤ
  tN : ℕ
  tD : ℕ
  eN : ℕ
  eD : ℕ
  S : ℕ
  lamN : ℕ
  lamD : ℕ

def XR : ℕ := 40
def XK : ℕ := 8

def foldIdx (n b : ℕ) : ℕ := if b < n then b else 2 * n - 1 - b

/-- `⌊2^R s²⌋` for the rational lower bound `s` of `sin(π fold(b)/(2n))` -/
def sigN (n b : ℕ) : ℕ :=
  let v := sinLo n (foldIdx n b)
  (v.1.toNat ^ 2 * 2 ^ XR) / (v.2 ^ 2)

def gridIdx (n : ℕ) (g : ℤ) : ℕ := (g % (2 * n : ℤ)).toNat

/-- the minimum of `sig` over the window `a − pb, …, a − pa` -/
def sigMin (P : XParams) (sig : ℕ → ℕ) (a : ℕ) : ℕ :=
  (List.range ((P.pb - P.pa).toNat + 1)).foldl
    (fun acc (j : ℕ) => min acc (sig (gridIdx (2 ^ P.m) ((a : ℤ) - (P.pa + (j : ℤ))))))
    (sig (gridIdx (2 ^ P.m) ((a : ℤ) - P.pa)))

/-- `Σ_{i<r} (K!/i!) X^i D^{K−i}`; for `r = K+1` this is `K! D^K · T_K(X/D)` -/
def tayNum (r K X D : ℕ) : ℕ := ∑ i ∈ range r, (K.factorial / i.factorial) * X ^ i * D ^ (K - i)

def eOK (P : XParams) : Bool :=
  decide (P.tN ≤ P.tD) && decide (1 ≤ P.tD) && decide (1 ≤ P.eD) &&
  decide ((XK * tayNum XK XK P.tN P.tD + P.tN ^ XK * (XK + 1)) * P.eD ≤
    P.eN * (XK.factorial * XK * P.tD ^ XK))

def entXOK (P : XParams) (sig : ℕ → ℕ) (E : ℕ → ℕ) (a : ℕ) : Bool :=
  let X := 2 * P.tN * sigMin P sig a
  let Dn := P.tD * 2 ^ XR
  decide (P.S * P.eN * (XK.factorial * Dn ^ XK) ≤ E a * P.eD * tayNum (XK + 1) XK X Dn)

def rowXOK (P : XParams) (E h : ℕ → ℕ) (i : ℕ) : Bool :=
  let n := 2 ^ P.m
  decide (P.lamD * (E i * h (i / 2) + E (n + i) * h ((n + i) / 2)) ≤ P.lamN * P.S * h i)

def certXOK (P : XParams) (sig E h : ℕ → ℕ) (hLo hHi : ℕ) : Bool :=
  decide (1 ≤ P.m) && decide (1 ≤ P.S) && decide (1 ≤ P.lamD) && decide (1 ≤ hLo) && decide (P.pa ≤ P.pb) &&
  eOK P &&
  (List.range (2 * 2 ^ P.m)).all (fun b => decide (sig b ≤ sigN (2 ^ P.m) b)) &&
  (List.range (2 * 2 ^ P.m)).all (fun a => entXOK P sig E a) &&
  (List.range (2 ^ P.m)).all (fun i => rowXOK P E h i && decide (hLo ≤ h i) && decide (h i ≤ hHi))

/-! ## Real meaning -/

/-- `max_{φ ∈ box} cos 2π(y − φ)` -/
noncomputable def Cm (P : XParams) (y : ℝ) : ℝ :=
  sSup ((fun φ : ℝ => Real.cos (2 * π * (y - φ))) ''
    Set.Icc ((P.pa : ℝ) / (2 * (2 ^ P.m : ℕ))) ((P.pb : ℝ) / (2 * (2 ^ P.m : ℕ))))

/-- the phase-box weight -/
noncomputable def Fbox (P : XParams) (y : ℝ) : ℝ := Real.exp ((P.tN : ℝ) / P.tD * Cm P y)

lemma tayNum_real (r K X D : ℕ) (hr : r ≤ K + 1) (hD : 0 < D) :
    (tayNum r K X D : ℝ) / (K.factorial * (D : ℝ) ^ K) = ∑ i ∈ range r, ((X : ℝ) / D) ^ i / i.factorial := by
  unfold tayNum
  push_cast
  rw [sum_div]
  apply sum_congr rfl; intro i hi
  have hiK : i ≤ K := by have := mem_range.1 hi; omega
  have hdvd : i.factorial ∣ K.factorial := Nat.factorial_dvd_factorial hiK
  rw [Nat.cast_div hdvd (by positivity)]
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have e : (D : ℝ) ^ K = D ^ i * D ^ (K - i) := by rw [← pow_add]; congr 1; omega
  rw [e, div_pow]
  have : (0 : ℝ) < (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K
  have : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  field_simp

lemma exp_le_eOK (P : XParams) (h : eOK P = true) : Real.exp ((P.tN : ℝ) / P.tD) ≤ (P.eN : ℝ) / P.eD := by
  unfold eOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have htD : (0 : ℝ) < P.tD := by exact_mod_cast h2
  have heD : (0 : ℝ) < P.eD := by exact_mod_cast h3
  set t : ℝ := (P.tN : ℝ) / P.tD
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [div_le_one htD]; exact_mod_cast h1
  have hb := Real.exp_bound (x := t) (by rw [abs_of_nonneg ht0]; exact ht1) (n := XK) (by decide)
  have hsum := tayNum_real XK XK P.tN P.tD (by omega) h2
  have hb' : Real.exp t ≤ ∑ m ∈ range XK, t ^ m / m.factorial + t ^ XK * (XK.succ / (XK.factorial * XK)) := by
    have := (abs_le.1 hb).2; rw [abs_of_nonneg ht0] at this; linarith
  refine hb'.trans ?_
  rw [← hsum]
  have h4' : (((XK * tayNum XK XK P.tN P.tD + P.tN ^ XK * (XK + 1)) * P.eD : ℕ) : ℝ) ≤
      ((P.eN * (XK.factorial * XK * P.tD ^ XK) : ℕ) : ℝ) := by exact_mod_cast h4
  push_cast at h4'
  have hK : (XK : ℝ) = 8 := by simp [XK]
  have hKf : (XK.factorial : ℝ) = 40320 := by simp [XK, Nat.factorial]
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  rw [hK, hKf] at h4' ⊢
  simp only [t, div_pow]
  have hA : (0 : ℝ) < (P.tD : ℝ) ^ XK := by positivity
  have e : (tayNum XK XK P.tN P.tD : ℝ) / (40320 * (P.tD : ℝ) ^ XK) +
      (P.tN : ℝ) ^ XK / (P.tD : ℝ) ^ XK * ((8 + 1) / (40320 * 8)) =
      (8 * (tayNum XK XK P.tN P.tD : ℝ) + (P.tN : ℝ) ^ XK * (8 + 1)) / (40320 * 8 * (P.tD : ℝ) ^ XK) := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) heD]
  linarith

lemma foldl_min_le {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun acc j => min acc (f j)) init ≤ init ∧
      ∀ j ∈ l, l.foldl (fun acc j => min acc (f j)) init ≤ f j := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (min init (f x))
    refine ⟨h1.trans (min_le_left _ _), ?_⟩
    rintro j (rfl | hj)
    · exact h1.trans (min_le_right _ _)
    · exact h2 j hj

lemma sigMin_le (P : XParams) (sig : ℕ → ℕ) (a j : ℕ) (hj : j ≤ (P.pb - P.pa).toNat) :
    sigMin P sig a ≤ sig (gridIdx (2 ^ P.m) ((a : ℤ) - (P.pa + j))) := by
  unfold sigMin
  exact (foldl_min_le _ _ _).2 j (List.mem_range.2 (Nat.lt_succ_of_le hj))

lemma sin_sq_sub_int (s : ℝ) (k : ℤ) : Real.sin (π * (s - k)) ^ 2 = Real.sin (π * s) ^ 2 := by
  rw [show π * (s - k) = π * s - k * π by ring, Real.sin_sub_int_mul_pi, mul_pow]
  have : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  rw [this, one_mul]

set_option maxHeartbeats 1000000 in
/-- **Entry soundness.** -/
theorem entry_soundX (P : XParams) (sig E h : ℕ → ℕ) (hLo hHi : ℕ) (hc : certXOK P sig E h hLo hHi = true)
    (a : ℕ) (ha : a < 2 * 2 ^ P.m) (y : ℝ) (hy0 : (a : ℝ) / (2 * ((2 ^ P.m : ℕ) : ℝ)) ≤ y)
    (hy1 : y ≤ ((a : ℝ) + 1) / (2 * ((2 ^ P.m : ℕ) : ℝ))) : Fbox P y ≤ (E a : ℝ) / P.S := by
  unfold certXOK at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm, hS⟩, hlamD⟩, hLo1⟩, hpab⟩, he⟩, hsig⟩, hent⟩, -⟩ := hc
  set n := 2 ^ P.m with hn
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hent' := hent a ha
  unfold entXOK at hent'
  simp only [decide_eq_true_eq] at hent'
  unfold eOK at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  have htD : (0 : ℝ) < P.tD := by exact_mod_cast he.1.1.2
  have heD : (0 : ℝ) < P.eD := by exact_mod_cast he.1.2
  have hSpos : (0 : ℝ) < P.S := by exact_mod_cast hS
  set sm := sigMin P sig a
  set σ : ℝ := (sm : ℝ) / 2 ^ XR
  have hσ0 : 0 ≤ σ := by positivity
  set t : ℝ := (P.tN : ℝ) / P.tD
  have ht0 : 0 ≤ t := by positivity
  -- Step 1: every `s = y − φ` in the window has `sin²(πs) ≥ σ`
  have hcos : ∀ φ ∈ Set.Icc ((P.pa : ℝ) / (2 * n)) ((P.pb : ℝ) / (2 * n)),
      Real.cos (2 * π * (y - φ)) ≤ 1 - 2 * σ := by
    intro φ hφ
    set sv := y - φ
    set ns := 2 * (n : ℝ) * sv
    have hns1 : ((a : ℤ) - P.pb : ℝ) ≤ ns := by
      have h1 : φ ≤ (P.pb : ℝ) / (2 * n) := hφ.2
      rw [le_div_iff₀ (by positivity)] at h1
      rw [div_le_iff₀ (by positivity)] at hy0
      have e : ns = y * (2 * n) - φ * (2 * n) := by simp only [ns, sv]; ring
      rw [e]; push_cast; linarith
    have hns2 : ns ≤ ((a : ℤ) + 1 - P.pa : ℝ) := by
      have h1 : (P.pa : ℝ) / (2 * n) ≤ φ := hφ.1
      rw [div_le_iff₀ (by positivity)] at h1
      rw [le_div_iff₀ (by positivity)] at hy1
      have e : ns = y * (2 * n) - φ * (2 * n) := by simp only [ns, sv]; ring
      rw [e]; push_cast; linarith
    set g : ℤ := min ⌊ns⌋ ((a : ℤ) - P.pa)
    have hg1 : (a : ℤ) - P.pb ≤ g := by
      apply le_min _ (by linarith)
      apply Int.le_floor.2; exact_mod_cast hns1
    have hg2 : g ≤ (a : ℤ) - P.pa := min_le_right _ _
    have hgs1 : (g : ℝ) ≤ ns := by
      have := Int.floor_le ns
      have : (g : ℝ) ≤ (⌊ns⌋ : ℝ) := by exact_mod_cast min_le_left _ _
      linarith
    have hgs2 : ns ≤ (g : ℝ) + 1 := by
      rcases min_choice ⌊ns⌋ ((a : ℤ) - P.pa) with hm' | hm'
      · have : g = ⌊ns⌋ := hm'
        rw [this]; exact (Int.lt_floor_add_one ns).le
      · have : g = (a : ℤ) - P.pa := hm'
        rw [this]; push_cast; push_cast at hns2; linarith
    -- grid index
    have h2n : (0 : ℤ) < 2 * (n : ℤ) := by positivity
    set b := gridIdx n g
    have hbnn : 0 ≤ g % (2 * (n : ℤ)) := Int.emod_nonneg _ (by omega)
    have hblt : g % (2 * (n : ℤ)) < 2 * n := Int.emod_lt_of_pos _ h2n
    have hbz : (b : ℤ) = g % (2 * (n : ℤ)) := by
      simp only [b, gridIdx]; push_cast; exact Int.toNat_of_nonneg hbnn
    have hb : b < 2 * n := by omega
    set k : ℤ := g / (2 * (n : ℤ))
    have hgk : g = 2 * (n : ℤ) * k + b := by
      rw [hbz]; have := Int.emod_add_mul_ediv g (2 * (n : ℤ)); simp only [k]; linarith
    set t' := sv - k
    have ht'1 : (b : ℝ) / (2 * n) ≤ t' := by
      rw [div_le_iff₀ (by positivity)]
      have : (g : ℝ) = 2 * n * k + b := by exact_mod_cast hgk
      have e : t' * (2 * n) = ns - 2 * n * k := by simp only [t', ns]; ring
      rw [e]; linarith
    have ht'2 : t' ≤ ((b : ℝ) + 1) / (2 * n) := by
      rw [le_div_iff₀ (by positivity)]
      have : (g : ℝ) = 2 * n * k + b := by exact_mod_cast hgk
      have e : t' * (2 * n) = ns - 2 * n * k := by simp only [t', ns]; ring
      rw [e]; linarith
    have hsi := sin_sq_interval n b hn1 hb t' ht'1 ht'2
    rw [show t' = sv - k from rfl, sin_sq_sub_int] at hsi
    -- the rational lower bound
    have hfold : foldIdx n b < n := by unfold foldIdx; split_ifs <;> omega
    obtain ⟨hlo, hd⟩ := sinLo_le n (foldIdx n b) hn1 hfold
    have hfe : ((if b < n then b else 2 * n - 1 - b : ℕ) : ℝ) = (foldIdx n b : ℝ) := rfl
    rw [hfe] at hsi
    have hv0 : (0 : ℝ) ≤ (((sinLo n (foldIdx n b)).1.toNat : ℕ) : ℝ) / ((sinLo n (foldIdx n b)).2 : ℝ) := by
      positivity
    have hsq := pow_le_pow_left₀ hv0 hlo 2
    have hsig_b : (sigN n b : ℝ) / 2 ^ XR ≤
        ((((sinLo n (foldIdx n b)).1.toNat : ℕ) : ℝ) / ((sinLo n (foldIdx n b)).2 : ℝ)) ^ 2 := by
      unfold sigN
      simp only
      have := Nat.cast_div_le (α := ℝ) (m := (sinLo n (foldIdx n b)).1.toNat ^ 2 * 2 ^ XR)
        (n := (sinLo n (foldIdx n b)).2 ^ 2)
      rw [div_le_iff₀ (by positivity)]
      refine this.trans (le_of_eq ?_)
      push_cast
      field_simp
    -- `σ ≤ sig b ≤ sigN b`
    set j : ℕ := ((a : ℤ) - P.pa - g).toNat
    have hj : j ≤ (P.pb - P.pa).toNat := by omega
    have hjg : (a : ℤ) - (P.pa + j) = g := by
      simp only [j]; rw [Int.toNat_of_nonneg (by omega)]; ring
    have hsm := sigMin_le P sig a j hj
    rw [hjg] at hsm
    have hsb := hsig b hb
    have hσb : σ ≤ (sigN n b : ℝ) / 2 ^ XR := by
      simp only [σ]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hsm.trans hsb
    have hσs : σ ≤ Real.sin (π * sv) ^ 2 := by linarith
    have hc2 : Real.cos (2 * π * sv) = 1 - 2 * Real.sin (π * sv) ^ 2 := by
      rw [show 2 * π * sv = 2 * (π * sv) by ring, Real.cos_two_mul, Real.cos_sq']; ring
    rw [hc2]; linarith
  -- Step 2: `Cm ≤ 1 − 2σ`
  have hCm : Cm P y ≤ 1 - 2 * σ := by
    unfold Cm
    apply csSup_le
    · apply Set.Nonempty.image
      refine Set.nonempty_Icc.2 ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hpab
    · rintro _ ⟨φ, hφ, rfl⟩; exact hcos φ hφ
  -- Step 3–5
  set X := 2 * P.tN * sm
  set Dn := P.tD * 2 ^ XR
  have hDn : 0 < Dn := by have := he.1.1.2; positivity
  have hxe : ((X : ℝ) / Dn) = 2 * t * σ := by
    simp only [X, Dn, t, σ]; push_cast; field_simp
  have hT := tayNum_real (XK + 1) XK X Dn le_rfl hDn
  rw [hxe] at hT
  set T := ∑ i ∈ range (XK + 1), (2 * t * σ) ^ i / (i.factorial : ℝ)
  have hTexp : T ≤ Real.exp (2 * t * σ) := Real.sum_le_exp_of_nonneg (by positivity) _
  have hT1 : 0 < T := by
    have : (1 : ℝ) ≤ T := by
      simp only [T]
      rw [sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have : 0 ≤ ∑ i ∈ range XK, (2 * t * σ) ^ (i + 1) / ((i + 1).factorial : ℝ) :=
        sum_nonneg fun i _ => by positivity
      linarith
    linarith
  have hexp := exp_le_eOK P (by unfold eOK; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact he)
  have step3 : Fbox P y ≤ Real.exp t * Real.exp (-(2 * t * σ)) := by
    unfold Fbox
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left hCm ht0
    linarith
  have step4 : Real.exp (-(2 * t * σ)) ≤ 1 / T := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hT1 hTexp
  have step5 : (P.eN : ℝ) / P.eD * (1 / T) ≤ (E a : ℝ) / P.S := by
    rw [← hT]
    have hent'' : ((P.S * P.eN * (XK.factorial * Dn ^ XK) : ℕ) : ℝ) ≤
        ((E a * P.eD * tayNum (XK + 1) XK X Dn : ℕ) : ℝ) := by exact_mod_cast hent'
    push_cast at hent''
    have htay : (0 : ℝ) < (tayNum (XK + 1) XK X Dn : ℝ) := by
      have : (0 : ℝ) < (tayNum (XK + 1) XK X Dn : ℝ) / (XK.factorial * (Dn : ℝ) ^ XK) := by
        rw [hT]; exact hT1
      have h2 : (0 : ℝ) < (XK.factorial * (Dn : ℝ) ^ XK) := by positivity
      exact (div_pos_iff_of_pos_right h2).1 this
    have hQ : (0 : ℝ) < (XK.factorial : ℝ) * (Dn : ℝ) ^ XK := by positivity
    have e : (P.eN : ℝ) / P.eD * (1 / ((tayNum (XK + 1) XK X Dn : ℝ) / ((XK.factorial : ℝ) * (Dn : ℝ) ^ XK))) =
        ((P.eN : ℝ) * ((XK.factorial : ℝ) * (Dn : ℝ) ^ XK)) / ((P.eD : ℝ) * (tayNum (XK + 1) XK X Dn : ℝ)) := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) hSpos]
    linarith
  calc Fbox P y ≤ Real.exp t * Real.exp (-(2 * t * σ)) := step3
    _ ≤ (P.eN : ℝ) / P.eD * (1 / T) :=
        mul_le_mul hexp step4 (Real.exp_pos _).le (by positivity)
    _ ≤ _ := step5

lemma Cm_per (P : XParams) (y : ℝ) (k : ℕ) : Cm P (y + k) = Cm P y := by
  unfold Cm
  rw [show (fun φ : ℝ => Real.cos (2 * π * (y + k - φ))) = (fun φ => Real.cos (2 * π * (y - φ))) from
    funext fun φ => by
      rw [show 2 * π * (y + k - φ) = 2 * π * (y - φ) + (k : ℕ) * (2 * π) by ring, Real.cos_add_nat_mul_two_pi]]

lemma Fbox_per (P : XParams) (y : ℝ) (k : ℕ) : Fbox P (y + k) = Fbox P y := by
  unfold Fbox; rw [Cm_per]

/-- **Certificate soundness for the phase-box weight.** -/
theorem certX_sound (P : XParams) (sig E h : ℕ → ℕ) (hLo hHi : ℕ) (hc : certXOK P sig E h hLo hHi = true)
    (b : ℕ) (u : ℕ → ℝ) (hu0 : ∀ k, 0 ≤ u k) (hu1 : ∀ k, u k < 1) :
    BvarF (Fbox P) b u ≤ (2 ^ P.m : ℕ) * ((hHi : ℝ) / hLo) * ((P.lamN : ℝ) / P.lamD) ^ b := by
  have hc' := hc
  unfold certXOK at hc'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm, hS⟩, hlamD⟩, hLo1⟩, hpab⟩, he⟩, hsig⟩, hent⟩, hrow⟩ := hc'
  refine cert_sound_gen P.m E h P.S P.lamN P.lamD hLo hHi hS hlamD hLo1 ?_ (Fbox P)
    (fun _ => (Real.exp_pos _).le) (fun a ha t h0 h1 => entry_soundX P sig E h hLo hHi hc a ha t h0 h1)
    (Fbox_per P) b u hu0 hu1
  intro i hi
  obtain ⟨⟨h1, h2⟩, h3⟩ := hrow i hi
  unfold rowXOK at h1
  simp only [decide_eq_true_eq] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

end E5

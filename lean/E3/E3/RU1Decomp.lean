import E3.RInterface

/-!
# Theorem R, U1: reduction and canonical decomposition

For `p ∈ U1`: `p > Y^{1/ε₁}` and `F(p) = gcd(p − 1, M) ≥ p^{1/4}` (`u1_facts`).

For such `p` (and `p > Y^{12}`) the canonical decomposition (referee's U1.1, with `p^{1/4}`):
`ℓ*` = least `y` with `gcd(p − 1, M_{≤y}) ≥ p^{1/4}`, `g = gcd(p − 1, M_{<ℓ*})` (`decomp`).
-/

namespace E3.R.U1

open Finset Real

/-! ### Local `θ` factors -/

/-- `θ_ℓ = (1 − ℓ^{-1/4})^{-1}` for `ℓ > Q`, else `1`. -/
noncomputable def thl (Q ℓ : ℕ) : ℝ := if Q < ℓ then (1 - (ℓ : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ else 1

theorem thetaR_eq (Q g : ℕ) : thetaR Q g = ∏ ℓ ∈ g.primeFactors, thl Q ℓ := rfl

/-! ### Parts of `M` -/

/-- `M_{≤y} = ∏_{ℓ ∣ M, ℓ ≤ y} ℓ^{v_ℓ(M)}`. -/
noncomputable def Mpart (M y : ℕ) : ℕ := ∏ ℓ ∈ M.primeFactors.filter (· ≤ y), ℓ ^ M.factorization ℓ

/-- `P_y(p) = gcd(p − 1, M_{≤y})`. -/
noncomputable def Pp (M p y : ℕ) : ℕ := Nat.gcd (p - 1) (Mpart M y)

theorem Mpart_pos (M y : ℕ) : 0 < Mpart M y :=
  Finset.prod_pos fun ℓ hℓ => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hℓ).1).pos _

theorem Mpart_dvd (M y : ℕ) (hM : M ≠ 0) : Mpart M y ∣ M := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hM]
  unfold Mpart
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

theorem Mpart_le_self (M y : ℕ) (hM : M ≠ 0) (hy : ∀ ℓ ∈ M.primeFactors, ℓ ≤ y) : Mpart M y = M := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hM]
  unfold Mpart
  rw [Nat.prod_factorization_eq_prod_primeFactors, Finset.filter_true_of_mem hy]

theorem prime_dvd_Mpart {M y ℓ : ℕ} (hℓ : ℓ.Prime) :
    ℓ ∣ Mpart M y ↔ ℓ ∈ M.primeFactors ∧ ℓ ≤ y := by
  unfold Mpart
  constructor
  · intro h
    obtain ⟨a, ha, hda⟩ := (Prime.dvd_finsetProd_iff hℓ.prime _).1 h
    have hap := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 ha).1
    have := (Nat.prime_dvd_prime_iff_eq hℓ hap).1 (hℓ.dvd_of_dvd_pow hda)
    subst this
    exact Finset.mem_filter.1 ha
  · intro h
    apply dvd_trans _ (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 h))
    apply dvd_pow_self
    exact (Nat.Prime.factorization_pos_of_dvd hℓ (Nat.mem_primeFactors.1 h.1).2.2
      (Nat.mem_primeFactors.1 h.1).2.1).ne'

theorem Mpart_succ_of_not {M y : ℕ} (h : y + 1 ∉ M.primeFactors) : Mpart M (y + 1) = Mpart M y := by
  unfold Mpart
  congr 1
  ext ℓ
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases Nat.lt_or_ge ℓ (y + 1) with h3 | h3
    · omega
    · have : ℓ = y + 1 := by omega
      subst this; exact absurd h1 h
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

theorem Mpart_succ_of_mem {M y : ℕ} (h : y + 1 ∈ M.primeFactors) :
    Mpart M (y + 1) = Mpart M y * (y + 1) ^ M.factorization (y + 1) := by
  unfold Mpart
  have : M.primeFactors.filter (· ≤ y + 1) = insert (y + 1) (M.primeFactors.filter (· ≤ y)) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge ℓ (y + 1) with h3 | h3
      · exact Or.inr ⟨h1, by omega⟩
      · exact Or.inl (by omega)
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨h, le_rfl⟩
      · exact ⟨h1, by omega⟩
  rw [this, Finset.prod_insert (by simp), mul_comm]

theorem Mpart_zero (M : ℕ) : Mpart M 0 = 1 := by
  unfold Mpart
  rw [Finset.filter_false_of_mem, Finset.prod_empty]
  intro ℓ hℓ h
  have := (Nat.prime_of_mem_primeFactors hℓ).two_le
  omega

/-! ### `M = lcm(1..Y)` -/

theorem Mlcm_eq (Y : ℕ) : Mlcm Y = Nat.lcmUpto Y := rfl

theorem Mlcm_ne_zero (Y : ℕ) : Mlcm Y ≠ 0 := by
  unfold Mlcm
  rw [Ne, Finset.lcm_eq_zero_iff]
  simp

theorem Mlcm_fact (Y : ℕ) {ℓ : ℕ} (hℓ : ℓ.Prime) : (Mlcm Y).factorization ℓ = Nat.log ℓ Y :=
  Nat.factorization_lcmUpto Y hℓ

theorem mem_pf_Mlcm {Y ℓ : ℕ} (hℓ : ℓ.Prime) : ℓ ∈ (Mlcm Y).primeFactors ↔ ℓ ≤ Y := by
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨-, hd, -⟩
    by_contra h
    have h0 := Mlcm_fact Y hℓ
    rw [Nat.log_of_lt (by omega)] at h0
    exact absurd h0 (Nat.Prime.factorization_pos_of_dvd hℓ (Mlcm_ne_zero Y) hd).ne'
  · intro h
    refine ⟨hℓ, ?_, Mlcm_ne_zero Y⟩
    unfold Mlcm
    exact Finset.dvd_lcm (s := Finset.Icc 1 Y) (f := id) (Finset.mem_Icc.2 ⟨hℓ.one_lt.le, h⟩)

theorem pow_fact_le {Y ℓ : ℕ} (hℓ : ℓ.Prime) (hY : 1 ≤ Y) : ℓ ^ (Mlcm Y).factorization ℓ ≤ Y := by
  rw [Mlcm_fact Y hℓ]
  exact Nat.pow_log_le_self ℓ (by omega)

theorem fact_pos {Y ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ≤ Y) : 1 ≤ (Mlcm Y).factorization ℓ := by
  rw [Mlcm_fact Y hℓ]
  exact Nat.le_log_of_pow_le hℓ.one_lt (by simpa using h)

theorem Mpart_le_pow {Y y : ℕ} (hY : 1 ≤ Y) :
    Mpart (Mlcm Y) y ≤ Y ^ ((Mlcm Y).primeFactors.filter (· ≤ y)).card := by
  unfold Mpart
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod' fun ℓ hℓ => pow_fact_le (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hℓ).1) hY

theorem small_primes_sub {S : Finset ℕ} {y : ℕ} (hy : y ≤ 6) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    S.filter (· ≤ y) ⊆ {2, 3, 5} := by
  intro ℓ hℓ
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hℓ
  have hp := hS ℓ h1
  have : ℓ ≤ 6 := by omega
  clear h1 hℓ hS
  interval_cases ℓ <;> first | decide | (exfalso; revert hp; decide)

theorem card_small_primes {S : Finset ℕ} {y : ℕ} (hy : y ≤ 6) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    (S.filter (· ≤ y)).card ≤ 3 :=
  (Finset.card_le_card (small_primes_sub hy hS)).trans (by decide)

/-! ### U1 reduction -/

theorem u1_facts {E : ℕ} {ε₁ c : ℝ} (hε : 0 < ε₁) (hε12 : ε₁ ≤ 1 / 12) {p : ℕ}
    (hp : p ∈ U1set E ε₁ c) :
    p.Prime ∧ p ≠ 2 ∧ (Ypar E : ℝ) ^ (1 / ε₁) < p ∧
      (p : ℝ) ^ (1 / 4 : ℝ) ≤ Fp (Mlcm (Ypar E)) p := by
  unfold U1set UB at hp
  simp only [Finset.mem_filter] at hp
  obtain ⟨⟨-, hpp, hp2, -, -⟩, ht1, htε, hexc, hord⟩ := hp
  set Y := Ypar E
  set M := Mlcm Y
  set d := ord2 p
  have hd0 : 0 < d := ord2_pos' hpp hp2
  have hM0 : M ≠ 0 := Mlcm_ne_zero Y
  haveI : Fact p.Prime := ⟨hpp⟩
  have hdp : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one (two_ne_zero_zmod hpp hp2)
  set G := Nat.gcd d M
  have hGd : G ∣ d := Nat.gcd_dvd_left d M
  set t := tR M p
  have ht : t = d / G := rfl
  have hdGt : d = G * t := by rw [ht, Nat.mul_div_cancel' hGd]
  have ht0 : t ≠ 0 := by omega
  have hG0 : 0 < G := Nat.gcd_pos_of_pos_left _ hd0
  -- (A1) every prime factor of t exceeds Y
  have hA1 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → Y < ℓ := by
    intro ℓ hℓ hdv
    by_contra hle
    push_neg at hle
    apply hexc ℓ hℓ hle
    have h1 : 1 ≤ t.factorization ℓ := Nat.Prime.factorization_pos_of_dvd hℓ ht0 hdv
    rw [ht, Nat.factorization_div hGd, Finsupp.tsub_apply,
      Nat.factorization_gcd hd0.ne' hM0, Finsupp.inf_apply] at h1
    have h2 : M.factorization ℓ + 1 ≤ d.factorization ℓ := by
      rcases le_total (d.factorization ℓ) (M.factorization ℓ) with h | h
      · rw [inf_of_le_left h] at h1; omega
      · rw [inf_of_le_right h] at h1; omega
    exact ((hℓ.pow_dvd_iff_le_factorization hd0.ne').2 h2).trans hdp
  -- (A2) t > Y, so p > Y^{1/ε₁}
  obtain ⟨ℓ, hℓ, hℓt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
  have htY : (Y : ℝ) < t := by
    have := hA1 ℓ hℓ hℓt
    have := Nat.le_of_dvd (by omega) hℓt
    exact_mod_cast (show Y < t by omega)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  refine ⟨hpp, hp2, ?_, ?_⟩
  · have h1 : (Y : ℝ) < (p : ℝ) ^ ε₁ := htY.trans htε
    have h2 := Real.rpow_lt_rpow (Nat.cast_nonneg _) h1 (by positivity : 0 < 1 / ε₁)
    rwa [← Real.rpow_mul hp0.le, mul_one_div_cancel hε.ne', Real.rpow_one] at h2
  · -- (A3) G ≥ p^{1/4} and G ∣ F(p)
    have hGF : G ∣ Fp M p := Nat.dvd_gcd (hGd.trans hdp) (Nat.gcd_dvd_right d M)
    have hF0 : 0 < Fp M p := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hM0)
    have hGle : (G : ℝ) ≤ Fp M p := by exact_mod_cast Nat.le_of_dvd hF0 hGF
    refine le_trans ?_ hGle
    have ht0' : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht0
    have hdr : (d : ℝ) = G * t := by exact_mod_cast hdGt
    have h1 : (p : ℝ) ^ (1 / 3 : ℝ) ≤ G * (p : ℝ) ^ ε₁ := by
      calc (p : ℝ) ^ (1 / 3 : ℝ) ≤ G * t := by rw [← hdr]; exact hord
        _ ≤ G * (p : ℝ) ^ ε₁ := mul_le_mul_of_nonneg_left htε.le (Nat.cast_nonneg _)
    have h2 : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ ε₁ ≤ (p : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hp0]
      exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
    have hpe : 0 < (p : ℝ) ^ ε₁ := Real.rpow_pos_of_pos hp0 _
    nlinarith

/-! ### The canonical decomposition -/

section Decomp

variable {Y p : ℕ}

theorem Pp_Y (hY : 1 ≤ Y) : Pp (Mlcm Y) p Y = Fp (Mlcm Y) p := by
  unfold Pp Fp
  rw [Mpart_le_self _ _ (Mlcm_ne_zero Y) fun ℓ hℓ => (mem_pf_Mlcm (Nat.prime_of_mem_primeFactors hℓ)).1 hℓ]

theorem exists_Pp (hY : 1 ≤ Y) (hF : (p : ℝ) ^ (1 / 4 : ℝ) ≤ Fp (Mlcm Y) p) :
    ∃ y, (p : ℝ) ^ (1 / 4 : ℝ) ≤ Pp (Mlcm Y) p y := ⟨Y, by rw [Pp_Y hY]; exact hF⟩

open Classical in
/-- `ℓ*(p)`. -/
noncomputable def lstar (Y p : ℕ) : ℕ :=
  if h : ∃ y, (p : ℝ) ^ (1 / 4 : ℝ) ≤ Pp (Mlcm Y) p y then Nat.find h else 0

/-- `g(p) = gcd(p − 1, M_{<ℓ*})`. -/
noncomputable def gpart (Y p : ℕ) : ℕ := Pp (Mlcm Y) p (lstar Y p - 1)

/-- Primes in `(ℓ*, Y]`. -/
def PR (Y l : ℕ) : Finset ℕ := (Finset.range (Y + 1)).filter (fun ℓ => ℓ.Prime ∧ l < ℓ)

/-- The structure of the canonical decomposition. -/
structure DecompFacts (Q Y p l g : ℕ) : Prop where
  prime : l.Prime
  seven_le : 7 ≤ l
  le_Y : l ≤ Y
  g_dvd : g ∣ p - 1
  l_dvd : l ∣ p - 1
  two_dvd : 2 ∣ g
  g_dvd_M : g ∣ Mpart (Mlcm Y) (l - 1)
  sieve : ∀ ℓ : ℕ, ℓ.Prime → ℓ < l → ¬ ℓ ∣ g → ¬ ℓ ∣ p - 1
  g_lt : (g : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)
  le_gY : (p : ℝ) ^ (1 / 4 : ℝ) ≤ g * Y
  theta : thetaR Q (Fp (Mlcm Y) p) =
    thetaR Q g * thl Q l * ∏ ℓ ∈ (PR Y l).filter (· ∣ p - 1), thl Q ℓ

theorem decomp (Q : ℕ) (hY : 2 ≤ Y) (hpp : p.Prime) (hp2 : p ≠ 2) (hpY : (Y : ℝ) ^ 12 < p)
    (hF : (p : ℝ) ^ (1 / 4 : ℝ) ≤ Fp (Mlcm Y) p) :
    DecompFacts Q Y p (lstar Y p) (gpart Y p) := by
  set M := Mlcm Y
  have hM0 : M ≠ 0 := Mlcm_ne_zero Y
  have hex := exists_Pp (p := p) (by omega) hF
  have hl : lstar Y p = Nat.find hex := by unfold lstar; rw [dif_pos hex]
  set l := lstar Y p
  set g := gpart Y p
  have hspec : (p : ℝ) ^ (1 / 4 : ℝ) ≤ Pp M p l := by rw [hl]; exact Nat.find_spec hex
  have hmin : ∀ y < l, Pp M p y < (p : ℝ) ^ (1 / 4 : ℝ) := by
    intro y hy
    rw [hl] at hy
    exact lt_of_not_ge (Nat.find_min hex hy)
  have hlY : l ≤ Y := by rw [hl]; exact Nat.find_min' hex (by rw [Pp_Y (by omega)]; exact hF)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hY0 : (0 : ℝ) < Y := by linarith
  -- small `y` are below the threshold: `P_y ≤ M_{≤6} ≤ Y^3 < p^{1/4}`
  have hsmall : ∀ y ≤ 6, (Pp M p y : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) := by
    intro y hy
    have h1 : Pp M p y ≤ Mpart M y := Nat.le_of_dvd (Mpart_pos M y) (Nat.gcd_dvd_right _ _)
    have h2 : Mpart M y ≤ Y ^ 3 := by
      refine (Mpart_le_pow (by omega)).trans (Nat.pow_le_pow_right (by omega) ?_)
      exact card_small_primes hy fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
    have h3 : ((Y ^ 3 : ℕ) : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) := by
      have h4 : ((Y : ℝ) ^ 12) ^ (1 / 4 : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) hpY (by norm_num)
      have h5 : ((Y : ℝ) ^ 12) ^ (1 / 4 : ℝ) = (Y : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
      push_cast; rw [← h5]; exact h4
    calc (Pp M p y : ℝ) ≤ ((Y ^ 3 : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
      _ < _ := h3
  have hl7 : 7 ≤ l := by
    by_contra h
    push_neg at h
    exact absurd hspec (not_le.2 (hsmall l (by omega)))
  -- `ℓ*` is a prime factor of `M`
  have hlmem : l ∈ M.primeFactors := by
    by_contra h
    have e : Mpart M l = Mpart M (l - 1) := by
      have := Mpart_succ_of_not (M := M) (y := l - 1) (by rwa [Nat.sub_add_cancel (by omega)])
      rwa [Nat.sub_add_cancel (by omega)] at this
    have := hmin (l - 1) (by omega)
    unfold Pp at this hspec
    rw [e] at hspec
    exact absurd hspec (not_le.2 this)
  have hlp : l.Prime := Nat.prime_of_mem_primeFactors hlmem
  set v := M.factorization l
  have hsplit : Mpart M l = Mpart M (l - 1) * l ^ v := by
    have := Mpart_succ_of_mem (M := M) (y := l - 1) (by rwa [Nat.sub_add_cancel (by omega)])
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hcop : Nat.Coprime (Mpart M (l - 1)) (l ^ v) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hlp, prime_dvd_Mpart hlp]
    omega
  have hPl : Pp M p l = g * Nat.gcd (p - 1) (l ^ v) := by
    unfold Pp; rw [hsplit, Nat.Coprime.gcd_mul _ hcop]; rfl
  have hglt : (g : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) := hmin (l - 1) (by omega)
  have hgv_le : Nat.gcd (p - 1) (l ^ v) ≤ Y :=
    (Nat.le_of_dvd (pow_pos hlp.pos _) (Nat.gcd_dvd_right _ _)).trans (pow_fact_le hlp (by omega))
  have hl_dvd : l ∣ p - 1 := by
    by_contra h
    have : Nat.gcd (p - 1) (l ^ v) = 1 := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hlp]; exact h
    rw [hPl, this, mul_one] at hspec
    exact absurd hspec (not_le.2 hglt)
  have hsieve : ∀ ℓ : ℕ, ℓ.Prime → ℓ < l → ¬ ℓ ∣ g → ¬ ℓ ∣ p - 1 := by
    intro ℓ hℓ hlt hng hdv
    apply hng
    refine Nat.dvd_gcd hdv ((prime_dvd_Mpart hℓ).2 ⟨(mem_pf_Mlcm hℓ).2 (by omega), by omega⟩)
  have hodd : 2 ∣ p - 1 := by
    rcases hpp.eq_two_or_odd' with h | h
    · exact absurd h hp2
    · obtain ⟨k, hk⟩ := h; exact ⟨k, by omega⟩
  -- `θ`
  have hFpf : ∀ ℓ, ℓ ∈ (Fp M p).primeFactors ↔ ℓ.Prime ∧ ℓ ∣ p - 1 ∧ ℓ ≤ Y := by
    intro ℓ
    have hp10 : p - 1 ≠ 0 := by have := hpp.two_le; omega
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hℓ, hd, -⟩
      exact ⟨hℓ, hd.trans (Nat.gcd_dvd_left _ _),
        (mem_pf_Mlcm hℓ).1 (Nat.mem_primeFactors.2 ⟨hℓ, hd.trans (Nat.gcd_dvd_right _ _), hM0⟩)⟩
    · rintro ⟨hℓ, hd, hle⟩
      refine ⟨hℓ, Nat.dvd_gcd hd (Nat.mem_primeFactors.1 ((mem_pf_Mlcm hℓ).2 hle)).2.1, ?_⟩
      exact (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hp10)).ne'
  have hgpf : ∀ ℓ, ℓ ∈ g.primeFactors ↔ ℓ.Prime ∧ ℓ ∣ p - 1 ∧ ℓ < l := by
    intro ℓ
    have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Mpart_pos M _)).ne'
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hℓ, hd, -⟩
      have h2 := (prime_dvd_Mpart hℓ).1 (hd.trans (Nat.gcd_dvd_right _ _))
      exact ⟨hℓ, hd.trans (Nat.gcd_dvd_left _ _), by omega⟩
    · rintro ⟨hℓ, hd, hlt⟩
      exact ⟨hℓ, Nat.dvd_gcd hd ((prime_dvd_Mpart hℓ).2 ⟨(mem_pf_Mlcm hℓ).2 (by omega), by omega⟩), hg0⟩
  have htheta : thetaR Q (Fp M p) = thetaR Q g * thl Q l * ∏ ℓ ∈ (PR Y l).filter (· ∣ p - 1), thl Q ℓ := by
    rw [thetaR_eq, thetaR_eq, ← Finset.prod_filter_mul_prod_filter_not (Fp M p).primeFactors (· < l),
      ← Finset.prod_filter_mul_prod_filter_not ((Fp M p).primeFactors.filter (¬ · < l)) (· = l)]
    have e1 : (Fp M p).primeFactors.filter (· < l) = g.primeFactors := by
      ext ℓ; rw [Finset.mem_filter, hFpf, hgpf]
      constructor
      · rintro ⟨⟨a, b, -⟩, d⟩; exact ⟨a, b, d⟩
      · rintro ⟨a, b, d⟩; exact ⟨⟨a, b, by omega⟩, d⟩
    have e2 : ((Fp M p).primeFactors.filter (¬ · < l)).filter (· = l) = {l} := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_singleton, hFpf]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro rfl; exact ⟨⟨⟨hlp, hl_dvd, hlY⟩, lt_irrefl _⟩, rfl⟩
    have e3 : ((Fp M p).primeFactors.filter (¬ · < l)).filter (¬ · = l) = (PR Y l).filter (· ∣ p - 1) := by
      ext ℓ; simp only [Finset.mem_filter, hFpf, PR, Finset.mem_range]
      constructor
      · rintro ⟨⟨⟨a, b, c⟩, d⟩, e⟩; exact ⟨⟨by omega, a, by omega⟩, b⟩
      · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨⟨⟨b, d, by omega⟩, by omega⟩, by omega⟩
    rw [e1, e2, e3, Finset.prod_singleton, mul_assoc]
  exact {
    prime := hlp
    seven_le := hl7
    le_Y := hlY
    g_dvd := Nat.gcd_dvd_left _ _
    l_dvd := hl_dvd
    two_dvd := Nat.dvd_gcd hodd ((prime_dvd_Mpart Nat.prime_two).2 ⟨(mem_pf_Mlcm Nat.prime_two).2 hY, by omega⟩)
    g_dvd_M := Nat.gcd_dvd_right _ _
    sieve := hsieve
    g_lt := hglt
    le_gY := by
      calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ Pp M p l := hspec
        _ = g * Nat.gcd (p - 1) (l ^ v) := by rw [hPl]; push_cast; ring
        _ ≤ g * Y := mul_le_mul_of_nonneg_left (by exact_mod_cast hgv_le) (Nat.cast_nonneg _)
    theta := htheta }

end Decomp

end E3.R.U1

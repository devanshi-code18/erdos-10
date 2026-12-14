import E5.Defs

/-!
# The exact transfer-operator certificate: checker and soundness

Parameters (`Params`): `n = 2^m` dyadic intervals `I_i = [i/n, (i+1)/n)`; the endpoint `q₁ = qn/qd ≥ 1/2`;
the weight exponent `p = pa/pb`; the entry scale `S`; the rate `λ = lamN/lamD`.

Data (from an untrusted builder): entries `E a` (`a < n`) and a positive vector `h`.
`E a / S` must bound `sup |g_{q₁}(t)|^p` over `t` with distance `≥ a/(2n)` from the integers: the checker
verifies `E^{2pb} · den^{pa} ≥ S^{2pb} · num^{pa}` where `num/den = 1 − 4q₁(1−q₁) s²` and `s` is an exact
rational lower bound for `sin(π a/(2n))` (Taylor polynomials at the rational points `PI_LO·d`,
`PI_HI·(1/2−d)`, `E5/Taylor.lean`). Row `i` of the majorant matrix has the two entries
`E i` (column `i/2`) and `E (n−1−i)` (column `(n+i)/2`); the checker verifies `M h ≤ λ h` row by row,
and `hLo ≤ h i ≤ hHi`.

`cert_sound` (kernel proof): if the checker accepts, then for every `q ∈ [1 − q₁, q₁]`, every `b` and
every `v ∈ [0, 1)`: `B_b(v) ≤ (hHi/hLo) λ^b`.
-/

namespace E5

open Real Finset

structure Params where
  m : ℕ
  qn : ℕ
  qd : ℕ
  pa : ℕ
  pb : ℕ
  S : ℕ
  lamN : ℕ
  lamD : ℕ

def PL : ℕ := 314159265
def PH : ℕ := 314159266
def PD : ℕ := 10 ^ 8

/-- numerator and denominator of the rational lower bound for `sin(π a/(2n))` (before clamping) -/
def sinLo (n a : ℕ) : ℤ × ℕ :=
  let D : ℕ := PD * (2 * n)
  if 2 * a ≤ n then
    let X : ℤ := (PL * a : ℕ)
    (5040 * X * (D : ℤ) ^ 6 - 840 * X ^ 3 * (D : ℤ) ^ 4 + 42 * X ^ 5 * (D : ℤ) ^ 2 - X ^ 7, 5040 * D ^ 7)
  else
    let Y : ℤ := (PH * (n - a) : ℕ)
    (720 * (D : ℤ) ^ 6 - 360 * Y ^ 2 * (D : ℤ) ^ 4 + 30 * Y ^ 4 * (D : ℤ) ^ 2 - Y ^ 6, 720 * D ^ 6)

/-- `num/den = 1 − 4q₁(1−q₁)s²` with `s = max(sNum, 0)/sDen` -/
def val2 (P : Params) (a : ℕ) : ℤ × ℕ :=
  let n := 2 ^ P.m
  let sd := (sinLo n a).2
  let s := (sinLo n a).1.toNat
  (((P.qd ^ 2 * sd ^ 2 : ℕ) : ℤ) - ((4 * P.qn * (P.qd - P.qn) * s ^ 2 : ℕ) : ℤ), P.qd ^ 2 * sd ^ 2)

def entOK (P : Params) (E : ℕ → ℕ) (a : ℕ) : Bool :=
  let v := val2 P a
  decide (0 ≤ v.1) && decide (P.S ^ (2 * P.pb) * v.1.toNat ^ P.pa ≤ E a ^ (2 * P.pb) * v.2 ^ P.pa)

def rowOK (P : Params) (E h : ℕ → ℕ) (i : ℕ) : Bool :=
  let n := 2 ^ P.m
  decide (P.lamD * (E i * h (i / 2) + E (n - 1 - i) * h ((n + i) / 2)) ≤ P.lamN * P.S * h i)

def certOK (P : Params) (E h : ℕ → ℕ) (hLo hHi : ℕ) : Bool :=
  decide (1 ≤ P.m) && decide (2 * P.qn ≥ P.qd) && decide (P.qn ≤ P.qd) && decide (1 ≤ P.qn) &&
  decide (1 ≤ P.pb) && decide (1 ≤ P.S) && decide (1 ≤ P.lamD) && decide (1 ≤ hLo) &&
  (List.range (2 ^ P.m)).all (fun a => entOK P E a) &&
  (List.range (2 ^ P.m)).all (fun i => rowOK P E h i && decide (hLo ≤ h i) && decide (h i ≤ hHi))

/-! ## Real-number meaning of the entries -/

section entries

variable (P : Params)

lemma sinLo_le (n a : ℕ) (hn : 1 ≤ n) (ha : a < n) :
    (((sinLo n a).1.toNat : ℕ) : ℝ) / ((sinLo n a).2 : ℝ) ≤ Real.sin (π * (a / (2 * n))) ∧
    0 < ((sinLo n a).2 : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : (0 : ℝ) < (PD * (2 * n) : ℕ) := by
    have : 0 < PD * (2 * n) := by unfold PD; positivity
    exact_mod_cast this
  have hsin0 : 0 ≤ Real.sin (π * (a / (2 * n))) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have : (a : ℝ) / (2 * n) ≤ 1 := by
        rw [div_le_one (by positivity)]; have : (a : ℝ) < n := by exact_mod_cast ha
        linarith
      nlinarith [Real.pi_pos]
  unfold sinLo
  split_ifs with h2
  · -- sine branch
    set D : ℕ := PD * (2 * n)
    set X : ℤ := ((PL * a : ℕ) : ℤ)
    have hd0 : (0 : ℝ) ≤ a / (2 * n) := by positivity
    have hd1 : (a : ℝ) / (2 * n) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; have : (2 * a : ℝ) ≤ n := by exact_mod_cast h2
      linarith
    have key := sin_pi_ge_small hd0 hd1
    simp only at key
    refine ⟨?_, by push_cast; positivity⟩
    set sN : ℤ := 5040 * X * (D : ℤ) ^ 6 - 840 * X ^ 3 * (D : ℤ) ^ 4 + 42 * X ^ 5 * (D : ℤ) ^ 2 - X ^ 7
    have hxD : ((314159265 : ℝ) / 10 ^ 8 * (a / (2 * n))) = (X : ℝ) / (D : ℝ) := by
      simp only [X, D, PL, PD]; push_cast; field_simp; ring
    have hval : (sN : ℝ) / ((5040 * D ^ 7 : ℕ) : ℝ) =
        let x := (314159265 : ℝ) / 10 ^ 8 * (a / (2 * n))
        x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 := by
      simp only
      rw [hxD]
      simp only [sN]; push_cast
      field_simp
      ring
    rcases le_or_gt 0 sN with hs | hs
    · have : ((sN.toNat : ℕ) : ℝ) = (sN : ℝ) := by
        rw [show ((sN.toNat : ℕ) : ℝ) = ((sN.toNat : ℤ) : ℝ) by push_cast; rfl, Int.toNat_of_nonneg hs]
      rw [this, hval]; exact key
    · have : sN.toNat = 0 := by omega
      rw [this]; simp only [Nat.cast_zero, zero_div]; exact hsin0
  · -- cosine branch
    set D : ℕ := PD * (2 * n)
    set Y : ℤ := ((PH * (n - a) : ℕ) : ℤ)
    have hd0 : (1 : ℝ) / 4 ≤ a / (2 * n) := by
      rw [le_div_iff₀ (by positivity)]; have : (n : ℝ) < 2 * a := by exact_mod_cast (not_le.1 h2)
      linarith
    have hd1 : (a : ℝ) / (2 * n) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; have : (a : ℝ) < n := by exact_mod_cast ha
      linarith
    have key := sin_pi_ge_large hd0 hd1
    simp only at key
    refine ⟨?_, by push_cast; positivity⟩
    set sN : ℤ := 720 * (D : ℤ) ^ 6 - 360 * Y ^ 2 * (D : ℤ) ^ 4 + 30 * Y ^ 4 * (D : ℤ) ^ 2 - Y ^ 6
    have hyD : ((314159266 : ℝ) / 10 ^ 8 * (1 / 2 - a / (2 * n))) = (Y : ℝ) / (D : ℝ) := by
      simp only [Y, D, PH, PD]; push_cast
      rw [Nat.cast_sub ha.le]
      field_simp; ring
    have hval : (sN : ℝ) / ((720 * D ^ 6 : ℕ) : ℝ) =
        let y := (314159266 : ℝ) / 10 ^ 8 * (1 / 2 - a / (2 * n))
        1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 := by
      simp only
      rw [hyD]
      simp only [sN]; push_cast
      field_simp
      ring
    rcases le_or_gt 0 sN with hs | hs
    · have : ((sN.toNat : ℕ) : ℝ) = (sN : ℝ) := by
        rw [show ((sN.toNat : ℕ) : ℝ) = ((sN.toNat : ℤ) : ℝ) by push_cast; rfl, Int.toNat_of_nonneg hs]
      rw [this, hval]; exact key
    · have : sN.toNat = 0 := by omega
      rw [this]; simp only [Nat.cast_zero, zero_div]; exact hsin0


/-- `|g_{q₁}(t)|^p ≤ E a / S` whenever `sin²(πt) ≥ sin²(π a/(2n))` and the entry check passes -/
theorem entry_bound (E : ℕ → ℕ) (a : ℕ) (hm : 1 ≤ P.m) (ha : a < 2 ^ P.m)
    (hq : 2 * P.qn ≥ P.qd) (hq2 : P.qn ≤ P.qd) (hqn : 1 ≤ P.qn) (hpb : 1 ≤ P.pb) (hS : 1 ≤ P.S)
    (hok : entOK P E a = true) (t : ℝ)
    (hsin : Real.sin (π * (a / (2 * (2 ^ P.m : ℕ)))) ^ 2 ≤ Real.sin (π * t) ^ 2) :
    ‖g ((P.qn : ℝ) / P.qd) t‖ ^ ((P.pa : ℝ) / P.pb) ≤ (E a : ℝ) / P.S := by
  set n := 2 ^ P.m with hn
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  obtain ⟨hsl, hsd⟩ := sinLo_le n a hn1 ha
  set sd := (sinLo n a).2
  set sv := (sinLo n a).1.toNat
  have hqd : (0 : ℝ) < P.qd := by have : 1 ≤ P.qd := by omega
                                  exact_mod_cast this
  set q₁ : ℝ := (P.qn : ℝ) / P.qd
  have hq₁0 : 0 ≤ q₁ := by positivity
  have hq₁1 : q₁ ≤ 1 := by rw [div_le_one hqd]; exact_mod_cast hq2
  have hc0 : 0 ≤ 4 * q₁ * (1 - q₁) := by nlinarith
  -- step 1: |g|² ≤ 1 − c (s/sd)²
  have hs0 : (0 : ℝ) ≤ (sv : ℝ) / sd := by positivity
  have hs2 : ((sv : ℝ) / sd) ^ 2 ≤ Real.sin (π * t) ^ 2 :=
    (pow_le_pow_left₀ hs0 hsl 2).trans hsin
  have h1 : ‖g q₁ t‖ ^ 2 ≤ 1 - 4 * q₁ * (1 - q₁) * ((sv : ℝ) / sd) ^ 2 := by
    rw [normSq_g]; nlinarith
  -- step 2: that is num/den
  unfold entOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnum0, hineq⟩ := hok
  set V := val2 P a with hV
  have hVden : V.2 = P.qd ^ 2 * sd ^ 2 := rfl
  have hVnum : V.1 = ((P.qd ^ 2 * sd ^ 2 : ℕ) : ℤ) - ((4 * P.qn * (P.qd - P.qn) * sv ^ 2 : ℕ) : ℤ) := rfl
  have hden : (0 : ℝ) < V.2 := by rw [hVden]; push_cast; positivity
  have h2 : 1 - 4 * q₁ * (1 - q₁) * ((sv : ℝ) / sd) ^ 2 = (V.1.toNat : ℝ) / V.2 := by
    have : ((V.1.toNat : ℕ) : ℝ) = (V.1 : ℝ) := by
      rw [show ((V.1.toNat : ℕ) : ℝ) = ((V.1.toNat : ℤ) : ℝ) by push_cast; rfl, Int.toNat_of_nonneg hnum0]
    rw [this, hVnum, hVden]
    simp only [q₁]
    push_cast
    rw [Nat.cast_sub hq2]
    field_simp
  -- step 3: (num/den)^pa ≤ (E/S)^(2pb)
  have hSpos : (0 : ℝ) < P.S := by exact_mod_cast hS
  have h3 : ((V.1.toNat : ℝ) / V.2) ^ P.pa ≤ ((E a : ℝ) / P.S) ^ (2 * P.pb) := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have := hineq
    have h' : ((P.S ^ (2 * P.pb) * V.1.toNat ^ P.pa : ℕ) : ℝ) ≤ ((E a ^ (2 * P.pb) * V.2 ^ P.pa : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    linarith
  -- step 4: roots
  have hx0 : 0 ≤ ‖g q₁ t‖ ^ ((P.pa : ℝ) / P.pb) := Real.rpow_nonneg (norm_nonneg _) _
  have hpow : (‖g q₁ t‖ ^ ((P.pa : ℝ) / P.pb)) ^ (2 * P.pb) = (‖g q₁ t‖ ^ 2) ^ P.pa := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _), ← pow_mul]
    have hpb' : (P.pb : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ P.pb := by exact_mod_cast hpb
                                     linarith
    rw [show (P.pa : ℝ) / P.pb * ((2 * P.pb : ℕ) : ℝ) = ((2 * P.pa : ℕ) : ℝ) by push_cast; field_simp,
      Real.rpow_natCast]
  have hy0 : 0 ≤ ‖g q₁ t‖ ^ 2 := by positivity
  have h4 : (‖g q₁ t‖ ^ ((P.pa : ℝ) / P.pb)) ^ (2 * P.pb) ≤ ((E a : ℝ) / P.S) ^ (2 * P.pb) := by
    rw [hpow]
    refine (pow_le_pow_left₀ hy0 (h1.trans h2.le) P.pa).trans h3
  exact (pow_le_pow_iff_left₀ hx0 (by positivity) (by omega)).1 h4

/-- position of `t` in a half-interval `[u/(2n), (u+1)/(2n)]` controls `sin²(πt)` -/
theorem sin_sq_interval (n u : ℕ) (hn : 1 ≤ n) (hu : u < 2 * n) (t : ℝ)
    (ht0 : (u : ℝ) / (2 * n) ≤ t) (ht1 : t ≤ ((u : ℝ) + 1) / (2 * n)) :
    Real.sin (π * ((if u < n then u else 2 * n - 1 - u : ℕ) / (2 * n))) ^ 2 ≤ Real.sin (π * t) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  split_ifs with h
  · -- t ∈ [u/(2n), 1/2]
    have hu1 : ((u : ℝ) + 1) / (2 * n) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; have : (u : ℝ) + 1 ≤ n := by exact_mod_cast h
      linarith
    have h0 : 0 ≤ Real.sin (π * (u / (2 * n))) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      have : (u : ℝ) / (2 * n) ≤ 1 / 2 := by
        refine le_trans ?_ hu1; apply div_le_div_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    have hle : Real.sin (π * (u / (2 * n))) ≤ Real.sin (π * t) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · have : (0 : ℝ) ≤ u / (2 * n) := by positivity
        nlinarith
      · nlinarith
      · exact mul_le_mul_of_nonneg_left ht0 hpi.le
    exact pow_le_pow_left₀ h0 hle 2
  · -- t ∈ [1/2, (u+1)/(2n)], use 1 − t
    push Not at h
    have hcast : ((2 * n - 1 - u : ℕ) : ℝ) = 2 * n - 1 - u := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    have ht12 : 1 / 2 ≤ t := by
      refine le_trans ?_ ht0
      rw [le_div_iff₀ (by positivity)]; have : (n : ℝ) ≤ u := by exact_mod_cast h
      linarith
    have hd : ((2 * n - 1 - u : ℝ)) / (2 * n) = 1 - ((u : ℝ) + 1) / (2 * n) := by
      field_simp; ring
    rw [hd]
    have e : Real.sin (π * t) = Real.sin (π * (1 - t)) := by
      rw [show π * (1 - t) = π - π * t by ring, Real.sin_pi_sub]
    rw [e]
    have hu2 : ((u : ℝ) + 1) / (2 * n) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (u : ℝ) + 1 ≤ 2 * n := by exact_mod_cast hu
      linarith
    have h0 : 0 ≤ Real.sin (π * (1 - ((u : ℝ) + 1) / (2 * n))) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · nlinarith
      · have : 0 ≤ ((u : ℝ) + 1) / (2 * n) := by positivity
        nlinarith
    have hle : Real.sin (π * (1 - ((u : ℝ) + 1) / (2 * n))) ≤ Real.sin (π * (1 - t)) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · nlinarith
      · nlinarith
      · exact mul_le_mul_of_nonneg_left (by linarith) hpi.le
    exact pow_le_pow_left₀ h0 hle 2

end entries

/-! ## Soundness -/

lemma floor_idx (n : ℕ) (hn : 1 ≤ n) (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    ⌊v * n⌋₊ < n ∧ (⌊v * n⌋₊ : ℝ) / n ≤ v ∧ v < ((⌊v * n⌋₊ : ℝ) + 1) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ⌊v * n⌋₊ < n := by
    rw [Nat.floor_lt (by positivity)]; nlinarith
  refine ⟨h1, ?_, ?_⟩
  · rw [div_le_iff₀ hn']; exact Nat.floor_le (by positivity)
  · rw [lt_div_iff₀ hn']; exact Nat.lt_floor_add_one _

lemma floor_half (n : ℕ) (v : ℝ) (hv0 : 0 ≤ v) : ⌊(v / 2) * n⌋₊ = ⌊v * n⌋₊ / 2 := by
  rw [show v / 2 * n = (v * n) / (2 : ℕ) by push_cast; ring, Nat.floor_div_natCast]

lemma floor_half1 (n : ℕ) (v : ℝ) (hv0 : 0 ≤ v) : ⌊((1 + v) / 2) * n⌋₊ = (n + ⌊v * n⌋₊) / 2 := by
  rw [show (1 + v) / 2 * n = (v * n + (n : ℕ)) / (2 : ℕ) by push_cast; ring, Nat.floor_div_natCast,
    Nat.floor_add_natCast (by positivity), add_comm]

/-- **Soundness of the certificate** (kernel proof). If `certOK` accepts, then for every `q` with
`1 − q₁ ≤ q ≤ q₁` (`q₁ = qn/qd`), every `b`, and every `v ∈ [0,1)`:
`B_b(v) = Σ_{k<2^b} Π_{i=1}^b |g_q((k+v)/2^i)|^p ≤ (hHi/hLo)·λ^b`, `p = pa/pb`, `λ = lamN/lamD`. -/
theorem cert_sound (P : Params) (E h : ℕ → ℕ) (hLo hHi : ℕ) (hc : certOK P E h hLo hHi = true)
    (q : ℝ) (hqlo : 1 - (P.qn : ℝ) / P.qd ≤ q) (hqhi : q ≤ (P.qn : ℝ) / P.qd) (b : ℕ) (v : ℝ)
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    Bsum q ((P.pa : ℝ) / P.pb) b v ≤ (hHi : ℝ) / hLo * ((P.lamN : ℝ) / P.lamD) ^ b := by
  unfold certOK at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hq⟩, hq2⟩, hqn⟩, hpb⟩, hS⟩, hlamD⟩, hLo1⟩, hent⟩, hrow⟩ := hc
  set n := 2 ^ P.m with hn
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  set q₁ : ℝ := (P.qn : ℝ) / P.qd
  set p : ℝ := (P.pa : ℝ) / P.pb
  set lam : ℝ := (P.lamN : ℝ) / P.lamD
  have hp0 : 0 ≤ p := by positivity
  have hqd : (0 : ℝ) < P.qd := by have : 1 ≤ P.qd := by omega
                                  exact_mod_cast this
  have hq₁ : 1 / 2 ≤ q₁ := by
    simp only [q₁]; rw [le_div_iff₀ hqd]; have : (P.qd : ℝ) ≤ 2 * P.qn := by exact_mod_cast hq
    linarith
  have hLo' : (0 : ℝ) < hLo := by exact_mod_cast hLo1
  have hlam0 : 0 ≤ lam := by positivity
  have hSpos : (0 : ℝ) < P.S := by exact_mod_cast hS
  -- entry bounds on the two half-intervals of `I_i`
  have entry : ∀ i < n, ∀ t : ℝ, ∀ u : ℕ, u < 2 * n → (u : ℝ) / (2 * n) ≤ t →
      t ≤ ((u : ℝ) + 1) / (2 * n) →
      ‖g q₁ t‖ ^ p ≤ (E (if u < n then u else 2 * n - 1 - u) : ℝ) / P.S := by
    intro i _ t u hu ht0 ht1
    have ha : (if u < n then u else 2 * n - 1 - u) < n := by split_ifs <;> omega
    have hs := sin_sq_interval n u hn1 hu t ht0 ht1
    exact entry_bound P E _ hm ha hq hq2 hqn hpb hS (hent _ ha) t hs
  -- main induction
  have main : ∀ b : ℕ, ∀ v : ℝ, 0 ≤ v → v < 1 →
      Bsum q₁ p b v ≤ lam ^ b * (h ⌊v * n⌋₊ : ℝ) / hLo := by
    intro b
    induction b with
    | zero =>
      intro v hv0 hv1
      obtain ⟨hi, -, -⟩ := floor_idx n hn1 v hv0 hv1
      rw [Bsum_zero, pow_zero, one_mul, le_div_iff₀ hLo', one_mul]
      exact_mod_cast (hrow _ hi).1.2
    | succ b ih =>
      intro v hv0 hv1
      obtain ⟨hi, hlo, hhi⟩ := floor_idx n hn1 v hv0 hv1
      set i := ⌊v * n⌋₊
      rw [Bsum_succ]
      have hv2 : 0 ≤ v / 2 ∧ v / 2 < 1 := ⟨by positivity, by linarith⟩
      have hv3 : 0 ≤ (1 + v) / 2 ∧ (1 + v) / 2 < 1 := ⟨by positivity, by linarith⟩
      have ih1 := ih (v / 2) hv2.1 hv2.2
      have ih2 := ih ((1 + v) / 2) hv3.1 hv3.2
      rw [floor_half n v hv0] at ih1
      rw [floor_half1 n v hv0] at ih2
      -- entries
      have e1 : ‖g q₁ (v / 2)‖ ^ p ≤ (E i : ℝ) / P.S := by
        have := entry i hi (v / 2) i (by omega)
          (by rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have := hlo; rw [div_le_iff₀ hn'] at this; nlinarith)
          (by rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have := hhi; rw [lt_div_iff₀ hn'] at this; nlinarith)
        simpa [show i < n from hi] using this
      have e2 : ‖g q₁ ((1 + v) / 2)‖ ^ p ≤ (E (n - 1 - i) : ℝ) / P.S := by
        have := entry i hi ((1 + v) / 2) (n + i) (by omega)
          (by rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have := hlo; rw [div_le_iff₀ hn'] at this; push_cast; nlinarith)
          (by rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have := hhi; rw [lt_div_iff₀ hn'] at this; push_cast; nlinarith)
        have hif : ¬ (n + i < n) := by omega
        simp only [hif, if_false] at this
        rwa [show 2 * n - 1 - (n + i) = n - 1 - i by omega] at this
      have r := (hrow i hi).1.1
      simp only [rowOK, decide_eq_true_eq] at r
      have r' : (P.lamD : ℝ) * ((E i : ℝ) * h (i / 2) + (E (n - 1 - i) : ℝ) * h ((n + i) / 2)) ≤
          (P.lamN : ℝ) * P.S * h i := by exact_mod_cast r
      have hlamD : (0 : ℝ) < P.lamD := by exact_mod_cast hlamD
      have hB1 := Bsum_nonneg q₁ p b (v / 2)
      have hB2 := Bsum_nonneg q₁ p b ((1 + v) / 2)
      have hg1 : 0 ≤ ‖g q₁ (v / 2)‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
      have hg2 : 0 ≤ ‖g q₁ ((1 + v) / 2)‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
      calc ‖g q₁ (v / 2)‖ ^ p * Bsum q₁ p b (v / 2) + ‖g q₁ ((1 + v) / 2)‖ ^ p * Bsum q₁ p b ((1 + v) / 2)
          ≤ (E i : ℝ) / P.S * (lam ^ b * (h (i / 2) : ℝ) / hLo) +
            (E (n - 1 - i) : ℝ) / P.S * (lam ^ b * (h ((n + i) / 2) : ℝ) / hLo) := by
            apply add_le_add
            · exact mul_le_mul e1 ih1 hB1 (by positivity)
            · exact mul_le_mul e2 ih2 hB2 (by positivity)
        _ = lam ^ b / (P.S * hLo) * ((E i : ℝ) * h (i / 2) + (E (n - 1 - i) : ℝ) * h ((n + i) / 2)) := by
            field_simp
        _ ≤ lam ^ b / (P.S * hLo) * (lam * P.S * h i) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            simp only [lam]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlamD]; linarith
        _ = lam ^ (b + 1) * (h i : ℝ) / hLo := by field_simp; ring
  -- conclude
  obtain ⟨hi, -, -⟩ := floor_idx n hn1 v hv0 hv1
  have hHi' : (h ⌊v * n⌋₊ : ℝ) ≤ hHi := by exact_mod_cast (hrow _ hi).2
  calc Bsum q p b v ≤ Bsum q₁ p b v := Bsum_mono_q hp0 hq₁ hqlo hqhi b v
    _ ≤ lam ^ b * (h ⌊v * n⌋₊ : ℝ) / hLo := main b v hv0 hv1
    _ ≤ lam ^ b * hHi / hLo := by
        apply div_le_div_of_nonneg_right _ hLo'.le
        exact mul_le_mul_of_nonneg_left hHi' (by positivity)
    _ = (hHi : ℝ) / hLo * lam ^ b := by ring

end E5

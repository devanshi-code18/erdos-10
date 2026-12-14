import E5.FQuarter

/-!
# Theorem 6.11, the generalization `h + F_below/2 ≥ L/2 + 3 log₂ L` (characters modulo `2^K`)

For a set `B'` of odd residues modulo `q = 2^K`, orthogonality of Dirichlet characters gives
`Σ_{b∈B'} ψ(x; q, b) = φ(q)^{-1} Σ_χ c_χ ψ(x, χ)` with `c_χ = Σ_{b∈B'} χ(b)^{-1}`, and Parseval
`Σ_χ |c_χ|² = φ(q)|B'|`. Under GRH for the characters modulo `2^K` the nonprincipal part is at most
`|B'|^{1/2} C x^{1/2} log² x`.
-/

namespace E5.Cyl

open Finset ArithmeticFunction Real DirichletCharacter

/-- `ψ(x, χ) = Σ_{n ≤ x} Λ(n) χ(n)` -/
noncomputable def psiChi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) : ℂ :=
  ∑ n ∈ range (x + 1), (vonMangoldt n : ℂ) * χ (n : ZMod q)

/-- **Named input (GRH for the Dirichlet `L`-functions modulo `2^K`, character form):**
`|ψ(x, χ) − δ_χ x| ≤ C x^{1/2} log² x` uniformly in `2^K ≤ x`, with `δ_χ = 1` for the principal character. -/
def GRHchar2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → ∀ χ : DirichletCharacter ℂ (2 ^ K), ∀ x : ℕ, 2 ^ K ≤ x →
    ‖psiChi χ x - (if χ = 1 then (x : ℂ) else 0)‖ ≤ C * √x * Real.log x ^ 2

variable {q : ℕ} [NeZero q]

/-- orthogonality: `φ(q) ψ(x; q, b) = Σ_χ χ(b)^{-1} ψ(x, χ)` for a unit `b` -/
lemma psiAP_chars (x b : ℕ) (hb : IsUnit (b : ZMod q)) :
    (q.totient : ℂ) * (psiAP x q b : ℂ) = ∑ χ : DirichletCharacter ℂ q, χ ((b : ZMod q)⁻¹) * psiChi χ x := by
  unfold psiChi psiAP
  simp_rw [mul_sum]
  rw [sum_comm]
  push_cast
  rw [sum_filter, mul_sum]
  apply sum_congr rfl; intro n _
  have h := sum_char_inv_mul_char_eq ℂ hb (n : ZMod q)
  have e : ∑ χ : DirichletCharacter ℂ q, χ ((b : ZMod q)⁻¹) * ((vonMangoldt n : ℂ) * χ (n : ZMod q)) =
      (vonMangoldt n : ℂ) * ∑ χ : DirichletCharacter ℂ q, χ ((b : ZMod q)⁻¹) * χ (n : ZMod q) := by
    rw [mul_sum]; apply sum_congr rfl; intro χ _; ring
  rw [e, h]
  have hiff : ((b : ZMod q) = (n : ZMod q)) ↔ n % q = b % q := by
    rw [ZMod.natCast_eq_natCast_iff']; exact eq_comm
  by_cases hbn : n % q = b % q
  · rw [if_pos (hiff.2 hbn), if_pos hbn]; ring
  · rw [if_neg (fun h => hbn (hiff.1 h)), if_neg hbn]; ring

lemma conj_chi_inv (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    (starRingEnd ℂ) (χ ((u : ZMod q)⁻¹)) = χ (u : ZMod q) := by
  have h1 : ‖χ ((u : ZMod q)⁻¹)‖ = 1 := by
    rw [ZMod.inv_coe_unit]; exact χ.unit_norm_eq_one u⁻¹
  have h2 : χ ((u : ZMod q)⁻¹) * χ (u : ZMod q) = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit _ u.isUnit, map_one]
  have h3 : (starRingEnd ℂ) (χ ((u : ZMod q)⁻¹)) * χ ((u : ZMod q)⁻¹) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
  have hne : χ ((u : ZMod q)⁻¹) ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  calc (starRingEnd ℂ) (χ ((u : ZMod q)⁻¹)) = (starRingEnd ℂ) (χ ((u : ZMod q)⁻¹)) *
        (χ ((u : ZMod q)⁻¹) * χ (u : ZMod q)) := by rw [h2, mul_one]
    _ = χ (u : ZMod q) := by rw [← mul_assoc, h3, one_mul]

/-- **Parseval over characters.** For a set `B'` of naturals that are units modulo `q` and pairwise
incongruent modulo `q`, `Σ_χ |Σ_{b∈B'} χ(b)^{-1}|² = φ(q)|B'|`. -/
lemma parseval_chars (B' : Finset ℕ) (hu : ∀ b ∈ B', IsUnit (b : ZMod q))
    (hinj : ∀ b ∈ B', ∀ b' ∈ B', (b : ZMod q) = (b' : ZMod q) → b = b') :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ b ∈ B', χ ((b : ZMod q)⁻¹)‖ ^ 2 = q.totient * B'.card := by
  have key : ∀ χ : DirichletCharacter ℂ q, ((‖∑ b ∈ B', χ ((b : ZMod q)⁻¹)‖ : ℝ) : ℂ) ^ 2 =
      ∑ b ∈ B', ∑ b' ∈ B', χ ((b : ZMod q)⁻¹) * χ (b' : ZMod q) := by
    intro χ
    rw [← Complex.mul_conj', map_sum, sum_mul_sum]
    apply sum_congr rfl; intro b _; apply sum_congr rfl; intro b' hb'
    rw [show (b' : ZMod q) = ((hu b' hb').unit : ZMod q) from rfl, ← conj_chi_inv χ (hu b' hb').unit]
  have hC : ((∑ χ : DirichletCharacter ℂ q, ‖∑ b ∈ B', χ ((b : ZMod q)⁻¹)‖ ^ 2 : ℝ) : ℂ) =
      ((q.totient * B'.card : ℝ) : ℂ) := by
    push_cast
    rw [sum_congr rfl (fun χ _ => key χ), sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ q)))]
    rw [show ∑ b ∈ B', ∑ b' ∈ B', ∑ χ : DirichletCharacter ℂ q, χ ((b : ZMod q)⁻¹) * χ (b' : ZMod q) =
        ∑ b ∈ B', ∑ b' ∈ B', (if (b : ZMod q) = (b' : ZMod q) then (q.totient : ℂ) else 0) from
      sum_congr rfl (fun b hb => sum_congr rfl (fun b' _ => sum_char_inv_mul_char_eq ℂ (hu b hb) _))]
    have : ∀ b ∈ B', ∑ b' ∈ B', (if (b : ZMod q) = (b' : ZMod q) then (q.totient : ℂ) else 0) = q.totient := by
      intro b hb
      rw [sum_ite, sum_const_zero, add_zero, sum_const]
      have : B'.filter (fun b' : ℕ => (b : ZMod q) = (b' : ZMod q)) = {b} := by
        ext b'; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hb', he⟩; exact (hinj b hb b' hb' he).symm
        · rintro rfl; exact ⟨hb, rfl⟩
      rw [this, card_singleton, one_smul]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring
  exact_mod_cast hC

end E5.Cyl

namespace E5.Cyl

open Finset ArithmeticFunction Real DirichletCharacter

lemma card_chars (q : ℕ) [NeZero q] : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = q.totient := by
  have := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [Nat.card_eq_fintype_card] at this; exact_mod_cast this

lemma totient_two_pow (K : ℕ) (hK : 1 ≤ K) : ((2 ^ K).totient : ℝ) = 2 ^ (K - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; push_cast; ring

/-- **Sums over a set of residues, under GRH for the characters modulo `2^K`.** -/
theorem sumB_bound (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ K : ℕ, 1 ≤ K → ∀ χ : DirichletCharacter ℂ (2 ^ K), ∀ x : ℕ, 2 ^ K ≤ x →
      ‖psiChi χ x - (if χ = 1 then (x : ℂ) else 0)‖ ≤ C * √x * Real.log x ^ 2)
    (K : ℕ) (hK : 1 ≤ K) (B' : Finset ℕ) (hodd : ∀ b ∈ B', b % 2 = 1) (hlt : ∀ b ∈ B', b < 2 ^ K)
    (x : ℕ) (hx : 2 ^ K ≤ x) :
    |∑ b ∈ B', psiAP x (2 ^ K) b - B'.card * x / 2 ^ (K - 1)| ≤ √(B'.card : ℝ) * (C * √x * Real.log x ^ 2) := by
  set q := 2 ^ K
  haveI : NeZero q := ⟨by positivity⟩
  have hφ : ((q.totient : ℕ) : ℝ) = 2 ^ (K - 1) := totient_two_pow K hK
  have hφpos : (0 : ℝ) < q.totient := by rw [hφ]; positivity
  have hu : ∀ b ∈ B', IsUnit (b : ZMod q) := by
    intro b hb
    rw [ZMod.isUnit_iff_coprime]
    have h2 : Nat.Coprime b 2 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by have := hodd b hb; omega))
    exact Nat.Coprime.pow_right K h2
  have hinj : ∀ b ∈ B', ∀ b' ∈ B', (b : ZMod q) = (b' : ZMod q) → b = b' := by
    intro b hb b' hb' he
    rw [ZMod.natCast_eq_natCast_iff'] at he
    rwa [Nat.mod_eq_of_lt (hlt b hb), Nat.mod_eq_of_lt (hlt b' hb')] at he
  -- the character expansion
  set c : DirichletCharacter ℂ q → ℂ := fun χ => ∑ b ∈ B', χ ((b : ZMod q)⁻¹)
  set E : DirichletCharacter ℂ q → ℂ := fun χ => psiChi χ x - (if χ = 1 then (x : ℂ) else 0)
  have hexp : (q.totient : ℂ) * (∑ b ∈ B', (psiAP x q b : ℂ)) = (B'.card : ℂ) * x + ∑ χ, c χ * E χ := by
    rw [mul_sum, sum_congr rfl (fun b hb => psiAP_chars x b (hu b hb)), sum_comm]
    have : ∀ χ : DirichletCharacter ℂ q, ∑ b ∈ B', χ ((b : ZMod q)⁻¹) * psiChi χ x =
        c χ * (if χ = 1 then (x : ℂ) else 0) + c χ * E χ := by
      intro χ; simp only [c, E]; rw [← sum_mul]; ring
    rw [sum_congr rfl (fun χ _ => this χ), sum_add_distrib]
    congr 1
    rw [sum_eq_single (1 : DirichletCharacter ℂ q)]
    · simp only [if_true, c]
      rw [sum_congr rfl (fun b hb => MulChar.one_apply (by
        rw [show (b : ZMod q) = ((hu b hb).unit : ZMod q) from rfl, ZMod.inv_coe_unit]; exact Units.isUnit _)),
        sum_const, nsmul_eq_mul, mul_one]
    · intro χ _ hχ; simp [hχ]
    · intro h; exact absurd (mem_univ _) h
  have hE : ∀ χ, ‖E χ‖ ≤ C * √x * Real.log x ^ 2 := fun χ => hC K hK χ x hx
  have hpars := parseval_chars B' hu hinj
  -- Cauchy–Schwarz
  have hcs : (∑ χ : DirichletCharacter ℂ q, ‖c χ‖) ^ 2 ≤ (Fintype.card (DirichletCharacter ℂ q) : ℝ) *
      ∑ χ : DirichletCharacter ℂ q, ‖c χ‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (DirichletCharacter ℂ q))) (f := fun χ => ‖c χ‖)
    simpa [card_univ] using this
  rw [card_chars q] at hcs
  have hpars' : ∑ χ : DirichletCharacter ℂ q, ‖c χ‖ ^ 2 = q.totient * B'.card := hpars
  rw [hpars'] at hcs
  have hsumc : ∑ χ : DirichletCharacter ℂ q, ‖c χ‖ ≤ q.totient * √(B'.card : ℝ) := by
    have h0 : 0 ≤ ∑ χ : DirichletCharacter ℂ q, ‖c χ‖ := sum_nonneg fun _ _ => norm_nonneg _
    have : (∑ χ : DirichletCharacter ℂ q, ‖c χ‖) ≤ √((q.totient : ℝ) * (q.totient * B'.card)) :=
      Real.le_sqrt_of_sq_le hcs
    refine this.trans (le_of_eq ?_)
    rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hφpos.le]
  have herr : ‖∑ χ, c χ * E χ‖ ≤ q.totient * √(B'.card : ℝ) * (C * √x * Real.log x ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ χ, ‖c χ * E χ‖ ≤ ∑ χ : DirichletCharacter ℂ q, ‖c χ‖ * (C * √x * Real.log x ^ 2) := by
          apply sum_le_sum; intro χ _; rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hE χ) (norm_nonneg _)
      _ = (∑ χ : DirichletCharacter ℂ q, ‖c χ‖) * (C * √x * Real.log x ^ 2) := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsumc (by positivity)
  -- back to reals
  have hreal : ((q.totient : ℝ) * (∑ b ∈ B', psiAP x q b - B'.card * x / 2 ^ (K - 1)) : ℝ) =
      ((∑ χ, c χ * E χ : ℂ)).re := by
    have hexp' : (((q.totient : ℝ) * ∑ b ∈ B', psiAP x q b : ℝ) : ℂ) =
        (((B'.card : ℝ) * x : ℝ) : ℂ) + ∑ χ, c χ * E χ := by push_cast; exact hexp
    have := congrArg Complex.re hexp'
    rw [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re] at this
    rw [mul_sub, this, hφ]
    field_simp
    ring
  have habs : |(q.totient : ℝ) * (∑ b ∈ B', psiAP x q b - B'.card * x / 2 ^ (K - 1))| ≤
      q.totient * √(B'.card : ℝ) * (C * √x * Real.log x ^ 2) := by
    rw [hreal]; exact (Complex.abs_re_le_norm _).trans herr
  rw [abs_mul, abs_of_pos hφpos, mul_assoc] at habs
  exact le_of_mul_le_mul_left habs hφpos

end E5.Cyl

namespace E5.Cyl

open Finset ArithmeticFunction Real

/-- the final real-number assembly -/
lemma assemble (npr S NG W E' PP L κ : ℝ) (hL : 2 ≤ L) (hκ : 0 ≤ κ) (hNG : 1 ≤ NG) (hW : 0 < W) (hl : 0 < Real.log 2)
    (hU : npr * ((L - 1) * Real.log 2) ≤ S) (hLo : S ≤ npr * (L * Real.log 2) + PP)
    (hS : |S - NG * W| ≤ NG * E') (hE : E' ≤ κ / L * W) (hPP : PP ≤ 2 / L * W) :
    |npr - NG * W / (L * Real.log 2)| ≤ (4 + 3 * κ) / L * (NG * W / (L * Real.log 2)) := by
  have hL0 : 0 < L := by linarith
  set Mm := NG * W / (L * Real.log 2)
  have hMpos : 0 < Mm := by positivity
  have hNGW : 0 < NG * W := by positivity
  -- lower
  have hlow : Mm * (1 - (κ + 2) / L) ≤ npr := by
    have h1 : NG * W - NG * E' ≤ S := by have := (abs_le.1 hS).1; linarith
    have h2 : NG * E' ≤ NG * W * (κ / L) := by
      have := mul_le_mul_of_nonneg_left hE (show 0 ≤ NG by linarith); nlinarith
    have h3 : PP ≤ NG * W * (2 / L) := by
      have : 2 / L * W ≤ NG * W * (2 / L) := by
        have : 0 ≤ 2 / L * W := by positivity
        nlinarith
      linarith
    have h4 : NG * W * (1 - (κ + 2) / L) ≤ npr * (L * Real.log 2) := by
      have : NG * W * (1 - (κ + 2) / L) = NG * W - NG * W * (κ / L) - NG * W * (2 / L) := by ring
      linarith
    simp only [Mm]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  -- upper
  have hup : npr ≤ Mm * (1 + (2 + 3 * κ) / L) := by
    have h1 : S ≤ NG * W + NG * E' := by have := (abs_le.1 hS).2; linarith
    have h2 : NG * E' ≤ NG * W * (κ / L) := by
      have := mul_le_mul_of_nonneg_left hE (show 0 ≤ NG by linarith); nlinarith
    have hpos : 0 < (L - 1) * Real.log 2 := by have : 0 < L - 1 := by linarith
                                               positivity
    have h3 : npr ≤ NG * W * (1 + κ / L) / ((L - 1) * Real.log 2) := by
      rw [le_div_iff₀ hpos]
      have : NG * W * (1 + κ / L) = NG * W + NG * W * (κ / L) := by ring
      linarith
    refine h3.trans ?_
    rw [div_le_iff₀ hpos]
    have hkey : (1 + κ / L) * L ≤ (1 + (2 + 3 * κ) / L) * (L - 1) := by
      have e : (1 + (2 + 3 * κ) / L) * (L - 1) = L + 1 + 3 * κ - (2 + 3 * κ) / L := by field_simp; ring
      have e2 : (1 + κ / L) * L = L + κ := by field_simp
      rw [e, e2]
      have : (2 + 3 * κ) / L ≤ 1 + 2 * κ := by
        rw [div_le_iff₀ hL0]; nlinarith
      linarith
    have : Mm * (1 + (2 + 3 * κ) / L) * ((L - 1) * Real.log 2) =
        NG * W * ((1 + (2 + 3 * κ) / L) * (L - 1)) / L := by simp only [Mm]; field_simp
    rw [this, le_div_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hkey hNGW.le
    nlinarith
  rw [abs_le]
  constructor
  · have h4 : Mm * ((κ + 2) / L) ≤ (4 + 3 * κ) / L * Mm := by
      rw [mul_comm]; apply mul_le_mul_of_nonneg_right _ hMpos.le
      apply div_le_div_of_nonneg_right (by linarith) hL0.le
    nlinarith
  · have h4 : Mm * (1 + (2 + 3 * κ) / L) - Mm ≤ (4 + 3 * κ) / L * Mm := by
      have : Mm * (1 + (2 + 3 * κ) / L) - Mm = (2 + 3 * κ) / L * Mm := by ring
      rw [this]; apply mul_le_mul_of_nonneg_right _ hMpos.le
      apply div_le_div_of_nonneg_right (by linarith) hL0.le
    linarith

end E5.Cyl

namespace E5.Cyl

open Finset ArithmeticFunction Real E5.Transfer

/-- a progression segment with a common interval -/
lemma psiAP_segment' (q A a Y : ℕ) (hq : 0 < q) (hA : q ∣ A) (ha : a < q) (hA1 : 1 ≤ A) :
    psiAP (A + q * Y - 1) q a - psiAP (A - 1) q a = ∑ m ∈ range Y, (vonMangoldt (A + a + q * m) : ℝ) := by
  unfold psiAP
  obtain ⟨t, rfl⟩ := hA
  have hsplit : (range (q * t + q * Y - 1 + 1)).filter (fun n => n % q = a % q) =
      (range (q * t - 1 + 1)).filter (fun n => n % q = a % q) ∪ (range Y).image (fun m => q * t + a + q * m) := by
    ext n
    simp only [mem_filter, mem_range, mem_union, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hn : n < q * t
      · left; exact ⟨by omega, h2⟩
      · right
        push Not at hn
        rw [Nat.mod_eq_of_lt ha] at h2
        have hmod : (n - q * t) % q = a := by
          have e : n = (n - q * t) + q * t := by omega
          rw [e, Nat.add_mul_mod_self_left] at h2; exact h2
        have hd := Nat.div_add_mod (n - q * t) q
        refine ⟨(n - q * t) / q, ?_, ?_⟩
        · by_contra hY; push Not at hY
          have : q * Y ≤ q * ((n - q * t) / q) := Nat.mul_le_mul_left q hY
          omega
        · omega
    · rintro (⟨h1, h2⟩ | ⟨m, hm, rfl⟩)
      · exact ⟨by omega, h2⟩
      · refine ⟨?_, ?_⟩
        · have : q * m + q ≤ q * Y := by rw [← mul_add_one]; exact Nat.mul_le_mul_left q hm
          omega
        · rw [Nat.mod_eq_of_lt ha, show q * t + a + q * m = a + q * (t + m) by ring, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt ha]
  have hdisj : Disjoint ((range (q * t - 1 + 1)).filter (fun n => n % q = a % q))
      ((range Y).image (fun m => q * t + a + q * m)) := by
    rw [disjoint_left]
    intro n h1 h2
    simp only [mem_filter, mem_range, mem_image] at h1 h2
    obtain ⟨m, _, rfl⟩ := h2
    omega
  rw [hsplit, sum_union hdisj, add_sub_cancel_left, sum_image]
  intro a' _ b' _ hab
  simp only at hab
  exact Nat.eq_of_mul_eq_mul_left hq (by omega)

/-- the low residues and the high parts of the cylinder -/
def lowSet (K : ℕ) (P : Finset ℕ) (val : ℕ → Bool) : Finset ℕ := cyl K (P.filter (· < K)) val

def highSet (L K h : ℕ) (P : Finset ℕ) (val : ℕ → Bool) : Finset ℕ :=
  (range (2 ^ (L - K - h))).filter (fun c => ∀ i ∈ P, K + h ≤ i → c.testBit (i - K - h) = val i)

lemma good_eq (L K h : ℕ) (P : Finset ℕ) (val : ℕ → Bool) (hblock : ∀ i ∈ P, ¬ (K ≤ i ∧ i < K + h)) :
    good L K h P val = lowSet K P val ×ˢ highSet L K h P val := by
  ext ⟨a, c⟩
  simp only [good, lowSet, highSet, cyl, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨ha, hc⟩, hP⟩
    refine ⟨⟨ha, fun i hi => ?_⟩, hc, fun i hi hi2 => ?_⟩
    · have := hP i hi.1
      rw [testBit_Φ K h a c 0 i ha (by positivity), if_pos hi.2] at this
      exact this
    · have := hP i hi
      rw [testBit_Φ K h a c 0 i ha (by positivity), if_neg (by omega), if_neg (by omega),
        show i - K - h = i - K - h from rfl] at this
      exact this
  · rintro ⟨⟨ha, hlo⟩, hc, hhi⟩
    refine ⟨⟨ha, hc⟩, fun i hi => ?_⟩
    rw [testBit_Φ K h a c 0 i ha (by positivity)]
    by_cases h1 : i < K
    · rw [if_pos h1]; exact hlo i ⟨hi, h1⟩
    · have := hblock i hi
      rw [if_neg h1, if_neg (by omega)]
      exact hhi i hi (by omega)

end E5.Cyl

namespace E5.Cyl

open Finset ArithmeticFunction Real E5.Transfer

lemma rpow_bound (L : ℕ) (e : ℝ) (hL : 1 ≤ L) (he : (L : ℝ) / 2 + 3 * Real.logb 2 L ≤ e) :
    √((2 : ℝ) ^ L) * (L : ℝ) ^ 3 ≤ (2 : ℝ) ^ e := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : √((2 : ℝ) ^ L) = (2 : ℝ) ^ ((L : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  have hL3 : (L : ℝ) ^ 3 = (2 : ℝ) ^ (3 * Real.logb 2 L) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hL',
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hs, hL3, ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he

set_option maxHeartbeats 4000000 in
/-- **Theorem 6.11, generalization.** Under GRH for the characters modulo `2^K`: the count of Theorem 6.11
holds whenever `h + F_below/2 ≥ L/2 + 3 log₂ L`, where `F_below = K − #(P ∩ [0, K))` is the number of
free positions below the block (in any pattern); the digits above the block are arbitrary. -/
theorem cylinder_count_gen (hG : GRHchar2) :
    ∃ C₁ : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ (P : Finset ℕ) (val : ℕ → Bool) (K h : ℕ),
      P ⊆ range L → 0 ∈ P → L - 1 ∈ P → val 0 = true → val (L - 1) = true → 1 ≤ K → K + h + 1 ≤ L →
      (∀ i ∈ P, ¬ (K ≤ i ∧ i < K + h)) →
      (L : ℝ) / 2 + 3 * Real.logb 2 L ≤ h + ((K - (P.filter (· < K)).card : ℕ) : ℝ) / 2 →
      |(((cyl L P val).filter Nat.Prime).card : ℝ) - 2 * (cyl L P val).card / (L * Real.log 2)| ≤
        C₁ / L * (2 * (cyl L P val).card / (L * Real.log 2)) := by
  obtain ⟨C, hC0, hC⟩ := hG
  set κ : ℝ := 2 * C * Real.log 2 ^ 2
  have hκ : 0 ≤ κ := by positivity
  refine ⟨4 + 3 * κ, fun L hL P val K h hPsub hP0 hPL hv0 hvL hK hKh hblock hF => ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set Plo := P.filter (· < K)
  set F := K - Plo.card
  have hPlo : Plo ⊆ range K := fun i hi => mem_range.2 (mem_filter.1 hi).2
  have hPloc : Plo.card ≤ K := by simpa using card_le_card hPlo
  set Blo := lowSet K P val
  set Hhi := highSet L K h P val
  have hBlo : Blo.card = 2 ^ F := card_cyl K Plo val hPlo
  -- `h ≥ 1`
  have hh1 : 1 ≤ h := by
    by_contra h0; push Not at h0
    have : h = 0 := by omega
    rw [this] at hF
    have hFK : (F : ℝ) ≤ L := by
      have : F ≤ L := by omega
      exact_mod_cast this
    have := Real.logb_pos (b := 2) (by norm_num) (show (1 : ℝ) < L by linarith)
    push_cast at hF; linarith
  set Cy := cyl L P val
  -- the decomposition
  have hsum : ∀ f : ℕ → ℝ, ∑ x ∈ Cy, f x = ∑ c ∈ Hhi, ∑ a ∈ Blo, ∑ m ∈ range (2 ^ h), f (Φ K h a c m) := by
    intro f
    rw [sum_cyl L K h (by omega) P val hblock f, good_eq L K h P val hblock, sum_product, sum_comm]
  have hcard : (Cy.card : ℝ) = Hhi.card * (Blo.card * 2 ^ h) := by
    have := hsum (fun _ => 1)
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
    rw [this]; push_cast; ring
  set NG : ℝ := (Hhi.card : ℝ)
  set W : ℝ := (Blo.card : ℝ) * 2 ^ (h + 1)
  set E' : ℝ := √(Blo.card : ℝ) * (2 * (C * √((2 : ℝ) ^ L) * (L * Real.log 2) ^ 2))
  -- one high part
  have hBodd : ∀ b ∈ Blo, b % 2 = 1 := by
    intro b hb
    simp only [Blo, lowSet, cyl, mem_filter] at hb
    have := hb.2 0 ⟨hP0, by omega⟩
    rw [hv0, Nat.testBit_zero] at this; simpa using this
  have hBlt : ∀ b ∈ Blo, b < 2 ^ K := fun b hb => mem_range.1 (mem_filter.1 hb).1
  have hpiece : ∀ c ∈ Hhi, |∑ a ∈ Blo, ∑ m ∈ range (2 ^ h), (vonMangoldt (Φ K h a c m) : ℝ) - W| ≤ E' := by
    intro c hc
    simp only [Hhi, highSet, mem_filter, mem_range] at hc
    obtain ⟨hcl, hcb⟩ := hc
    obtain ⟨A, hAdef⟩ : ∃ A, A = 2 ^ (K + h) * c := ⟨_, rfl⟩
    have hc1 : 1 ≤ c := by
      have ht := hcb (L - 1) hPL (by omega)
      rw [hvL] at ht
      exact le_trans Nat.one_le_two_pow (Nat.ge_two_pow_of_testBit ht)
    have hA1 : 2 ^ K + 1 < A := by
      have h2 : 2 ^ (K + h) ≤ A := by rw [hAdef]; exact Nat.le_mul_of_pos_right _ hc1
      have h3 : 2 ^ (K + 1) ≤ 2 ^ (K + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
      have h5 : 2 ≤ 2 ^ K := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
      omega
    have hAL : A + 2 ^ K * 2 ^ h ≤ 2 ^ L := by
      have h1 : 2 ^ (K + h) * c + 2 ^ (K + h) ≤ 2 ^ (K + h) * 2 ^ (L - K - h) := by
        rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hcl
      rw [← pow_add, show K + h + (L - K - h) = L by omega] at h1
      rw [hAdef, ← pow_add]; exact h1
    have hΦ : ∀ a m, Φ K h a c m = A + a + 2 ^ K * m := fun a m => by rw [hAdef]; simp only [Φ]; ring
    have hAdvd : 2 ^ K ∣ A := ⟨2 ^ h * c, by rw [hAdef]; ring⟩
    clear hAdef
    have hseg : ∀ a ∈ Blo, ∑ m ∈ range (2 ^ h), (vonMangoldt (Φ K h a c m) : ℝ) =
        psiAP (A + 2 ^ K * 2 ^ h - 1) (2 ^ K) a - psiAP (A - 1) (2 ^ K) a := by
      intro a ha
      simp_rw [hΦ]
      rw [psiAP_segment' (2 ^ K) A a (2 ^ h) (by positivity) hAdvd (hBlt a ha) (by omega)]
    rw [sum_congr rfl hseg, sum_sub_distrib]
    set x₁ := A + 2 ^ K * 2 ^ h - 1
    set x₀ := A - 1
    have hx₁ : 2 ^ K ≤ x₁ := by simp only [x₁]; have : 1 ≤ 2 ^ K * 2 ^ h := Nat.one_le_iff_ne_zero.2 (by positivity); omega
    have hx₀ : 2 ^ K ≤ x₀ := by simp only [x₀]; omega
    have hx₁L : x₁ < 2 ^ L := by simp only [x₁]; omega
    have hx₀L : x₀ < 2 ^ L := by simp only [x₀]; omega
    have b1 := sumB_bound C hC0 hC K hK Blo hBodd hBlt x₁ hx₁
    have b0 := sumB_bound C hC0 hC K hK Blo hBodd hBlt x₀ hx₀
    have hmain : (Blo.card : ℝ) * x₁ / 2 ^ (K - 1) - Blo.card * x₀ / 2 ^ (K - 1) = W := by
      have e : (x₁ : ℝ) - x₀ = 2 ^ K * 2 ^ h := by
        simp only [x₁, x₀]
        have : 1 ≤ 2 ^ K * 2 ^ h := Nat.one_le_iff_ne_zero.2 (by positivity)
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have : (2 : ℝ) ^ K = 2 ^ (K - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      have e2 : (Blo.card : ℝ) * x₁ / 2 ^ (K - 1) - Blo.card * x₀ / 2 ^ (K - 1) =
          Blo.card * ((x₁ : ℝ) - x₀) / 2 ^ (K - 1) := by ring
      rw [e2, e, this]; simp only [W]; field_simp; ring
    have hE : ∀ x : ℕ, 1 ≤ x → x < 2 ^ L → C * √(x : ℝ) * Real.log x ^ 2 ≤ C * √((2 : ℝ) ^ L) * (L * Real.log 2) ^ 2 := by
      intro x hx1 hxL
      have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx1)
      apply mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_of_lt x L hxL) hC0)
        (pow_le_pow_left₀ hl0 (log_le_of_lt x L hx1 hxL) 2) (sq_nonneg _) (by positivity)
    have e1 := hE x₁ (by omega) hx₁L
    have e0 := hE x₀ (by omega) hx₀L
    have hsq : 0 ≤ √(Blo.card : ℝ) := Real.sqrt_nonneg _
    have : ∑ a ∈ Blo, psiAP x₁ (2 ^ K) a - ∑ a ∈ Blo, psiAP x₀ (2 ^ K) a - W =
        (∑ a ∈ Blo, psiAP x₁ (2 ^ K) a - Blo.card * x₁ / 2 ^ (K - 1)) -
          (∑ a ∈ Blo, psiAP x₀ (2 ^ K) a - Blo.card * x₀ / 2 ^ (K - 1)) := by rw [← hmain]; ring
    rw [this]
    calc _ ≤ |∑ a ∈ Blo, psiAP x₁ (2 ^ K) a - Blo.card * x₁ / 2 ^ (K - 1)| +
          |∑ a ∈ Blo, psiAP x₀ (2 ^ K) a - Blo.card * x₀ / 2 ^ (K - 1)| := abs_sub _ _
      _ ≤ √(Blo.card : ℝ) * (C * √(x₁ : ℝ) * Real.log x₁ ^ 2) + √(Blo.card : ℝ) * (C * √(x₀ : ℝ) * Real.log x₀ ^ 2) :=
          add_le_add b1 b0
      _ ≤ E' := by
          simp only [E']
          have := mul_le_mul_of_nonneg_left e1 hsq
          have := mul_le_mul_of_nonneg_left e0 hsq
          linarith
  have hψ : |∑ x ∈ Cy, (vonMangoldt x : ℝ) - NG * W| ≤ NG * E' := by
    rw [hsum]
    have : ∑ c ∈ Hhi, ∑ a ∈ Blo, ∑ m ∈ range (2 ^ h), (vonMangoldt (Φ K h a c m) : ℝ) - NG * W =
        ∑ c ∈ Hhi, (∑ a ∈ Blo, ∑ m ∈ range (2 ^ h), (vonMangoldt (Φ K h a c m) : ℝ) - W) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ c ∈ Hhi, E' := sum_le_sum hpiece
      _ = NG * E' := by rw [sum_const, nsmul_eq_mul]
  -- primes against `Λ` (as for the main count)
  have hrange : ∀ x ∈ Cy, 2 ^ (L - 1) ≤ x ∧ x < 2 ^ L := by
    intro x hx
    simp only [Cy, cyl, mem_filter, mem_range] at hx
    exact ⟨Nat.ge_two_pow_of_testBit (by rw [hx.2 _ hPL, hvL]), hx.1⟩
  set npr : ℝ := ((Cy.filter Nat.Prime).card : ℝ)
  have hnpr : npr = ∑ x ∈ Cy, (if x.Prime then (1 : ℝ) else 0) := by
    simp only [npr]; rw [card_filter]; push_cast; rfl
  have hU : npr * ((L - 1 : ℝ) * Real.log 2) ≤ ∑ x ∈ Cy, (vonMangoldt x : ℝ) := by
    rw [hnpr, sum_mul]
    apply sum_le_sum; intro x hx
    obtain ⟨h1, h2⟩ := hrange x hx
    split_ifs with hp
    · rw [one_mul, vonMangoldt_apply_prime hp]
      have : ((L - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
        rw [← Real.log_pow]; apply Real.log_le_log (by positivity); exact_mod_cast h1
      push_cast [Nat.cast_sub (by omega : 1 ≤ L)] at this; exact this
    · rw [zero_mul]; exact vonMangoldt_nonneg
  have hPP := nonprime_lambda L
  have hLo : ∑ x ∈ Cy, (vonMangoldt x : ℝ) ≤ npr * (L * Real.log 2) + (√((2 : ℝ) ^ L) + 1) * (L + 1) * L := by
    have hsplit : ∑ x ∈ Cy, (vonMangoldt x : ℝ) ≤ ∑ x ∈ Cy, ((if x.Prime then (1 : ℝ) else 0) * (L * Real.log 2) +
        (if ¬ x.Prime then (vonMangoldt x : ℝ) else 0)) := by
      apply sum_le_sum; intro x hx
      obtain ⟨h1, h2⟩ := hrange x hx
      by_cases hp : x.Prime
      · rw [if_pos hp, if_neg (not_not.2 hp), vonMangoldt_apply_prime hp, one_mul, add_zero]
        exact log_le_of_lt x L (by have := Nat.one_le_two_pow (n := L - 1); omega) h2
      · rw [if_neg hp, if_pos hp]; simp
    refine hsplit.trans ?_
    rw [sum_add_distrib, ← sum_mul, ← hnpr]
    apply add_le_add le_rfl
    refine le_trans ?_ hPP
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [mem_filter, mem_range] at hx ⊢
      exact ⟨(hrange x hx.1).2, hx.2⟩
    · intro x _ _; exact vonMangoldt_nonneg
  -- size facts
  have hBpos : (0 : ℝ) < Blo.card := by rw [hBlo]; positivity
  have hWpos : 0 < W := by positivity
  have hsB : √(Blo.card : ℝ) = (2 : ℝ) ^ ((F : ℝ) / 2) := by
    rw [hBlo, Real.sqrt_eq_rpow]; push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  have hkey := rpow_bound L ((h : ℝ) + (F : ℝ) / 2) hL1 hF
  have hsB2 : √(Blo.card : ℝ) * 2 ^ h = (2 : ℝ) ^ ((h : ℝ) + (F : ℝ) / 2) := by
    rw [hsB, Real.rpow_add (by norm_num), Real.rpow_natCast]; ring
  set s := √((2 : ℝ) ^ L)
  have hs1 : 1 ≤ s := by rw [Real.one_le_sqrt]; exact one_le_pow₀ (by norm_num)
  have hE'W : E' ≤ κ / L * W := by
    -- `E'/W = C s (L log 2)² / (√|B| 2^h) ≤ C (log 2)²/L`
    have hB : (Blo.card : ℝ) = √(Blo.card : ℝ) * √(Blo.card : ℝ) := (Real.mul_self_sqrt hBpos.le).symm
    have hsBpos : 0 < √(Blo.card : ℝ) := Real.sqrt_pos.2 hBpos
    have hW' : W = 2 * √(Blo.card : ℝ) * (√(Blo.card : ℝ) * 2 ^ h) := by
      simp only [W]; rw [pow_succ]; nth_rewrite 1 [hB]; ring
    rw [hW', hsB2, div_mul_eq_mul_div, le_div_iff₀ hL0]
    have hE'L : E' * L = 2 * √(Blo.card : ℝ) * C * Real.log 2 ^ 2 * (s * (L : ℝ) ^ 3) := by
      simp only [E', s]; ring
    rw [hE'L]
    have h2 := mul_le_mul_of_nonneg_left hkey (show 0 ≤ 2 * √(Blo.card : ℝ) * C * Real.log 2 ^ 2 by positivity)
    have h3 : 0 ≤ 2 * √(Blo.card : ℝ) * C * Real.log 2 ^ 2 * (2 : ℝ) ^ ((h : ℝ) + (F : ℝ) / 2) := by positivity
    simp only [κ]
    nlinarith
  have hPPW : (√((2 : ℝ) ^ L) + 1) * (L + 1) * L ≤ 2 / L * W := by
    have hW2 : (2 : ℝ) ^ ((h : ℝ) + (F : ℝ) / 2) ≤ Blo.card * 2 ^ h := by
      rw [← hsB2]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : (1 : ℝ) ≤ Blo.card := by rw [hBlo]; exact_mod_cast Nat.one_le_two_pow
      have h1 : (1 : ℝ) ≤ √(Blo.card : ℝ) := Real.one_le_sqrt.2 this
      calc √(Blo.card : ℝ) = √(Blo.card : ℝ) * 1 := by ring
        _ ≤ √(Blo.card : ℝ) * √(Blo.card : ℝ) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = Blo.card := Real.mul_self_sqrt hBpos.le
    have hW3 : s * (L : ℝ) ^ 3 ≤ W / 2 := by
      simp only [W]; rw [show (2 : ℝ) ^ (h + 1) = 2 ^ h * 2 from pow_succ 2 h]; linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
    have e1 : (√((2 : ℝ) ^ L) + 1) * (L + 1) * L * L ≤ 4 * (s * (L : ℝ) ^ 3) := by
      have : (√((2 : ℝ) ^ L) + 1) ≤ 2 * s := by simp only [s]; linarith
      have : ((L : ℝ) + 1) ≤ 2 * L := by linarith
      calc (√((2 : ℝ) ^ L) + 1) * (L + 1) * L * L ≤ (2 * s) * (2 * L) * L * L := by gcongr
        _ = 4 * (s * (L : ℝ) ^ 3) := by ring
    nlinarith
  -- the empty case
  rcases Nat.eq_zero_or_pos Hhi.card with hG0 | hGpos
  · have hC0' : (Cy.card : ℝ) = 0 := by rw [hcard]; simp [NG, hG0]
    have hCy : Cy = ∅ := card_eq_zero.1 (by exact_mod_cast hC0')
    simp [npr, hCy]
  have hNG : (1 : ℝ) ≤ NG := by
    have : (1 : ℝ) ≤ (Hhi.card : ℝ) := by exact_mod_cast hGpos
    exact this
  have hM : 2 * (Cy.card : ℝ) / (L * Real.log 2) = NG * W / (L * Real.log 2) := by
    rw [hcard]; simp only [NG, W]; rw [pow_succ]; ring
  rw [hM]
  exact assemble npr _ NG W E' _ L κ hLr hκ hNG hWpos hl2 (by simpa using hU) hLo hψ hE'W hPPW

end E5.Cyl

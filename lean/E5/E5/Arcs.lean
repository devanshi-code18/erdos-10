import E5.ArcsBase

/-!
# Step 1: `sup_θ |S(θ) − S_Q(θ)| ≪ N^{4/5} L^4`, modulo Lemma 6.13 and Vaughan's minor-arc bound

Named inputs (literature / paper results used as hypotheses):

* `LemmaG` (paper Lemma 6.13, "GRH with an additive twist", its stated consequence): there is `C` such
  that for all integers `x ≥ 2`, `1 ≤ q ≤ x`, `a` coprime to `q`, and real `β`,
  `|Σ_{n≤x} Λ(n) e(n(a/q+β)) − (μ(q)/φ(q)) Σ_{n≤x} e(nβ)| ≤ C q^{1/2} x^{1/2} (1+|β|x)^{1/2} log²(qx)`.
* `VaughanMinor` (R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Theorem 3.1): there is `C` such that
  for all integers `x ≥ 2`, `q ≥ 1`, `a` coprime to `q`, and real `θ` with `|θ − a/q| ≤ q^{−2}`,
  `|Σ_{n≤x} Λ(n) e(nθ)| ≤ C (x q^{−1/2} + x^{4/5} + x^{1/2} q^{1/2}) (log x)^4`.
-/

namespace E5

open Real Finset ArithmeticFunction

/-- **Lemma 6.13** (consequence form), named input. -/
def LemmaG : Prop :=
  ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ x → ∀ a : ℤ, Int.gcd a q = 1 → ∀ β : ℝ,
    ‖∑ n ∈ Icc 1 x, ((vonMangoldt n : ℝ) : ℂ) * ee (n * (a / q + β)) -
      ((moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) * ∑ n ∈ Icc 1 x, ee (n * β)‖ ≤
      C * √q * √x * √(1 + |β| * x) * Real.log (q * x) ^ 2

/-- **Vaughan's minor-arc bound** (Theorem 3.1 of Vaughan's book), named input. -/
def VaughanMinor : Prop :=
  ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, Int.gcd a q = 1 → ∀ θ : ℝ, |θ - a / q| ≤ 1 / (q : ℝ) ^ 2 →
    ‖∑ n ∈ Icc 1 x, ((vonMangoldt n : ℝ) : ℂ) * ee (n * θ)‖ ≤
      C * (x / √q + (x : ℝ) ^ ((4 : ℝ) / 5) + √(x * q)) * Real.log x ^ 4

/-! ## The model as a sum of geometric sums -/

/-- reduced pairs `(r, b)`, `1 ≤ r ≤ Q`, `0 ≤ b < r`, `(b, r) = 1` -/
def Pairs (Q : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Icc 1 Q).sigma (fun r => (range r).filter (fun b => Nat.Coprime b r))

lemma SQ_eq (L Q : ℕ) (θ : ℝ) :
    SQ L Q θ = ∑ p ∈ Pairs Q, ((moebius p.1 : ℤ) : ℂ) / (Nat.totient p.1 : ℂ) * VN (2 ^ L) (θ + p.2 / p.1) := by
  unfold SQ LamQ cR Pairs VN
  rw [sum_sigma]
  have lhs : ∀ n ∈ range (2 ^ L), (∑ r ∈ Icc 1 Q, ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
      ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), ee (b * n / r)) * ee (n * θ) =
      ∑ r ∈ Icc 1 Q, ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r),
        ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) * ee (n * (θ + b / r)) := by
    intro n _
    rw [sum_mul]; apply sum_congr rfl; intro r _
    rw [mul_assoc, sum_mul, mul_sum]; apply sum_congr rfl; intro b _
    rw [← ee_add]; congr 2; ring
  rw [sum_congr rfl lhs, sum_comm]
  apply sum_congr rfl; intro r _
  rw [sum_comm]
  apply sum_congr rfl; intro b _
  rw [mul_sum]

/-- the point of a pair -/
noncomputable def pt (p : Σ _ : ℕ, ℕ) : ℝ := (p.2 : ℝ) / p.1

lemma pt_injOn (Q : ℕ) : Set.InjOn pt (Pairs Q) := by
  rintro ⟨r, b⟩ hp ⟨r', b'⟩ hp' he
  simp only [Pairs, mem_coe, mem_sigma, mem_Icc, mem_filter, mem_range] at hp hp'
  simp only [pt] at he
  obtain ⟨h1, h2⟩ := frac_inj (by omega) (by omega) hp.2.2 hp'.2.2 he
  subst h1 h2; rfl

lemma sep_pairs (Q : ℕ) (hQ : 1 ≤ Q) : Sep ((Pairs Q).image pt) (1 / (Q : ℝ) ^ 2) := by
  intro x hx y hy hne
  obtain ⟨⟨r, b⟩, hp, rfl⟩ := mem_image.1 hx
  obtain ⟨⟨r', b'⟩, hp', rfl⟩ := mem_image.1 hy
  simp only [Pairs, mem_sigma, mem_Icc, mem_filter, mem_range] at hp hp'
  simp only [pt] at hne ⊢
  have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr' : (0 : ℝ) < r' := by exact_mod_cast (show 0 < r' by omega)
  set m : ℤ := (b : ℤ) * r' - b' * r
  have e : (b : ℝ) / r - b' / r' = (m : ℝ) / ((r * r' : ℕ) : ℝ) := by
    simp only [m]; push_cast; field_simp
  rw [e]
  have hrr0 : (0 : ℤ) < ((r * r' : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hnd : ¬ ((r * r' : ℕ) : ℤ) ∣ m := by
    rintro ⟨k, hk⟩
    have hm0 : m ≠ 0 := by
      intro h0; apply hne
      have : (b : ℝ) * r' = b' * r := by
        have : ((b * r' : ℤ) : ℝ) = ((b' * r : ℤ) : ℝ) := by
          congr 1; simp only [m] at h0; linarith
        push_cast at this; exact this
      field_simp; linarith
    have hlt : |m| < ((r * r' : ℕ) : ℤ) := by
      simp only [m]; push_cast
      have a1 : (b : ℤ) * r' < r * r' := by
        have : (b : ℤ) < r := by exact_mod_cast hp.2.1
        nlinarith
      have a2 : (b' : ℤ) * r < r * r' := by
        have : (b' : ℤ) < r' := by exact_mod_cast hp'.2.1
        nlinarith
      rw [abs_lt]; constructor <;> nlinarith
    rw [hk] at hlt hm0
    have hk0 : k ≠ 0 := by rintro rfl; simp at hm0
    have : ((r * r' : ℕ) : ℤ) ≤ |((r * r' : ℕ) : ℤ) * k| := by
      rw [abs_mul, abs_of_nonneg hrr0.le]
      exact le_mul_of_one_le_right hrr0.le (Int.one_le_abs hk0)
    linarith
  have h := cd_rat m (r * r') (Nat.mul_pos (by omega) (by omega)) hnd
  have hrr : ((r * r' : ℕ) : ℝ) ≤ (Q : ℝ) ^ 2 := by
    push_cast
    have a : (r : ℝ) ≤ Q := by exact_mod_cast hp.1.2
    have b2 : (r' : ℝ) ≤ Q := by exact_mod_cast hp'.1.2
    nlinarith
  calc 1 / (Q : ℝ) ^ 2 ≤ 1 / ((r * r' : ℕ) : ℝ) := one_div_le_one_div_of_le (by exact_mod_cast hrr0) hrr
    _ ≤ _ := h

/-- the special pair `(q₀, (−a) mod q₀)` -/
noncomputable def special (q0 : ℕ) (a : ℤ) : Σ _ : ℕ, ℕ := ⟨q0, ((-a) % (q0 : ℤ)).toNat⟩

/-- the special pair lies in `Pairs Q` when `q₀ ≤ Q` -/
lemma special_mem (Q q0 : ℕ) (a : ℤ) (hq0 : 1 ≤ q0) (hQ : q0 ≤ Q) (ha : Int.gcd a q0 = 1) :
    special q0 a ∈ Pairs Q := by
  simp only [special, Pairs, mem_sigma, mem_Icc, mem_filter, mem_range]
  have hq : (0 : ℤ) < q0 := by exact_mod_cast hq0
  have h0 : 0 ≤ (-a) % (q0 : ℤ) := Int.emod_nonneg _ hq.ne'
  have h1 : (-a) % (q0 : ℤ) < q0 := Int.emod_lt_of_pos _ hq
  refine ⟨⟨hq0, hQ⟩, by omega, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast, Int.toNat_of_nonneg h0]
  rw [Int.gcd_emod, Int.neg_gcd]; exact ha

/-- non-special pairs are far from `a/q₀` -/
lemma far_from (q0 : ℕ) (a : ℤ) (hq0 : 1 ≤ q0) (ha : Int.gcd a q0 = 1) (p : Σ _ : ℕ, ℕ)
    (hp : 1 ≤ p.1 ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1) (hns : p ≠ special q0 a) :
    1 / ((p.1 * q0 : ℕ) : ℝ) ≤ cd (a / q0 + pt p) := by
  obtain ⟨r, b⟩ := p
  simp only at hp
  show 1 / ((r * q0 : ℕ) : ℝ) ≤ cd (a / q0 + pt ⟨r, b⟩)
  have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hq : (0 : ℝ) < q0 := by exact_mod_cast (show 0 < q0 by omega)
  have e : (a : ℝ) / q0 + pt ⟨r, b⟩ = ((a * r + b * q0 : ℤ) : ℝ) / ((r * q0 : ℕ) : ℝ) := by
    simp only [pt]; push_cast; field_simp
  rw [e]
  apply cd_rat _ _ (Nat.mul_pos (by omega) (by omega))
  rintro ⟨k, hk⟩
  apply hns
  -- q₀ ∣ a r and r ∣ b q₀
  have h1 : (q0 : ℤ) ∣ a * r := ⟨r * k - b, by push_cast at hk; linarith⟩
  have h2 : (r : ℤ) ∣ b * q0 := ⟨q0 * k - a, by push_cast at hk; linarith⟩
  have hq0r : (q0 : ℤ) ∣ r := by
    have : IsCoprime (q0 : ℤ) a := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact ha
    exact this.dvd_of_dvd_mul_left h1
  have hrq0 : (r : ℤ) ∣ q0 := by
    have : IsCoprime (r : ℤ) b := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]; exact Nat.Coprime.symm hp.2.2
    exact this.dvd_of_dvd_mul_left h2
  have hrr : r = q0 := by
    have := Int.dvd_antisymm (by positivity) (by positivity) hrq0 hq0r
    exact_mod_cast this
  subst hrr
  have hdiv : (r : ℤ) ∣ b - -a := by
    refine ⟨k, ?_⟩
    have hr0 : (r : ℤ) ≠ 0 := by positivity
    have : (r : ℤ) * (b - -a) = r * (r * k) := by push_cast at hk; linarith
    exact mul_left_cancel₀ hr0 this
  have hmod : (-a) % (r : ℤ) = (b : ℤ) % r := (Int.modEq_iff_dvd).2 hdiv
  have hb0 : (0 : ℤ) ≤ b := by positivity
  have hbr : (b : ℤ) < r := by exact_mod_cast hp.2.1
  have hb : (b : ℤ) % r = b := Int.emod_eq_of_lt hb0 hbr
  simp only [special]
  congr 1
  rw [hmod, hb]; simp

end E5

namespace E5

open Real Finset ArithmeticFunction

lemma r_div_totient (r : ℕ) (hr : 1 ≤ r) : (r : ℝ) / Nat.totient r ≤ √(2 * r) := by
  have hφ : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h := totient_lower r
  rw [div_le_iff₀ hφ]
  have : (r : ℝ) ^ 2 ≤ (√(2 * r) * Nat.totient r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
  exact (pow_le_pow_iff_left₀ hr'.le (by positivity) two_ne_zero).1 this

lemma special_shift (q0 : ℕ) (a : ℤ) (hq0 : 1 ≤ q0) (θ : ℝ) (L : ℕ) :
    VN (2 ^ L) (θ + pt (special q0 a)) = VN (2 ^ L) (θ - a / q0) := by
  have hq : (0 : ℤ) < q0 := by exact_mod_cast hq0
  have h0 : 0 ≤ (-a) % (q0 : ℤ) := Int.emod_nonneg _ hq.ne'
  have e : θ + pt (special q0 a) = (θ - a / q0) + ((-((-a) / (q0 : ℤ)) : ℤ) : ℝ) := by
    simp only [pt, special]
    rw [show ((((-a) % (q0 : ℤ)).toNat : ℕ) : ℝ) = (((-a) % (q0 : ℤ) : ℤ) : ℝ) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]]
    rw [Int.emod_def]
    have hq' : (q0 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  rw [e, VN_add_int]

/-- **Arc lemma for the model.** With `Q = 2^A`, `2Q ≤ Q′`, `1 ≤ q₀ ≤ Q′`, `(a, q₀) = 1`,
`|θ − a/q₀| ≤ 1/(q₀Q′)`: `S_Q(θ)` equals `[q₀ ≤ Q]·μ(q₀)/φ(q₀)·V(θ − a/q₀)` up to
`3·√(2Q)·q₀ + (8A+6)·4^A`. -/
theorem SQ_approx (L A Q' : ℕ) (hQ' : 2 * 2 ^ A ≤ Q') (θ : ℝ) (q0 : ℕ) (a : ℤ) (hq0 : 1 ≤ q0)
    (ha : Int.gcd a q0 = 1) (hβ : |θ - a / q0| ≤ 1 / ((q0 : ℝ) * Q')) :
    ‖SQ L (2 ^ A) θ - (if q0 ≤ 2 ^ A then ((moebius q0 : ℤ) : ℂ) / (Nat.totient q0 : ℂ) *
        VN (2 ^ L) (θ - a / q0) else 0)‖ ≤ 3 * √(2 * 2 ^ A) * q0 + (8 * A + 6) * 4 ^ A := by
  classical
  set Q := 2 ^ A with hQdef
  have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
  set P := Pairs Q
  set sp := special q0 a
  set T : (Σ _ : ℕ, ℕ) → ℂ := fun p => ((moebius p.1 : ℤ) : ℂ) / (Nat.totient p.1 : ℂ) * VN (2 ^ L) (θ + pt p)
  set P' := P.filter (fun p => p ≠ sp)
  have hsplit : SQ L Q θ - (if q0 ≤ Q then ((moebius q0 : ℤ) : ℂ) / (Nat.totient q0 : ℂ) *
      VN (2 ^ L) (θ - a / q0) else 0) = ∑ p ∈ P', T p := by
    rw [SQ_eq]
    have hT : ∀ p ∈ P, ((moebius p.1 : ℤ) : ℂ) / (Nat.totient p.1 : ℂ) * VN (2 ^ L) (θ + p.2 / p.1) = T p :=
      fun p _ => rfl
    rw [sum_congr rfl hT]
    split_ifs with hq
    · have hm : sp ∈ P := special_mem Q q0 a hq0 hq ha
      rw [← sum_filter_add_sum_filter_not P (fun p => p ≠ sp)]
      have : P.filter (fun p => ¬ p ≠ sp) = {sp} := by
        ext p; simp only [mem_filter, mem_singleton, not_not]
        constructor
        · rintro ⟨-, h⟩; exact h
        · rintro rfl; exact ⟨hm, rfl⟩
      rw [this, sum_singleton]
      have hsp : ((moebius sp.1 : ℤ) : ℂ) / (Nat.totient sp.1 : ℂ) * VN (2 ^ L) (θ + pt sp) =
          ((moebius q0 : ℤ) : ℂ) / (Nat.totient q0 : ℂ) * VN (2 ^ L) (θ - a / q0) := by
        simp only [sp]
        rw [special_shift q0 a hq0 θ L]
        simp [special]
      rw [hsp, add_sub_cancel_right]
    · rw [sub_zero]
      apply sum_congr _ (fun _ _ => rfl)
      ext p
      simp only [P', mem_filter]
      constructor
      · intro hp
        refine ⟨hp, ?_⟩
        rintro rfl
        simp only [P, sp, special, Pairs, mem_sigma, mem_Icc] at hp
        exact hq hp.1.2
      · exact fun h => h.1
  rw [hsplit]
  -- every non-special pair is at distance ≥ 1/(2 r q₀) from θ
  have hdist : ∀ p ∈ P', 1 / (2 * (p.1 : ℝ) * q0) ≤ cd (θ + pt p) := by
    intro p hp
    simp only [P', P, Pairs, mem_filter, mem_sigma, mem_Icc, mem_range] at hp
    have hff := far_from q0 a hq0 ha p ⟨hp.1.1.1, hp.1.2.1, hp.1.2.2⟩ hp.2
    have hsub := cd_sub_le (a / q0 + pt p) (θ - a / q0)
    rw [show (a : ℝ) / q0 + pt p + (θ - a / q0) = θ + pt p by ring] at hsub
    have hr : (1 : ℝ) ≤ p.1 := by exact_mod_cast hp.1.1.1
    have hq : (1 : ℝ) ≤ q0 := by exact_mod_cast hq0
    have hrQ : (p.1 : ℝ) ≤ Q := by exact_mod_cast hp.1.1.2
    have hQ'r : 2 * (p.1 : ℝ) ≤ Q' := by
      have : (2 * Q : ℝ) ≤ Q' := by exact_mod_cast hQ'
      linarith
    have h1 : 1 / ((q0 : ℝ) * Q') ≤ 1 / (2 * p.1 * q0) := by
      apply one_div_le_one_div_of_le (by positivity); nlinarith
    push_cast at hff
    have e : 1 / ((p.1 : ℝ) * q0) = 2 * (1 / (2 * p.1 * q0)) := by field_simp
    rw [e] at hff
    have : |θ - a / q0| ≤ 1 / (2 * p.1 * q0) := hβ.trans h1
    linarith
  have hT : ∀ p ∈ P', ‖T p‖ ≤ (1 / Nat.totient p.1) * (1 / (2 * cd (θ + pt p))) := by
    intro p hp
    have hr : 1 ≤ p.1 := by
      simp only [P', P, Pairs, mem_filter, mem_sigma, mem_Icc] at hp; exact hp.1.1.1
    have hcd : 0 < cd (θ + pt p) := lt_of_lt_of_le (by positivity) (hdist p hp)
    simp only [T]
    rw [norm_mul, norm_div, Complex.norm_natCast]
    apply mul_le_mul _ (norm_VN_le _ _ hcd) (norm_nonneg _) (by positivity)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Complex.norm_intCast]; exact moebius_abs_le _
  set δ : ℝ := 1 / (Q : ℝ) ^ 2
  have hδ : 0 < δ := by positivity
  have hsep := sep_pairs Q hQ1
  set X := P.image pt
  have hinj : Set.InjOn pt P' := (pt_injOn Q).mono (fun p hp => (mem_filter.1 hp).1)
  rw [← sum_filter_add_sum_filter_not P' (fun p => cd (θ + pt p) < δ)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- close pairs: at most 3, each ≤ √(2Q) q₀
    have hcount : ((P'.filter (fun p => cd (θ + pt p) < δ)).card : ℝ) ≤ 3 := by
      have hsub : (P'.filter (fun p => cd (θ + pt p) < δ)).image pt ⊆ X.filter (fun x => cd (θ + x) < δ) := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        simp only [mem_filter] at hp ⊢
        exact ⟨mem_image_of_mem _ (mem_filter.1 hp.1).1, hp.2⟩
      have h1 := card_le_card hsub
      rw [card_image_of_injOn (hinj.mono (fun p hp => (mem_filter.1 hp).1))] at h1
      have h2 := count_near X δ hδ hsep θ δ hδ
      have : 2 * δ / δ + 1 = 3 := by field_simp; norm_num
      rw [this] at h2
      calc ((P'.filter (fun p => cd (θ + pt p) < δ)).card : ℝ)
          ≤ ((X.filter (fun x => cd (θ + x) < δ)).card : ℝ) := by exact_mod_cast h1
        _ ≤ 3 := h2
    have heach : ∀ p ∈ P'.filter (fun p => cd (θ + pt p) < δ), ‖T p‖ ≤ √(2 * 2 ^ A) * q0 := by
      intro p hp
      have hp' := (mem_filter.1 hp).1
      have hr1 : 1 ≤ p.1 := by
        simp only [P', P, Pairs, mem_filter, mem_sigma, mem_Icc] at hp'; exact hp'.1.1.1
      have hrQ : p.1 ≤ Q := by
        simp only [P', P, Pairs, mem_filter, mem_sigma, mem_Icc] at hp'; exact hp'.1.1.2
      have hd := hdist p hp'
      have hr : (0 : ℝ) < p.1 := by exact_mod_cast (show 0 < p.1 by omega)
      have hq : (0 : ℝ) < q0 := by exact_mod_cast (show 0 < q0 by omega)
      have hφ : (0 : ℝ) < Nat.totient p.1 := by exact_mod_cast Nat.totient_pos.2 (by omega)
      have h2 : 1 / (2 * cd (θ + pt p)) ≤ p.1 * q0 := by
        rw [div_le_iff₀ (by linarith [lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * p.1 * q0)) hd])]
        rw [div_le_iff₀ (by positivity)] at hd
        nlinarith
      calc ‖T p‖ ≤ (1 / Nat.totient p.1) * (1 / (2 * cd (θ + pt p))) := hT p hp'
        _ ≤ (1 / Nat.totient p.1) * (p.1 * q0) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (p.1 / Nat.totient p.1) * q0 := by ring
        _ ≤ √(2 * p.1) * q0 := mul_le_mul_of_nonneg_right (r_div_totient p.1 hr1) hq.le
        _ ≤ √(2 * 2 ^ A) * q0 := by
            apply mul_le_mul_of_nonneg_right _ hq.le
            apply Real.sqrt_le_sqrt
            have : (p.1 : ℝ) ≤ 2 ^ A := by rw [hQdef] at hrQ; exact_mod_cast hrQ
            linarith
    calc ‖∑ p ∈ P'.filter (fun p => cd (θ + pt p) < δ), T p‖
        ≤ ∑ p ∈ P'.filter (fun p => cd (θ + pt p) < δ), ‖T p‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ P'.filter (fun p => cd (θ + pt p) < δ), √(2 * 2 ^ A) * (q0 : ℝ) := sum_le_sum heach
      _ = ((P'.filter (fun p => cd (θ + pt p) < δ)).card : ℝ) * (√(2 * 2 ^ A) * q0) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 3 * (√(2 * 2 ^ A) * q0) := mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := by ring
  · -- far pairs: shell sum
    have heach : ∀ p ∈ P'.filter (fun p => ¬ cd (θ + pt p) < δ), ‖T p‖ ≤ 1 / cd (θ + pt p) := by
      intro p hp
      have hp' := (mem_filter.1 hp).1
      have hr1 : 1 ≤ p.1 := by
        simp only [P', P, Pairs, mem_filter, mem_sigma, mem_Icc] at hp'; exact hp'.1.1.1
      have hcd : 0 < cd (θ + pt p) := lt_of_lt_of_le (by positivity) (hdist p hp')
      have hφ : (1 : ℝ) ≤ Nat.totient p.1 := by exact_mod_cast Nat.totient_pos.2 (by omega)
      calc ‖T p‖ ≤ (1 / Nat.totient p.1) * (1 / (2 * cd (θ + pt p))) := hT p hp'
        _ ≤ 1 * (1 / cd (θ + pt p)) := by
            apply mul_le_mul _ _ (by positivity) (by norm_num)
            · rw [div_le_one (by linarith)]; exact hφ
            · apply one_div_le_one_div_of_le hcd; linarith
        _ = _ := one_mul _
    have himg : ∑ p ∈ P'.filter (fun p => ¬ cd (θ + pt p) < δ), 1 / cd (θ + pt p) ≤
        ∑ x ∈ X.filter (fun x => δ ≤ cd (θ + x)), 1 / cd (θ + x) := by
      rw [← sum_image (f := fun x => 1 / cd (θ + x)) (hinj.mono (fun p hp => (mem_filter.1 hp).1))]
      apply sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        simp only [mem_filter, not_lt] at hp ⊢
        exact ⟨mem_image_of_mem _ (mem_filter.1 hp.1).1, hp.2⟩
      · intro x _ _; exact div_nonneg zero_le_one (cd_nonneg _)
    have hsh := shell_sum X δ hδ hsep θ (2 * A) (by
      have : (2 : ℝ) ^ (2 * A + 1) * δ = 2 := by
        simp only [δ, hQdef]; push_cast
        rw [← pow_mul, pow_succ, mul_comm A 2]; field_simp
      rw [this]; norm_num)
    have e : (4 * ((2 * A : ℕ) + 1 : ℝ) + 2) / δ = (8 * A + 6) * 4 ^ A := by
      simp only [δ, hQdef]; push_cast
      rw [show (4 : ℝ) ^ A = ((2 : ℝ) ^ A) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      field_simp; ring
    calc ‖∑ p ∈ P'.filter (fun p => ¬ cd (θ + pt p) < δ), T p‖
        ≤ ∑ p ∈ P'.filter (fun p => ¬ cd (θ + pt p) < δ), ‖T p‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ P'.filter (fun p => ¬ cd (θ + pt p) < δ), 1 / cd (θ + pt p) := sum_le_sum heach
      _ ≤ _ := himg
      _ ≤ _ := hsh
      _ = _ := by push_cast at e ⊢; exact e

end E5

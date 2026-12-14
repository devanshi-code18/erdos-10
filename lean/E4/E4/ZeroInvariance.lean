import Mathlib

/-!
# Theorem 10.32 (`thm:barriers-zeros`): zero invariance under sparse deletion

A twist datum (Dirichlet character, unitary Hecke character of degree `[K:ℚ] ≤ d`, Artin
representation of dimension `≤ d`) enters the proof only through its local Euler factors
`e_p(s) = ∏_{i < r_p} (1 - α_{p,i} p^{-f_{p,i} s})`, `r_p ≤ d`, `|α_{p,i}| ≤ 1`, `f_{p,i} ≥ 1`.
`LocalData d` records exactly these data; the theorem is proved for all of them, with constants
depending only on `σ₀`, `D` and `d`.

* `ED τ D s = exp (Σ_{p ∈ D} Σ_i log(1 - α p^{-f s}))` `= ∏_{p ∈ D} e_p(s)` (`ED_eq_tprod`).
* `zero_invariance`: if `#(D ∩ [0, N]) ≤ A N^β` (`0 ≤ β < 1`), then `E_D` is holomorphic and
  zero-free on `Re s > β`, `c₀ ≤ |E_D| ≤ C₀` and `|E_D'/E_D| ≤ C₀` on `Re s ≥ σ₀ > β`, and
  `L_Q = L · E_D` on `Re s > 1` for `Q = primes \ D`; for any meromorphic continuation `L̂` of `L`
  to `Re s > β`, `L̂ E_D` has the same orders as `L̂` there, `c₀|L̂| ≤ |L̂ E_D| ≤ C₀|L̂|`, and the
  log-derivatives differ by at most `C₀`.
-/

namespace E4

open Complex Finset Filter Topology Metric

noncomputable section

/-- local Euler data of degree `≤ d` -/
structure LocalData (d : ℕ) where
  r : ℕ → ℕ
  α : ℕ → ℕ → ℂ
  f : ℕ → ℕ → ℕ
  hr : ∀ p, r p ≤ d
  hα : ∀ p i, ‖α p i‖ ≤ 1
  hf : ∀ p i, 1 ≤ f p i

namespace LocalData

variable {d : ℕ} (τ : LocalData d)

/-- `z_{p,i}(s) = α_{p,i} p^{-f_{p,i} s}` -/
def z (p i : ℕ) (s : ℂ) : ℂ := τ.α p i * (p : ℂ) ^ (-((τ.f p i : ℂ) * s))

/-- the reciprocal Euler factor `e_p(s) = ∏_i (1 - z_{p,i}(s))` -/
def e (p : ℕ) (s : ℂ) : ℂ := ∏ i ∈ range (τ.r p), (1 - τ.z p i s)

/-- `g_p(s) = Σ_i log(1 - z_{p,i}(s))` -/
def g (p : ℕ) (s : ℂ) : ℂ := ∑ i ∈ range (τ.r p), Complex.log (1 - τ.z p i s)

/-- `G_D(s) = Σ_{p ∈ D} g_p(s)` -/
def G (D : Set ℕ) (s : ℂ) : ℂ := ∑' p : D, τ.g p s

/-- `E_D(s) = exp G_D(s)` -/
def ED (D : Set ℕ) (s : ℂ) : ℂ := Complex.exp (τ.G D s)

/-- the restricted Euler product `L_Q(s) = ∏_{p ∈ Q} e_p(s)⁻¹` -/
def LQ (Q : Set ℕ) (s : ℂ) : ℂ := ∏' p : Q, (τ.e p s)⁻¹

lemma norm_z_le (p i : ℕ) (hp : 2 ≤ p) (s : ℂ) (hs : 0 ≤ s.re) :
    ‖τ.z p i s‖ ≤ (p : ℝ) ^ (-s.re) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  unfold z
  rw [norm_mul]
  have h1 : ‖(p : ℂ) ^ (-((τ.f p i : ℂ) * s))‖ = (p : ℝ) ^ (-((τ.f p i : ℝ) * s.re)) := by
    rw [show ((p : ℂ)) = ((p : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
    simp
  rw [h1]
  have hf1 : (1 : ℝ) ≤ τ.f p i := by exact_mod_cast τ.hf p i
  have h2 : (p : ℝ) ^ (-((τ.f p i : ℝ) * s.re)) ≤ (p : ℝ) ^ (-s.re) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p))
    nlinarith
  calc ‖τ.α p i‖ * (p : ℝ) ^ (-((τ.f p i : ℝ) * s.re)) ≤ 1 * (p : ℝ) ^ (-s.re) :=
        mul_le_mul (τ.hα p i) h2 (by positivity) zero_le_one
    _ = _ := one_mul _

/-- `|log(1 - z)| ≤ K |z|` for `|z| ≤ ρ < 1`, `K = 1 + 1/(2(1-ρ))` -/
lemma norm_log_one_sub_le (z : ℂ) (ρ : ℝ) (hρ : ρ < 1) (hz : ‖z‖ ≤ ρ) :
    ‖Complex.log (1 - z)‖ ≤ (1 + 1 / (2 * (1 - ρ))) * ‖z‖ := by
  have hz1 : ‖-z‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_one_add_le hz1
  rw [norm_neg, ← sub_eq_add_neg] at h
  refine h.trans ?_
  have h0 : 0 ≤ ‖z‖ := norm_nonneg _
  have h1 : 0 < 1 - ‖z‖ := by linarith
  have h2 : (1 - ‖z‖)⁻¹ ≤ (1 - ρ)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have h3 : ‖z‖ ≤ 1 := by linarith
  calc ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 + ‖z‖ ≤ ‖z‖ * (1 - ρ)⁻¹ / 2 + ‖z‖ := by
        have : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ ≤ ‖z‖ * (1 - ρ)⁻¹ := by
          calc ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ = ‖z‖ * (‖z‖ * (1 - ‖z‖)⁻¹) := by ring
            _ ≤ ‖z‖ * (1 * (1 - ρ)⁻¹) := by gcongr
            _ = ‖z‖ * (1 - ρ)⁻¹ := by ring
        linarith
    _ = (1 + 1 / (2 * (1 - ρ))) * ‖z‖ := by field_simp; ring

/-- the constant `K(σ) = 1 + 1/(2(1 - 2^{-σ}))` -/
def Kσ (σ : ℝ) : ℝ := 1 + 1 / (2 * (1 - (2 : ℝ) ^ (-σ)))

lemma two_rpow_neg_lt_one (σ : ℝ) (hσ : 0 < σ) : (2 : ℝ) ^ (-σ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

/-- `|g_p(s)| ≤ d K(σ) p^{-σ}` for `Re s ≥ σ > 0` -/
lemma norm_g_le (p : ℕ) (hp : 2 ≤ p) (σ : ℝ) (hσ : 0 < σ) (s : ℂ) (hs : σ ≤ s.re) :
    ‖τ.g p s‖ ≤ d * Kσ σ * (p : ℝ) ^ (-σ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hzσ : ∀ i, ‖τ.z p i s‖ ≤ (p : ℝ) ^ (-σ) := fun i =>
    (τ.norm_z_le p i hp s (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith))
  have hpσ : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp) (by linarith)
  have hK : 0 ≤ Kσ σ := by
    unfold Kσ; have := two_rpow_neg_lt_one σ hσ
    have : 0 < 1 - (2 : ℝ) ^ (-σ) := by linarith
    positivity
  unfold g
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range (τ.r p), ‖Complex.log (1 - τ.z p i s)‖
      ≤ ∑ i ∈ range (τ.r p), Kσ σ * (p : ℝ) ^ (-σ) := by
        apply Finset.sum_le_sum; intro i _
        refine (norm_log_one_sub_le _ _ (two_rpow_neg_lt_one σ hσ)
          ((hzσ i).trans hpσ)).trans ?_
        unfold Kσ; gcongr; exact hzσ i
    _ = (τ.r p) * (Kσ σ * (p : ℝ) ^ (-σ)) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
    _ ≤ d * (Kσ σ * (p : ℝ) ^ (-σ)) := by
        gcongr; exact_mod_cast τ.hr p
    _ = d * Kσ σ * (p : ℝ) ^ (-σ) := by ring

end LocalData

open Classical in
/-- `#(D ∩ [0, N]) ≤ A N^β` for all `N ≥ 1` -/
def SparseCount (D : Set ℕ) (A β : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → (((range (N + 1)).filter (· ∈ D)).card : ℝ) ≤ A * (N : ℝ) ^ β

open Classical in
/-- sparse sets of primes: `Σ_{p ∈ D} p^{-σ} < ∞` for `σ > β` (dyadic blocks) -/
lemma summable_sparse (D : Set ℕ) (hD : ∀ p ∈ D, 2 ≤ p) (A β : ℝ) (hA : SparseCount D A β)
    (hβ : 0 ≤ β) (σ : ℝ) (hσ : β < σ) : Summable (fun p : D => ((p : ℕ) : ℝ) ^ (-σ)) := by
  have hA0 : 0 ≤ A := by
    have := hA 1 le_rfl; simp at this
    exact le_trans (by positivity) this
  set r : ℝ := (2 : ℝ) ^ (β - σ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine summable_of_sum_le (c := A * (2 : ℝ) ^ β * (1 - r)⁻¹) (fun p => by positivity) ?_
  intro u
  set F : Finset ℕ := u.map ⟨Subtype.val, Subtype.val_injective⟩
  have hFD : ∀ n ∈ F, n ∈ D := by
    intro n hn; simp only [F, Finset.mem_map, Function.Embedding.coeFn_mk] at hn
    obtain ⟨p, _, rfl⟩ := hn; exact p.2
  have e1 : ∑ p ∈ u, ((p : ℕ) : ℝ) ^ (-σ) = ∑ n ∈ F, (n : ℝ) ^ (-σ) := by
    simp [F, Finset.sum_map]
  rw [e1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.log 2) (t := F.image (Nat.log 2))
    (fun n hn => Finset.mem_image_of_mem _ hn)]
  have hblock : ∀ k ∈ F.image (Nat.log 2),
      ∑ n ∈ F.filter (fun n => Nat.log 2 n = k), (n : ℝ) ^ (-σ) ≤ A * (2 : ℝ) ^ β * r ^ k := by
    intro k _
    have hterm : ∀ n ∈ F.filter (fun n => Nat.log 2 n = k), (n : ℝ) ^ (-σ) ≤ ((2 : ℝ) ^ k) ^ (-σ) := by
      intro n hn
      simp only [Finset.mem_filter] at hn
      have hn2 := hD n (hFD n hn.1)
      have h1 : 2 ^ k ≤ n := by rw [← hn.2]; exact Nat.pow_log_le_self 2 (by omega)
      apply Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast h1)
      linarith
    have hcard : (((F.filter (fun n => Nat.log 2 n = k)).card : ℕ) : ℝ) ≤ A * ((2 : ℝ) ^ (k + 1)) ^ β := by
      have hsub : F.filter (fun n => Nat.log 2 n = k) ⊆ (range (2 ^ (k + 1) + 1)).filter (· ∈ D) := by
        intro n hn
        simp only [Finset.mem_filter] at hn
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hFD n hn.1⟩
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
        rw [hn.2] at this; omega
      have h2 := hA (2 ^ (k + 1)) (Nat.one_le_two_pow)
      calc (((F.filter (fun n => Nat.log 2 n = k)).card : ℕ) : ℝ)
          ≤ (((range (2 ^ (k + 1) + 1)).filter (· ∈ D)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ A * ((2 ^ (k + 1) : ℕ) : ℝ) ^ β := h2
        _ = A * ((2 : ℝ) ^ (k + 1)) ^ β := by push_cast; rfl
    calc ∑ n ∈ F.filter (fun n => Nat.log 2 n = k), (n : ℝ) ^ (-σ)
        ≤ ∑ n ∈ F.filter (fun n => Nat.log 2 n = k), ((2 : ℝ) ^ k) ^ (-σ) := Finset.sum_le_sum hterm
      _ = (F.filter (fun n => Nat.log 2 n = k)).card * ((2 : ℝ) ^ k) ^ (-σ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ A * ((2 : ℝ) ^ (k + 1)) ^ β * ((2 : ℝ) ^ k) ^ (-σ) := by gcongr
      _ = A * (2 : ℝ) ^ β * r ^ k := by
          have h1 : ((2 : ℝ) ^ (k + 1)) ^ β = (2 : ℝ) ^ (((k : ℝ) + 1) * β) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
          have h2 : ((2 : ℝ) ^ k) ^ (-σ) = (2 : ℝ) ^ ((k : ℝ) * (-σ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have h3 : r ^ k = (2 : ℝ) ^ ((β - σ) * (k : ℝ)) := by
            simp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          rw [h1, h2, h3, mul_assoc, ← Real.rpow_add (by norm_num), mul_assoc,
            ← Real.rpow_add (by norm_num)]
          congr 2; ring
  calc ∑ k ∈ F.image (Nat.log 2), ∑ n ∈ F.filter (fun n => Nat.log 2 n = k), (n : ℝ) ^ (-σ)
      ≤ ∑ k ∈ F.image (Nat.log 2), A * (2 : ℝ) ^ β * r ^ k := Finset.sum_le_sum hblock
    _ = A * (2 : ℝ) ^ β * ∑ k ∈ F.image (Nat.log 2), r ^ k := by rw [Finset.mul_sum]
    _ ≤ A * (2 : ℝ) ^ β * ∑' k : ℕ, r ^ k := by
        gcongr
        exact Summable.sum_le_tsum _ (fun k _ => by positivity) (summable_geometric_of_lt_one hr0 hr1)
    _ = A * (2 : ℝ) ^ β * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hr1]

namespace LocalData

variable {d : ℕ} (τ : LocalData d)

lemma differentiableAt_g (p : ℕ) (hp : 2 ≤ p) (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (τ.g p) s := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  unfold g
  have : (fun s => ∑ i ∈ range (τ.r p), Complex.log (1 - τ.z p i s)) =
      ∑ i ∈ range (τ.r p), (fun s => Complex.log (1 - τ.z p i s)) := by
    funext s; simp
  rw [this]
  apply DifferentiableAt.sum
  intro i _
  have hz : ‖τ.z p i s‖ < 1 := by
    refine (τ.norm_z_le p i hp s hs.le).trans_lt ?_
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < p)) (by linarith)
  apply DifferentiableAt.clog
  · unfold z
    apply DifferentiableAt.const_sub
    apply DifferentiableAt.const_mul
    exact (DifferentiableAt.const_cpow ((differentiableAt_id.const_mul _).neg) (Or.inl hp0))
  · rw [Complex.mem_slitPlane_iff]; left
    have := Complex.abs_re_le_norm (τ.z p i s)
    simp only [sub_re, one_re]; linarith [le_abs_self (τ.z p i s).re]

/-- `M_D(σ) = d K(σ) Σ_{p ∈ D} p^{-σ}` -/
def MD (D : Set ℕ) (σ : ℝ) : ℝ := d * Kσ σ * ∑' p : D, ((p : ℕ) : ℝ) ^ (-σ)

lemma norm_G_le (D : Set ℕ) (hD : ∀ p ∈ D, 2 ≤ p) (A β : ℝ) (hA : SparseCount D A β)
    (hβ : 0 ≤ β) (σ : ℝ) (hσ : β < σ) (s : ℂ) (hs : σ ≤ s.re) :
    Summable (fun p : D => τ.g p s) ∧ ‖τ.G D s‖ ≤ MD (d := d) D σ := by
  have hσ0 : 0 < σ := by linarith
  have hsum := summable_sparse D hD A β hA hβ σ hσ
  have hb : ∀ p : D, ‖τ.g p s‖ ≤ d * Kσ σ * ((p : ℕ) : ℝ) ^ (-σ) := fun p =>
    τ.norm_g_le p (hD p p.2) σ hσ0 s hs
  have hsum' : Summable (fun p : D => (d : ℝ) * Kσ σ * ((p : ℕ) : ℝ) ^ (-σ)) := hsum.mul_left _
  have hgs : Summable (fun p : D => τ.g p s) := Summable.of_norm_bounded hsum' hb
  refine ⟨hgs, ?_⟩
  unfold G MD
  calc ‖∑' p : D, τ.g p s‖ ≤ ∑' p : D, (d : ℝ) * Kσ σ * ((p : ℕ) : ℝ) ^ (-σ) :=
        tsum_of_norm_bounded hsum'.hasSum hb
    _ = _ := by rw [tsum_mul_left]

lemma differentiableOn_G (D : Set ℕ) (hD : ∀ p ∈ D, 2 ≤ p) (A β : ℝ) (hA : SparseCount D A β)
    (hβ : 0 ≤ β) : DifferentiableOn ℂ (τ.G D) {s : ℂ | β < s.re} := by
  intro s hs
  simp only [Set.mem_ofPred_eq] at hs
  set σ := (β + s.re) / 2
  have hσ : β < σ := by simp only [σ]; linarith
  have hσs : σ < s.re := by simp only [σ]; linarith
  have hσ0 : 0 < σ := by linarith
  have hU : IsOpen {w : ℂ | σ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (fun w => ∑' p : D, τ.g p w) {w : ℂ | σ < w.re} := by
    apply differentiableOn_tsum_of_summable_norm (u := fun p : D => (d : ℝ) * Kσ σ * ((p : ℕ) : ℝ) ^ (-σ))
      ((summable_sparse D hD A β hA hβ σ hσ).mul_left _)
    · intro p w hw
      exact (τ.differentiableAt_g p (hD p p.2) w (by simp at hw; linarith)).differentiableWithinAt
    · exact hU
    · intro p w hw
      exact τ.norm_g_le p (hD p p.2) σ hσ0 w (by simp at hw; linarith)
  exact (hdiff.differentiableAt (hU.mem_nhds (by simpa using hσs))).differentiableWithinAt

end LocalData

namespace LocalData

variable {d : ℕ} (τ : LocalData d)

lemma exp_g (p : ℕ) (hp : 2 ≤ p) (s : ℂ) (hs : 0 < s.re) : Complex.exp (τ.g p s) = τ.e p s := by
  unfold g e
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  apply Complex.exp_log
  intro h
  have hz : ‖τ.z p i s‖ < 1 := by
    refine (τ.norm_z_le p i hp s hs.le).trans_lt ?_
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < p)) (by linarith)
  rw [sub_eq_zero] at h; rw [← h] at hz; simp at hz

lemma ED_ne_zero (D : Set ℕ) (s : ℂ) : τ.ED D s ≠ 0 := Complex.exp_ne_zero _

lemma differentiableOn_ED (D : Set ℕ) (hD : ∀ p ∈ D, 2 ≤ p) (A β : ℝ) (hA : SparseCount D A β)
    (hβ : 0 ≤ β) : DifferentiableOn ℂ (τ.ED D) {s : ℂ | β < s.re} :=
  (τ.differentiableOn_G D hD A β hA hβ).cexp

/-- `ED = ∏_{p ∈ D} e_p` on `Re s > β` -/
lemma ED_eq_tprod (D : Set ℕ) (hD : ∀ p ∈ D, 2 ≤ p) (A β : ℝ) (hA : SparseCount D A β)
    (hβ : 0 ≤ β) (s : ℂ) (hs : β < s.re) : τ.ED D s = ∏' p : D, τ.e p s := by
  have hsum := (τ.norm_G_le D hD A β hA hβ s.re hs s le_rfl).1
  have := hsum.hasSum.cexp
  unfold ED G
  rw [this.tprod_eq.symm]
  apply tprod_congr; intro p
  exact τ.exp_g p (hD p p.2) s (by linarith)

lemma logDeriv_ED (D : Set ℕ) (hD : ∀ p ∈ D, 2 ≤ p) (A β : ℝ) (hA : SparseCount D A β)
    (hβ : 0 ≤ β) (s : ℂ) (hs : β < s.re) : logDeriv (τ.ED D) s = deriv (τ.G D) s := by
  have hU : IsOpen {w : ℂ | β < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG := ((τ.differentiableOn_G D hD A β hA hβ).differentiableAt (hU.mem_nhds hs))
  unfold ED
  rw [logDeriv_apply, (hG.hasDerivAt.cexp).deriv]
  field_simp [Complex.exp_ne_zero]

/-- the bounds on `Re s ≥ σ₀`, uniform in the local data of degree `≤ d` -/
theorem ED_bounds (D : Set ℕ) (hD : ∀ p ∈ D, 2 ≤ p) (A β : ℝ) (hA : SparseCount D A β)
    (hβ : 0 ≤ β) (σ0 : ℝ) (hσ0 : β < σ0) :
    ∃ c0 C0 : ℝ, 0 < c0 ∧ c0 ≤ C0 ∧ ∀ τ' : LocalData d, ∀ s : ℂ, σ0 ≤ s.re →
      c0 ≤ ‖τ'.ED D s‖ ∧ ‖τ'.ED D s‖ ≤ C0 ∧ ‖logDeriv (τ'.ED D) s‖ ≤ C0 := by
  set σ1 := (β + σ0) / 2 with hσ1
  set R := (σ0 - β) / 2 with hR
  have hσ1β : β < σ1 := by rw [hσ1]; linarith
  have hR0 : 0 < R := by rw [hR]; linarith
  set M0 := MD (d := d) D σ0
  set M1 := MD (d := d) D σ1
  have hM0 : 0 ≤ M0 := by
    have hσ00 : 0 < σ0 := by linarith
    have hK : 0 ≤ Kσ σ0 := by
      unfold Kσ; have := two_rpow_neg_lt_one σ0 hσ00
      have : 0 < 1 - (2 : ℝ) ^ (-σ0) := by linarith
      positivity
    have : 0 ≤ ∑' p : D, ((p : ℕ) : ℝ) ^ (-σ0) := tsum_nonneg (fun p => by positivity)
    simp only [M0, MD]; positivity
  refine ⟨Real.exp (-M0), max (Real.exp M0) (M1 / R), Real.exp_pos _, ?_, ?_⟩
  · exact le_trans (Real.exp_le_exp.2 (by linarith)) (le_max_left _ _)
  intro τ' s hs
  have hG0 := (τ'.norm_G_le D hD A β hA hβ σ0 hσ0 s hs).2
  have hre : |(τ'.G D s).re| ≤ M0 := (Complex.abs_re_le_norm _).trans hG0
  refine ⟨?_, ?_, ?_⟩
  · unfold ED; rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 (by linarith [neg_abs_le (τ'.G D s).re])
  · unfold ED; rw [Complex.norm_exp]
    exact le_trans (Real.exp_le_exp.2 (by linarith [le_abs_self (τ'.G D s).re])) (le_max_left _ _)
  · rw [τ'.logDeriv_ED D hD A β hA hβ s (by linarith)]
    refine le_trans ?_ (le_max_right _ _)
    -- Cauchy estimate on the disk of radius `R`
    have hsub : Metric.closedBall s R ⊆ {w : ℂ | (β + σ1) / 2 < w.re} := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have := Complex.abs_re_le_norm (w - s)
      simp only [sub_re] at this
      simp only [Set.mem_ofPred_eq]
      have : s.re - R ≤ w.re := by linarith [neg_abs_le (w.re - s.re)]
      rw [hR] at this; linarith
    have hdiff : DifferentiableOn ℂ (τ'.G D) {w : ℂ | (β + σ1) / 2 < w.re} :=
      (τ'.differentiableOn_G D hD A β hA hβ).mono (fun w hw => by
        simp only [Set.mem_ofPred_eq] at hw ⊢; linarith)
    have hdc : DiffContOnCl ℂ (τ'.G D) (Metric.ball s R) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball s hR0.ne']
      exact hdiff.mono hsub
    apply norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hdc
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have := Complex.abs_re_le_norm (w - s)
    simp only [sub_re] at this
    have hwre : σ1 ≤ w.re := by
      have : s.re - R ≤ w.re := by linarith [neg_abs_le (w.re - s.re)]
      rw [hR] at this; rw [hσ1]; linarith
    exact (τ'.norm_G_le D hD A β hA hβ σ1 hσ1β w hwre).2

end LocalData

namespace LocalData

variable {d : ℕ} (τ : LocalData d)

/-- on `Re s > 1` the logs are summable over any set of primes, and `L_Q = exp(-Σ_{p ∈ Q} g_p)` -/
lemma LQ_eq_exp (Q : Set ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun p : Q => τ.g p s) ∧ τ.LQ Q s = Complex.exp (-∑' p : Q, τ.g p s) := by
  have hs0 : 0 < s.re := by linarith
  have hnat : Summable (fun n : ℕ => (d : ℝ) * Kσ s.re * (n : ℝ) ^ (-s.re)) :=
    (Real.summable_nat_rpow.2 (by linarith)).mul_left _
  have hb : ∀ p : Q, ‖τ.g p s‖ ≤ (d : ℝ) * Kσ s.re * ((p : ℕ) : ℝ) ^ (-s.re) := fun p =>
    τ.norm_g_le p (hQ p p.2) s.re hs0 s le_rfl
  have hsum : Summable (fun p : Q => τ.g p s) :=
    Summable.of_norm_bounded (hnat.comp_injective Subtype.val_injective) hb
  refine ⟨hsum, ?_⟩
  have h := hsum.hasSum.neg.cexp
  unfold LQ
  rw [← h.tprod_eq]
  apply tprod_congr; intro p
  simp only [Function.comp, Complex.exp_neg, τ.exp_g p (hQ p p.2) s hs0]

/-- **the Euler-product identity** `L_Q = L · E_D` on `Re s > 1`, `Q = primes \ D` -/
theorem LQ_eq_mul_ED (D : Set ℕ) (hDP : D ⊆ {p | p.Prime}) (s : ℂ) (hs : 1 < s.re) :
    τ.LQ ({p | p.Prime} \ D) s = τ.LQ {p | p.Prime} s * τ.ED D s := by
  set P : Set ℕ := {p | p.Prime}
  have h2P : ∀ p ∈ P, 2 ≤ p := fun p hp => Nat.Prime.two_le hp
  have h2Q : ∀ p ∈ P \ D, 2 ≤ p := fun p hp => h2P p hp.1
  have h2D : ∀ p ∈ D, 2 ≤ p := fun p hp => h2P p (hDP hp)
  obtain ⟨hsP, hP⟩ := τ.LQ_eq_exp P h2P s hs
  obtain ⟨hsQ, hQ⟩ := τ.LQ_eq_exp (P \ D) h2Q s hs
  obtain ⟨hsD, -⟩ := τ.LQ_eq_exp D h2D s hs
  set f : ℕ → ℂ := fun n => τ.g n s
  have hsplit : ∑' p : P, τ.g p s = ∑' p : (P \ D : Set ℕ), τ.g p s + ∑' p : D, τ.g p s := by
    rw [tsum_subtype P f, tsum_subtype (P \ D) f, tsum_subtype D f]
    have hind : P.indicator f = (P \ D).indicator f + D.indicator f := by
      ext n
      simp only [Pi.add_apply, Set.indicator_apply]
      by_cases h1 : n ∈ D
      · simp [h1, hDP h1]
      · by_cases h2 : n ∈ P <;> simp [h1, h2]
    rw [hind]
    have h1 : Summable ((P \ D).indicator f) :=
      (summable_subtype_iff_indicator (f := f) (s := P \ D)).1 hsQ
    have h2 : Summable (D.indicator f) :=
      (summable_subtype_iff_indicator (f := f) (s := D)).1 hsD
    exact (h1.hasSum.add h2.hasSum).tsum_eq
  rw [hQ, hP]
  unfold ED G
  rw [hsplit, ← Complex.exp_add]
  congr 1; ring

end LocalData

namespace LocalData

variable {d : ℕ}

lemma analyticAt_ED (τ : LocalData d) (D : Set ℕ) (hD : ∀ p ∈ D, 2 ≤ p) (A β : ℝ)
    (hA : SparseCount D A β) (hβ : 0 ≤ β) (s : ℂ) (hs : β < s.re) : AnalyticAt ℂ (τ.ED D) s := by
  have hU : IsOpen {w : ℂ | β < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (τ.differentiableOn_ED D hD A β hA hβ).analyticAt (hU.mem_nhds hs)

/-- **Theorem 10.32 (`thm:barriers-zeros`), zero invariance.** Let `D` be a set of primes with
`#(D ∩ [0,N]) ≤ A N^β`, `0 ≤ β < 1`, and `Q = primes \ D`. For local data `τ` of degree `≤ d`:
* (i) `L_Q = L · E_D` on `Re s > 1`;
* (ii) `E_D` is holomorphic and zero-free on `Re s > β`;
* (iii) for `σ₀ > β` there are `0 < c₀ ≤ C₀`, depending only on `σ₀`, `D`, `d` (not on `τ`), with
  `c₀ ≤ |E_D| ≤ C₀` and `|E_D'/E_D| ≤ C₀` on `Re s ≥ σ₀`;
* (iv) for any meromorphic continuation `L̂` of `L` to `Re s > β`, the continuation `L̂ E_D` of
  `L_Q` has the same meromorphic order as `L̂` at every point of `Re s > β`,
  `c₀|L̂| ≤ |L̂ E_D| ≤ C₀|L̂|`, and `|(L̂E_D)'/(L̂E_D) - L̂'/L̂| ≤ C₀` where `L̂` is analytic and
  nonzero. -/
theorem zero_invariance (D : Set ℕ) (hDP : D ⊆ {p | p.Prime}) (A β : ℝ) (hA : SparseCount D A β)
    (hβ : 0 ≤ β) :
    (∀ τ : LocalData d, ∀ s : ℂ, 1 < s.re →
      τ.LQ ({p | p.Prime} \ D) s = τ.LQ {p | p.Prime} s * τ.ED D s) ∧
    (∀ τ : LocalData d, DifferentiableOn ℂ (τ.ED D) {s : ℂ | β < s.re} ∧ ∀ s, τ.ED D s ≠ 0) ∧
    (∀ σ0 : ℝ, β < σ0 → ∃ c0 C0 : ℝ, 0 < c0 ∧ c0 ≤ C0 ∧ ∀ τ : LocalData d, ∀ s : ℂ, σ0 ≤ s.re →
      c0 ≤ ‖τ.ED D s‖ ∧ ‖τ.ED D s‖ ≤ C0 ∧ ‖logDeriv (τ.ED D) s‖ ≤ C0) ∧
    (∀ τ : LocalData d, ∀ Lhat : ℂ → ℂ, MeromorphicOn Lhat {s : ℂ | β < s.re} →
      (∀ s : ℂ, 1 < s.re → Lhat s = τ.LQ {p | p.Prime} s) →
      (∀ s : ℂ, 1 < s.re → Lhat s * τ.ED D s = τ.LQ ({p | p.Prime} \ D) s) ∧
      (∀ s : ℂ, β < s.re →
        meromorphicOrderAt (fun w => Lhat w * τ.ED D w) s = meromorphicOrderAt Lhat s) ∧
      (∀ σ0 : ℝ, β < σ0 → ∃ c0 C0 : ℝ, 0 < c0 ∧ c0 ≤ C0 ∧ ∀ s : ℂ, σ0 ≤ s.re →
        c0 * ‖Lhat s‖ ≤ ‖Lhat s * τ.ED D s‖ ∧ ‖Lhat s * τ.ED D s‖ ≤ C0 * ‖Lhat s‖ ∧
        (DifferentiableAt ℂ Lhat s → Lhat s ≠ 0 →
          ‖logDeriv (fun w => Lhat w * τ.ED D w) s - logDeriv Lhat s‖ ≤ C0))) := by
  have hD : ∀ p ∈ D, 2 ≤ p := fun p hp => Nat.Prime.two_le (hDP hp)
  refine ⟨fun τ s hs => τ.LQ_eq_mul_ED D hDP s hs,
    fun τ => ⟨τ.differentiableOn_ED D hD A β hA hβ, τ.ED_ne_zero D⟩,
    fun σ0 hσ0 => ED_bounds D hD A β hA hβ σ0 hσ0, ?_⟩
  intro τ Lhat hmero hL
  refine ⟨fun s hs => by rw [hL s hs, ← τ.LQ_eq_mul_ED D hDP s hs], ?_, ?_⟩
  · intro s hs
    have han := τ.analyticAt_ED D hD A β hA hβ s hs
    rw [show (fun w => Lhat w * τ.ED D w) = Lhat * τ.ED D from rfl,
      meromorphicOrderAt_mul (hmero s hs) han.meromorphicAt, han.meromorphicOrderAt_eq,
      han.analyticOrderAt_eq_zero.2 (τ.ED_ne_zero D s)]
    simp
  · intro σ0 hσ0
    obtain ⟨c0, C0, hc0, hcC, hb⟩ := ED_bounds (d := d) D hD A β hA hβ σ0 hσ0
    refine ⟨c0, C0, hc0, hcC, fun s hs => ?_⟩
    obtain ⟨b1, b2, b3⟩ := hb τ s hs
    rw [norm_mul (Lhat s) (τ.ED D s)]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_comm c0]; exact mul_le_mul_of_nonneg_left b1 (norm_nonneg (Lhat s))
    · rw [mul_comm C0]; exact mul_le_mul_of_nonneg_left b2 (norm_nonneg (Lhat s))
    · intro hdiff hne
      have hsβ : β < s.re := by linarith
      rw [show (fun w => Lhat w * τ.ED D w) = Lhat * τ.ED D from rfl, logDeriv_mul s hne (τ.ED_ne_zero D s) hdiff
        (τ.analyticAt_ED D hD A β hA hβ s hsβ).differentiableAt]
      simpa using b3

end LocalData

/-- the local data of a Dirichlet character (degree `1`) -/
def dirichletData {N : ℕ} (χ : DirichletCharacter ℂ N) : LocalData 1 where
  r := fun _ => 1
  α := fun p _ => χ p
  f := fun _ _ => 1
  hr := fun _ => le_rfl
  hα := fun p _ => DirichletCharacter.norm_le_one χ p
  hf := fun _ _ => le_rfl

lemma dirichletData_e {N : ℕ} (χ : DirichletCharacter ℂ N) (p : ℕ) (s : ℂ) :
    (dirichletData χ).e p s = 1 - χ p * (p : ℂ) ^ (-s) := by
  simp [LocalData.e, LocalData.z, dirichletData]

/-- for a Dirichlet character the abstract Euler product is Mathlib's `L(s, χ)` -/
lemma dirichletData_L {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) (hs : 1 < s.re) :
    (dirichletData χ).LQ {p | p.Prime} s = DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.LSeries_eulerProduct_tprod χ hs]
  unfold LocalData.LQ
  simp only [dirichletData_e]
  exact (Equiv.tprod_eq (Equiv.subtypeEquivRight (fun _ => Iff.rfl) :
    ({p | p.Prime} : Set ℕ) ≃ Nat.Primes) (fun p : Nat.Primes => (1 - χ p * (p : ℂ) ^ (-s))⁻¹))

/-- **Theorem 10.32 for Dirichlet characters** (`χ ≠ 1`): the continuation
`L(s,χ) E_D(s)` of `L_Q(s,χ) = ∏_{p ∈ Q} (1 - χ(p)p^{-s})⁻¹` has, at every point of `Re s > β`,
the same order as `L(s,χ)`. -/
theorem zero_invariance_dirichlet {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (D : Set ℕ) (hDP : D ⊆ {p | p.Prime}) (A β : ℝ) (hA : SparseCount D A β) (hβ : 0 ≤ β) :
    (∀ s : ℂ, 1 < s.re → DirichletCharacter.LFunction χ s * (dirichletData χ).ED D s =
      ∏' p : ({p | p.Prime} \ D : Set ℕ), (1 - χ p * (p : ℂ) ^ (-s))⁻¹) ∧
    (∀ s : ℂ, β < s.re →
      meromorphicOrderAt (fun w => DirichletCharacter.LFunction χ w * (dirichletData χ).ED D w) s =
        meromorphicOrderAt (DirichletCharacter.LFunction χ) s) := by
  obtain ⟨-, -, -, h4⟩ := LocalData.zero_invariance (d := 1) D hDP A β hA hβ
  have hmero : MeromorphicOn (DirichletCharacter.LFunction χ) {s : ℂ | β < s.re} := fun s _ =>
    ((DirichletCharacter.differentiable_LFunction hχ).analyticAt s).meromorphicAt
  obtain ⟨h1, h2, -⟩ := h4 (dirichletData χ) (DirichletCharacter.LFunction χ) hmero
    (fun s hs => (dirichletData_L χ s hs).symm)
  refine ⟨fun s hs => ?_, h2⟩
  rw [h1 s hs]
  unfold LocalData.LQ
  simp only [dirichletData_e]

end

end E4

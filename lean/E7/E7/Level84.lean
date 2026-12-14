import E7.Char
import E7.LS85
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# E7 / Lemma 8.4 `lem:fixed-level` (level sets of `U`)

`U(α) = Σ_{a=1}^L e(2^a α)`. `level_set`: `meas{α ∈ [0,1) : |U(α)| ≥ λL} ≤ 4 exp(−λ²L/(4π²))` for all
`λ > 0` (and `level_set_H`: `meas 𝓗(η) ≤ 4 exp(−η^{2/k}L/(4π²))`), modulo the named input
`McDiarmid` (bounded differences on `{0,1}^M` with the uniform measure).
Proof: discretize `α` to `M` bits (`α = j/2^M`, `j = Σ x_i 2^i`); `U` changes by
`c_i ≤ 2π s_i` when bit `i` flips, `s_i ≤ 1`, `Σ s_i ≤ L`, so `Σ c_i² ≤ 4π²L`; McDiarmid for `Re U`,
`Im U` at level `t/√2`; the grid error is `≤ 2π 2^{L+1−M}`; let `M → ∞`.
-/

open Finset BigOperators MeasureTheory E7.Char Filter Topology

namespace E7.Level

/-- **named input**: McDiarmid's bounded-differences inequality (McDiarmid 1989, "On the method of
bounded differences", Lemma 1.2), for the uniform measure on `{0,1}^M`. -/
def McDiarmid : Prop :=
  ∀ (M : ℕ) (f : (Fin M → Fin 2) → ℝ) (c : Fin M → ℝ),
    (∀ x i b, |f (Function.update x i b) - f x| ≤ c i) → ∀ t : ℝ, 0 < t →
    ((univ.filter (fun x => t ≤ f x - (∑ y, f y) / 2 ^ M)).card : ℝ) ≤ 2 ^ M * Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2)

/-- `U(α)` -/
noncomputable def Usum (L : ℕ) (α : ℝ) : ℂ := ∑ a ∈ Icc 1 L, ee (2 ^ a * α)

/-- the grid point of a bit string -/
noncomputable def alphaB (M : ℕ) (x : Fin M → Fin 2) : ℝ := (∑ i, ((x i : ℕ) : ℝ) * 2 ^ (i : ℕ)) / 2 ^ M

lemma ee_lip (x y : ℝ) : ‖ee x - ee y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : ee x - ee y = (ee (x - y) - 1) * ee y := by rw [sub_mul, ← ee_add, one_mul]; ring_nf
  rw [h, norm_mul, norm_ee, mul_one, norm_ee_sub_one]
  have := Real.abs_sin_le_abs (x := Real.pi * (x - y))
  rw [abs_mul, abs_of_pos Real.pi_pos] at this
  linarith

/-- mean zero: `Σ_x e(2^a α(x)) = 0` for `a < M` -/
lemma sum_ee_bits (M a : ℕ) (ha : a < M) : ∑ x : Fin M → Fin 2, ee (2 ^ a * alphaB M x) = 0 := by
  have hprod : ∀ x : Fin M → Fin 2, ee (2 ^ a * alphaB M x) = ∏ i, ee (2 ^ a * (((x i : ℕ) : ℝ) * 2 ^ (i : ℕ)) / 2 ^ M) := by
    intro x
    rw [← E7.KorobovLevel.ee_sum]; congr 1
    unfold alphaB; rw [mul_div_assoc', mul_sum, sum_div]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i : Fin M => fun b : Fin 2 => ee (2 ^ a * (((b : ℕ) : ℝ) * 2 ^ (i : ℕ)) / 2 ^ M))]
  apply prod_eq_zero (i := ⟨M - a - 1, by omega⟩) (mem_univ _)
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_div, ee_zero, Fin.val_one, Nat.cast_one, one_mul]
  have : (2 : ℝ) ^ a * 2 ^ (M - a - 1) / 2 ^ M = 1 / 2 := by
    rw [← pow_add, show a + (M - a - 1) = M - 1 by omega]
    have : (2 : ℝ) ^ M = 2 ^ (M - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [this]; field_simp
  rw [this]
  have := E7.LS.ee_half 1
  simp only [Nat.cast_one, one_mul, pow_one] at this
  rw [this]; ring

/-- `s_i = Σ_{a ≤ L, a+i < M} 2^{a+i}/2^M` -/
noncomputable def sI (M L : ℕ) (i : ℕ) : ℝ := ∑ a ∈ (Icc 1 L).filter (fun a => a + i < M), (2 : ℝ) ^ (a + i) / 2 ^ M

lemma sI_nonneg (M L i : ℕ) : 0 ≤ sI M L i := sum_nonneg (fun _ _ => by positivity)

lemma sI_le_one (M L i : ℕ) : sI M L i ≤ 1 := by
  unfold sI
  rw [← sum_div, div_le_one (by positivity)]
  calc ∑ a ∈ (Icc 1 L).filter (fun a => a + i < M), (2 : ℝ) ^ (a + i)
      = ∑ e ∈ ((Icc 1 L).filter (fun a => a + i < M)).image (· + i), (2 : ℝ) ^ e := by
        rw [sum_image (fun a _ b _ h => by omega)]
    _ ≤ ∑ e ∈ range M, (2 : ℝ) ^ e := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro e he; rw [mem_image] at he; obtain ⟨a, ha, rfl⟩ := he
        exact mem_range.mpr (mem_filter.mp ha).2
    _ ≤ 2 ^ M := by
        have := geom_sum_mul (2 : ℝ) M; norm_num at this; linarith [pow_pos (two_pos : (0:ℝ) < 2) M]

lemma sum_sI_le (M L : ℕ) : ∑ i : Fin M, sI M L i ≤ L := by
  unfold sI
  simp_rw [sum_filter]
  rw [sum_comm]
  calc ∑ a ∈ Icc 1 L, ∑ i : Fin M, (if a + (i : ℕ) < M then (2 : ℝ) ^ (a + (i : ℕ)) / 2 ^ M else 0)
      ≤ ∑ _a ∈ Icc 1 L, (1 : ℝ) := by
        apply sum_le_sum; intro a _
        rw [← sum_filter, ← sum_div, div_le_one (by positivity)]
        calc ∑ i ∈ (univ : Finset (Fin M)).filter (fun i : Fin M => a + (i : ℕ) < M), (2 : ℝ) ^ (a + (i : ℕ))
            = ∑ e ∈ ((univ : Finset (Fin M)).filter (fun i : Fin M => a + (i : ℕ) < M)).image (fun i : Fin M => a + (i : ℕ)),
                (2 : ℝ) ^ e := by
              rw [sum_image (fun i _ j _ h => Fin.ext (by omega))]
          _ ≤ ∑ e ∈ range M, (2 : ℝ) ^ e := by
              apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
              intro e he; rw [mem_image] at he; obtain ⟨i, hi, rfl⟩ := he
              exact mem_range.mpr (mem_filter.mp hi).2
          _ ≤ 2 ^ M := by
              have := geom_sum_mul (2 : ℝ) M; norm_num at this; linarith [pow_pos (two_pos : (0:ℝ) < 2) M]
    _ = L := by simp

lemma alphaB_update (M : ℕ) (x : Fin M → Fin 2) (i : Fin M) (b : Fin 2) :
    alphaB M (Function.update x i b) = alphaB M x + (((b : ℕ) : ℝ) - ((x i : ℕ) : ℝ)) * 2 ^ (i : ℕ) / 2 ^ M := by
  unfold alphaB
  rw [← add_div]; congr 1
  rw [← sum_erase_add univ _ (mem_univ i), ← sum_erase_add univ _ (mem_univ i)]
  rw [Function.update_self]
  have : ∑ j ∈ univ.erase i, (((Function.update x i b j : Fin 2) : ℕ) : ℝ) * 2 ^ (j : ℕ) =
      ∑ j ∈ univ.erase i, (((x j : Fin 2) : ℕ) : ℝ) * 2 ^ (j : ℕ) := by
    apply sum_congr rfl; intro j hj; rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this]; ring

/-- bounded differences: flipping bit `i` moves `U` by at most `2π s_i` -/
lemma bd (M L : ℕ) (x : Fin M → Fin 2) (i : Fin M) (b : Fin 2) :
    ‖Usum L (alphaB M (Function.update x i b)) - Usum L (alphaB M x)‖ ≤ 2 * Real.pi * sI M L i := by
  rw [alphaB_update]
  set δ := (((b : ℕ) : ℝ) - ((x i : ℕ) : ℝ)) * 2 ^ (i : ℕ) / 2 ^ M
  have hb : |((b : ℕ) : ℝ) - ((x i : ℕ) : ℝ)| ≤ 1 := by
    have h1 := b.isLt; have h2 := (x i).isLt
    rw [abs_le]; constructor
    · have : (0:ℝ) ≤ ((b : ℕ) : ℝ) := Nat.cast_nonneg _
      have : ((x i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show (x i : ℕ) ≤ 1 by omega)
      linarith
    · have : ((b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show (b : ℕ) ≤ 1 by omega)
      have : (0:ℝ) ≤ ((x i : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  unfold Usum sI
  rw [← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_filter_add_sum_filter_not (Icc 1 L) (fun a => a + (i : ℕ) < M)]
  have hzero : ∀ a ∈ (Icc 1 L).filter (fun a => ¬ a + (i : ℕ) < M),
      ‖ee (2 ^ a * (alphaB M x + δ)) - ee (2 ^ a * alphaB M x)‖ = 0 := by
    intro a ha
    have hge : M ≤ a + i := by have := (mem_filter.mp ha).2; omega
    have hint : (2 : ℝ) ^ a * δ = ((((b : ℕ) : ℤ) - ((x i : ℕ) : ℤ)) * 2 ^ (a + (i : ℕ) - M) : ℤ) := by
      simp only [δ]; push_cast
      rw [show (2 : ℝ) ^ (a + (i : ℕ) - M) = 2 ^ a * 2 ^ (i : ℕ) / 2 ^ M by
        rw [eq_div_iff (by positivity), ← pow_add, ← pow_add]; congr 1; omega]
      ring
    rw [mul_add, hint, ee_add_int, sub_self, norm_zero]
  rw [sum_congr rfl hzero, sum_const_zero, add_zero]
  apply sum_le_sum; intro a _
  refine (ee_lip _ _).trans ?_
  rw [show (2 : ℝ) ^ a * (alphaB M x + δ) - 2 ^ a * alphaB M x = 2 ^ a * δ by ring, abs_mul,
    abs_of_pos (by positivity)]
  simp only [δ]
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ (i : ℕ)), abs_of_pos (by positivity : (0:ℝ) < 2 ^ M)]
  have : (2 : ℝ) ^ a * (|((b : ℕ) : ℝ) - ((x i : ℕ) : ℝ)| * 2 ^ (i : ℕ) / 2 ^ M) ≤ 2 ^ (a + (i : ℕ)) / 2 ^ M := by
    have h1 : |((b : ℕ) : ℝ) - ((x i : ℕ) : ℝ)| * 2 ^ (i : ℕ) ≤ 2 ^ (i : ℕ) := by
      have : (0:ℝ) < 2 ^ (i : ℕ) := by positivity
      nlinarith
    calc (2 : ℝ) ^ a * (|((b : ℕ) : ℝ) - ((x i : ℕ) : ℝ)| * 2 ^ (i : ℕ) / 2 ^ M)
        = (2 ^ a * (|((b : ℕ) : ℝ) - ((x i : ℕ) : ℝ)| * 2 ^ (i : ℕ))) / 2 ^ M := by ring
      _ ≤ (2 ^ a * 2 ^ (i : ℕ)) / 2 ^ M :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ = 2 ^ (a + (i : ℕ)) / 2 ^ M := by rw [pow_add]
  have hπ := Real.pi_pos
  nlinarith

lemma sumc_le (M L : ℕ) : ∑ i : Fin M, (2 * Real.pi * sI M L i) ^ 2 ≤ 4 * Real.pi ^ 2 * L := by
  have h : ∀ i : Fin M, (2 * Real.pi * sI M L i) ^ 2 ≤ 4 * Real.pi ^ 2 * sI M L i := by
    intro i
    have h0 := sI_nonneg M L i; have h1 := sI_le_one M L i
    have : sI M L i ^ 2 ≤ sI M L i := by nlinarith
    nlinarith [Real.pi_pos]
  calc _ ≤ ∑ i : Fin M, 4 * Real.pi ^ 2 * sI M L i := sum_le_sum (fun i _ => h i)
    _ = 4 * Real.pi ^ 2 * ∑ i : Fin M, sI M L i := by rw [mul_sum]
    _ ≤ 4 * Real.pi ^ 2 * L := mul_le_mul_of_nonneg_left (sum_sI_le M L) (by positivity)

lemma sumc_pos (M L : ℕ) (hL : 1 ≤ L) (hLM : L + 2 ≤ M) : 0 < ∑ i : Fin M, (2 * Real.pi * sI M L i) ^ 2 := by
  have hs : (1 : ℝ) / 2 ≤ sI M L (M - 2) := by
    unfold sI
    have hmem : 1 ∈ (Icc 1 L).filter (fun a => a + (M - 2) < M) := by simp; omega
    refine le_trans ?_ (single_le_sum (f := fun a => (2 : ℝ) ^ (a + (M - 2)) / 2 ^ M) (fun _ _ => by positivity) hmem)
    show (1 : ℝ) / 2 ≤ 2 ^ (1 + (M - 2)) / 2 ^ M
    rw [show 1 + (M - 2) = M - 1 by omega, le_div_iff₀ (by positivity)]
    have : (2 : ℝ) ^ M = 2 ^ (M - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [this]; linarith
  have := single_le_sum (f := fun i : Fin M => (2 * Real.pi * sI M L i) ^ 2) (fun _ _ => by positivity)
    (mem_univ (⟨M - 2, by omega⟩ : Fin M))
  simp only at this
  have hp : 0 < (2 * Real.pi * sI M L (M - 2)) ^ 2 := by
    have : 0 < sI M L (M - 2) := by linarith
    positivity
  linarith

lemma one_side (hMc : McDiarmid) (M L : ℕ) (hL : 1 ≤ L) (hLM : L + 2 ≤ M) (f : (Fin M → Fin 2) → ℝ)
    (hbd : ∀ x i b, |f (Function.update x i b) - f x| ≤ 2 * Real.pi * sI M L i) (hmean : ∑ y, f y = 0)
    (t : ℝ) (ht : 0 < t) :
    ((univ.filter (fun x => t ≤ f x)).card : ℝ) ≤ 2 ^ M * Real.exp (-2 * t ^ 2 / (4 * Real.pi ^ 2 * L)) := by
  have h := hMc M f (fun i => 2 * Real.pi * sI M L i) hbd t ht
  rw [hmean, zero_div] at h
  simp only [sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Real.exp_le_exp.mpr
  have hS := sumc_le M L
  have hS0 := sumc_pos M L hL hLM
  have hT : 0 < 4 * Real.pi ^ 2 * (L : ℝ) := by
    have : (1:ℝ) ≤ L := by exact_mod_cast hL
    positivity
  rw [div_le_div_iff₀ hS0 hT]
  have : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith

lemma sum_Usum_bits (M L : ℕ) (hLM : L < M) : ∑ y : Fin M → Fin 2, Usum L (alphaB M y) = 0 := by
  unfold Usum
  rw [sum_comm]
  exact sum_eq_zero (fun a ha => sum_ee_bits M a (by have := (mem_Icc.mp ha).2; omega))

/-- the discrete level set -/
lemma disc_count (hMc : McDiarmid) (M L : ℕ) (hL : 1 ≤ L) (hLM : L + 2 ≤ M) (μ : ℝ) (hμ : 0 < μ) :
    ((univ.filter (fun x : Fin M → Fin 2 => μ ≤ ‖Usum L (alphaB M x)‖)).card : ℝ) ≤
      4 * 2 ^ M * Real.exp (-μ ^ 2 / (4 * Real.pi ^ 2 * L)) := by
  have hmean := sum_Usum_bits M L (by omega)
  have hre : ∑ y : Fin M → Fin 2, (Usum L (alphaB M y)).re = 0 := by rw [← Complex.re_sum, hmean]; rfl
  have him : ∑ y : Fin M → Fin 2, (Usum L (alphaB M y)).im = 0 := by rw [← Complex.im_sum, hmean]; rfl
  have hbdz : ∀ x i b, ‖Usum L (alphaB M (Function.update x i b)) - Usum L (alphaB M x)‖ ≤ 2 * Real.pi * sI M L i :=
    fun x i b => bd M L x i b
  set t := μ / Real.sqrt 2
  have ht : 0 < t := by positivity
  have ht2 : -2 * t ^ 2 / (4 * Real.pi ^ 2 * L) = -μ ^ 2 / (4 * Real.pi ^ 2 * L) := by
    simp only [t]; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  have h1 := one_side hMc M L hL hLM (fun x => (Usum L (alphaB M x)).re)
    (fun x i b => by rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (hbdz x i b)) hre t ht
  have h2 := one_side hMc M L hL hLM (fun x => -(Usum L (alphaB M x)).re)
    (fun x i b => by rw [show -(Usum L (alphaB M (Function.update x i b))).re - -(Usum L (alphaB M x)).re =
      -((Usum L (alphaB M (Function.update x i b))) - Usum L (alphaB M x)).re by rw [Complex.sub_re]; ring, abs_neg]
                     exact (Complex.abs_re_le_norm _).trans (hbdz x i b))
    (by rw [sum_neg_distrib, hre, neg_zero]) t ht
  have h3 := one_side hMc M L hL hLM (fun x => (Usum L (alphaB M x)).im)
    (fun x i b => by rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (hbdz x i b)) him t ht
  have h4 := one_side hMc M L hL hLM (fun x => -(Usum L (alphaB M x)).im)
    (fun x i b => by rw [show -(Usum L (alphaB M (Function.update x i b))).im - -(Usum L (alphaB M x)).im =
      -((Usum L (alphaB M (Function.update x i b))) - Usum L (alphaB M x)).im by rw [Complex.sub_im]; ring, abs_neg]
                     exact (Complex.abs_im_le_norm _).trans (hbdz x i b))
    (by rw [sum_neg_distrib, him, neg_zero]) t ht
  rw [ht2] at h1 h2 h3 h4
  -- union bound
  have hsub : univ.filter (fun x : Fin M → Fin 2 => μ ≤ ‖Usum L (alphaB M x)‖) ⊆
      ((univ.filter (fun x => t ≤ (Usum L (alphaB M x)).re) ∪ univ.filter (fun x => t ≤ -(Usum L (alphaB M x)).re)) ∪
       (univ.filter (fun x => t ≤ (Usum L (alphaB M x)).im) ∪ univ.filter (fun x => t ≤ -(Usum L (alphaB M x)).im))) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
    set z := Usum L (alphaB M x)
    have hn : μ ^ 2 ≤ z.re ^ 2 + z.im ^ 2 := by
      have := Complex.sq_norm z
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg z]
    have ht2' : t ^ 2 = μ ^ 2 / 2 := by simp only [t]; rw [div_pow, Real.sq_sqrt (by norm_num)]
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hcon
    have : z.re ^ 2 < t ^ 2 := by nlinarith
    have : z.im ^ 2 < t ^ 2 := by nlinarith
    nlinarith
  have hc := card_le_card hsub
  set A := univ.filter (fun x : Fin M → Fin 2 => t ≤ (Usum L (alphaB M x)).re)
  set B := univ.filter (fun x : Fin M → Fin 2 => t ≤ -(Usum L (alphaB M x)).re)
  set C := univ.filter (fun x : Fin M → Fin 2 => t ≤ (Usum L (alphaB M x)).im)
  set D := univ.filter (fun x : Fin M → Fin 2 => t ≤ -(Usum L (alphaB M x)).im)
  have hu : (A ∪ B ∪ (C ∪ D)).card ≤ A.card + B.card + (C.card + D.card) :=
    (card_union_le _ _).trans (add_le_add (card_union_le _ _) (card_union_le _ _))
  have : ((univ.filter (fun x : Fin M → Fin 2 => μ ≤ ‖Usum L (alphaB M x)‖)).card : ℝ) ≤
      (univ.filter (fun x => t ≤ (Usum L (alphaB M x)).re)).card + (univ.filter (fun x => t ≤ -(Usum L (alphaB M x)).re)).card +
      ((univ.filter (fun x => t ≤ (Usum L (alphaB M x)).im)).card + (univ.filter (fun x => t ≤ -(Usum L (alphaB M x)).im)).card) := by
    exact_mod_cast hc.trans hu
  linarith

lemma Usum_lip (L : ℕ) (α β : ℝ) : ‖Usum L α - Usum L β‖ ≤ 2 * Real.pi * 2 ^ (L + 1) * |α - β| := by
  unfold Usum
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ Icc 1 L, ‖ee (2 ^ a * α) - ee (2 ^ a * β)‖ ≤ ∑ a ∈ Icc 1 L, 2 * Real.pi * 2 ^ a * |α - β| := by
        apply sum_le_sum; intro a _
        refine (ee_lip _ _).trans (le_of_eq ?_)
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]; ring
    _ = 2 * Real.pi * |α - β| * ∑ a ∈ Icc 1 L, (2 : ℝ) ^ a := by rw [mul_sum]; apply sum_congr rfl; intro a _; ring
    _ ≤ 2 * Real.pi * |α - β| * 2 ^ (L + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc ∑ a ∈ Icc 1 L, (2 : ℝ) ^ a ≤ ∑ a ∈ range (L + 1), (2 : ℝ) ^ a :=
              sum_le_sum_of_subset_of_nonneg (fun a ha => by rw [mem_range]; have := (mem_Icc.mp ha).2; omega)
                (fun _ _ _ => by positivity)
          _ ≤ 2 ^ (L + 1) := by
              have := geom_sum_mul (2 : ℝ) (L + 1); norm_num at this; linarith [pow_pos (two_pos : (0:ℝ) < 2) (L + 1)]
    _ = _ := by ring

lemma alphaB_equiv (M : ℕ) (j : Fin (2 ^ M)) :
    alphaB M (finFunctionFinEquiv.symm j) = (j : ℝ) / 2 ^ M := by
  unfold alphaB
  congr 1
  have := finFunctionFinEquiv_apply (finFunctionFinEquiv.symm j)
  rw [Equiv.apply_symm_apply] at this
  exact_mod_cast this.symm

/-- the discretized measure bound at resolution `2^{−M}` -/
lemma meas_le (hMc : McDiarmid) (L M : ℕ) (hL : 1 ≤ L) (hLM : L + 2 ≤ M) (lam : ℝ)
    (hη : 2 * Real.pi * 2 ^ (L + 1) / 2 ^ M < lam * L) :
    volume {α : ℝ | α ∈ Set.Ico 0 1 ∧ lam * L ≤ ‖Usum L α‖} ≤
      ENNReal.ofReal (4 * Real.exp (-(lam * L - 2 * Real.pi * 2 ^ (L + 1) / 2 ^ M) ^ 2 / (4 * Real.pi ^ 2 * L))) := by
  set η := 2 * Real.pi * 2 ^ (L + 1) / 2 ^ M
  set S := univ.filter (fun x : Fin M → Fin 2 => lam * L - η ≤ ‖Usum L (alphaB M x)‖)
  have h2M : (0:ℝ) < 2 ^ M := by positivity
  have hsub : {α : ℝ | α ∈ Set.Ico 0 1 ∧ lam * L ≤ ‖Usum L α‖} ⊆
      ⋃ x ∈ S, Set.Ico (alphaB M x) (alphaB M x + 1 / 2 ^ M) := by
    intro α ⟨hα, hU⟩
    have hα0 : 0 ≤ α := hα.1
    have hα1 : α < 1 := hα.2
    set j := ⌊(2 : ℝ) ^ M * α⌋₊
    have hj : j < 2 ^ M := by
      have h1 : (2 : ℝ) ^ M * α < ((2 ^ M : ℕ) : ℝ) := by push_cast; nlinarith
      exact (Nat.floor_lt (show (0:ℝ) ≤ 2 ^ M * α by positivity)).mpr h1
    set x := finFunctionFinEquiv.symm (⟨j, hj⟩ : Fin (2 ^ M))
    have hax : alphaB M x = (j : ℝ) / 2 ^ M := alphaB_equiv M ⟨j, hj⟩
    have hj1 : (j : ℝ) ≤ 2 ^ M * α := Nat.floor_le (by positivity)
    have hj2 : 2 ^ M * α < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo : alphaB M x ≤ α := by rw [hax, div_le_iff₀ h2M]; linarith
    have hhi : α < alphaB M x + 1 / 2 ^ M := by
      rw [hax, ← add_div, lt_div_iff₀ h2M]; linarith
    simp only [Set.mem_iUnion, Set.mem_Ico]
    refine ⟨x, ?_, hlo, hhi⟩
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hd : |α - alphaB M x| ≤ 1 / 2 ^ M := by
      rw [abs_le]; constructor <;> linarith
    have hl := Usum_lip L α (alphaB M x)
    have : ‖Usum L α - Usum L (alphaB M x)‖ ≤ η := by
      refine hl.trans ?_
      simp only [η]
      calc 2 * Real.pi * 2 ^ (L + 1) * |α - alphaB M x| ≤ 2 * Real.pi * 2 ^ (L + 1) * (1 / 2 ^ M) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
        _ = _ := by ring
    have := norm_sub_norm_le (Usum L α) (Usum L (alphaB M x))
    linarith
  have hS := disc_count hMc M L hL hLM (lam * L - η) (by linarith)
  calc volume {α : ℝ | α ∈ Set.Ico 0 1 ∧ lam * L ≤ ‖Usum L α‖}
      ≤ volume (⋃ x ∈ S, Set.Ico (alphaB M x) (alphaB M x + 1 / 2 ^ M)) := measure_mono hsub
    _ ≤ ∑ x ∈ S, volume (Set.Ico (alphaB M x) (alphaB M x + 1 / 2 ^ M)) := measure_biUnion_finset_le _ _
    _ = ∑ _x ∈ S, ENNReal.ofReal (1 / 2 ^ M) := by
        apply sum_congr rfl; intro x _; rw [Real.volume_Ico]; congr 1; ring
    _ = ENNReal.ofReal (S.card * (1 / 2 ^ M)) := by
        rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (4 * Real.exp (-(lam * L - η) ^ 2 / (4 * Real.pi ^ 2 * L))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← div_eq_mul_one_div, div_le_iff₀ h2M]
        linarith

/-- **Lemma 8.4** (modulo `McDiarmid`): `meas{α ∈ [0,1) : |U(α)| ≥ λL} ≤ 4 exp(−λ²L/(4π²))` -/
theorem level_set (hMc : McDiarmid) (L : ℕ) (hL : 1 ≤ L) (lam : ℝ) (hlam : 0 < lam) :
    volume {α : ℝ | α ∈ Set.Ico 0 1 ∧ lam * L ≤ ‖Usum L α‖} ≤
      ENNReal.ofReal (4 * Real.exp (-lam ^ 2 * L / (4 * Real.pi ^ 2))) := by
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
  -- η_M → 0
  have hη : Tendsto (fun M : ℕ => 2 * Real.pi * 2 ^ (L + 1) / (2 : ℝ) ^ M) atTop (𝓝 0) := by
    have : Tendsto (fun M : ℕ => (2 : ℝ) ^ M) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact tendsto_const_nhds.div_atTop this
  have hlim : Tendsto (fun M : ℕ => ENNReal.ofReal (4 * Real.exp (-(lam * L - 2 * Real.pi * 2 ^ (L + 1) / 2 ^ M) ^ 2 /
      (4 * Real.pi ^ 2 * L)))) atTop (𝓝 (ENNReal.ofReal (4 * Real.exp (-(lam * L - 0) ^ 2 / (4 * Real.pi ^ 2 * L))))) := by
    apply ENNReal.tendsto_ofReal
    apply Tendsto.const_mul
    apply (Real.continuous_exp.tendsto _).comp
    apply Tendsto.div_const
    exact ((tendsto_const_nhds.sub hη).pow 2).neg
  have heq : -(lam * L - 0) ^ 2 / (4 * Real.pi ^ 2 * L) = -lam ^ 2 * L / (4 * Real.pi ^ 2) := by
    field_simp; ring
  rw [heq] at hlim
  apply ge_of_tendsto hlim
  have hev := (Metric.tendsto_nhds.mp hη) (lam * L) (by positivity)
  filter_upwards [hev, eventually_ge_atTop (L + 2)] with M hM hM2
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hM
  exact meas_le hMc L M hL hM2 lam hM

/-- **Lemma 8.4, second clause**: `meas 𝓗(η) ≤ 4 exp(−η^{2/k}L/(4π²))` with `𝓗(η) = {|U| ≥ η^{1/k}L}` -/
theorem level_set_H (hMc : McDiarmid) (L k : ℕ) (hL : 1 ≤ L) (η : ℝ) (hη : 0 < η) :
    volume {α : ℝ | α ∈ Set.Ico 0 1 ∧ η ^ (1 / k : ℝ) * L ≤ ‖Usum L α‖} ≤
      ENNReal.ofReal (4 * Real.exp (-η ^ (2 / k : ℝ) * L / (4 * Real.pi ^ 2))) := by
  have h := level_set hMc L hL (η ^ (1 / k : ℝ)) (Real.rpow_pos_of_pos hη _)
  have e : (η ^ (1 / k : ℝ)) ^ 2 = η ^ (2 / k : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; congr 1; push_cast; ring
  rw [e] at h; exact h

end E7.Level

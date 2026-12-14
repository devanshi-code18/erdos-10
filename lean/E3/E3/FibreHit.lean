import E3.HeadIter
import E3.Fourier
import E3.Head

/-!
# `FibreHit`: BGK on the fibres of the blocks outside `I(q)`

Proof: on a fibre, the exponents range over the progressions `{x < mn : x ≡ o_j (mod m)}`
(exponentwise CRT); Fourier counting (`abs_count_hits_sub_le`) reduces to the geometric sums
`∑_{k<n} e_q(ξ 2^c (2^m)^k)`; `2^m` has order `R` modulo `q` (as `s ∣ m`, `gcd(R, m) = 1`), so the sum
is `(n/R)` complete subgroup sums, each `≪ R q^{-ν}` by BGK (`|⟨2^m⟩| = R ≥ q^{1/20}`).
-/

namespace E3

open Finset Real

/-- BGK in orbit form: `‖∑_{s<T} e_q(ζ θ^s)‖ ≤ C T q^{-ν}` for `T = ord_q θ ≥ q^γ`, `q ∤ ζ`. -/
lemma bgk_orbit (hBGK : BGKPrime) (γ : ℝ) (hγ : 0 < γ) :
    ∃ ν C : ℝ, 0 < ν ∧ ∀ (q θ ζ : ℕ), q.Prime → Nat.Coprime θ q → ¬ q ∣ ζ →
      (q : ℝ) ^ γ ≤ orderOf (θ : ZMod q) →
      ‖∑ s ∈ range (orderOf (θ : ZMod q)), eN q ((ζ * θ ^ s : ℕ) : ℤ)‖
        ≤ C * orderOf (θ : ZMod q) * (q : ℝ) ^ (-ν) := by
  obtain ⟨ν, C, hν, hb⟩ := hBGK γ hγ
  refine ⟨ν, C, hν, fun q θ ζ hq hθ hζ hT => ?_⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  haveI : Fact q.Prime := ⟨hq⟩
  classical
  set u : (ZMod q)ˣ := ZMod.unitOfCoprime θ hθ with hu
  have hord : orderOf u = orderOf (θ : ZMod q) := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime]
  set H := Subgroup.zpowers u with hH
  have hcard : (Nat.card H : ℝ) = orderOf (θ : ZMod q) := by
    rw [hH, Nat.card_zpowers, hord]
  have ha : (ζ : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hζ
  have h := hb q hq H (by rw [hcard]; exact hT) (ζ : ZMod q) ha
  have hset : univ.filter (fun x : (ZMod q)ˣ => x ∈ H) = (range (orderOf u)).image (u ^ ·) := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    rw [hH, mem_zpowers_iff_mem_range_orderOf]
  rw [hset, Finset.sum_image (fun i hi j hj hij => pow_injOn_Iio_orderOf
    (by simpa using hi) (by simpa using hj) hij)] at h
  rw [hcard, hord] at h
  beta_reduce at h
  have heq : ∑ s ∈ range (orderOf (θ : ZMod q)), eN q (((ZMod.val (ζ : ZMod q)) * ((u ^ s : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ)
      = ∑ s ∈ range (orderOf (θ : ZMod q)), eN q ((ζ * θ ^ s : ℕ) : ℤ) := by
    refine sum_congr rfl (fun s _ => eN_congr q hq.ne_zero ?_)
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, Units.val_pow_eq_pow_val, hu, ZMod.coe_unitOfCoprime]
  rw [← heq]
  exact h

/-- `ord_q(2^m) = R` when `ord_q 2 = s R`, `s ∣ m`, `gcd(R, m) = 1`. -/
lemma orderOf_two_pow_eq (q m s R : ℕ) (hm : 0 < m) (hord : ord2 q = s * R) (hs : s ∣ m)
    (hR : Nat.Coprime R m) (hs0 : 0 < s) :
    orderOf ((2 : ZMod q) ^ m) = R := by
  rw [orderOf_pow' _ hm.ne']
  unfold ord2 at hord
  rw [hord, Nat.Coprime.gcd_mul_right_cancel s hR, Nat.gcd_eq_left hs, Nat.mul_div_cancel_left _ hs0]

/-- The progression sums on a fibre: `‖∑_{x ∈ prog(mn, m, c)} e_q(ξ 2^x)‖ ≤ C n q^{-ν}`. -/
lemma fibre_expsum_le (hBGK : BGKPrime) :
    ∃ ν C : ℝ, 0 < ν ∧ ∀ (m n q s R c ξ : ℕ), 0 < m → q.Prime → q ≠ 2 → ord2 q = s * R → s ∣ m →
      R ∣ n → Nat.Coprime m n → (q : ℝ) ^ (1 / 20 : ℝ) ≤ R → c < m → ξ ∈ Ico 1 q →
      ‖∑ x ∈ prog (m * n) m c, eN q (ξ * 2 ^ x : ℤ)‖ ≤ C * n * (q : ℝ) ^ (-ν) := by
  obtain ⟨ν, C, hν, hb⟩ := bgk_orbit hBGK (1 / 20) (by norm_num)
  refine ⟨ν, C, hν, fun m n q s R c ξ hm hq hq2 hord hs hRn hmn hR hc hξ => ?_⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h, zero_mul] at hord; have := ord2_pos' hq hq2; omega
    · exact h
  have hRm : Nat.Coprime R m := Nat.Coprime.coprime_dvd_left hRn hmn.symm
  have hR0 : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [h, mul_zero] at hord; have := ord2_pos' hq hq2; omega
    · exact h
  have hθ : Nat.Coprime (2 ^ m) q := coprime_two_pow hq hq2 m
  have hT : orderOf (((2 ^ m : ℕ) : ZMod q)) = R := by
    push_cast; exact orderOf_two_pow_eq q m s R hm hord hs hRm hs0
  rw [prog_sum_eq (m * n) m c q hm ξ]
  have hlen : progLen (m * n) m c = n := by
    unfold progLen
    have : m * n + m - 1 - c = m * n + (m - 1 - c) := by omega
    rw [this, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
  rw [hlen]
  obtain ⟨k, rfl⟩ := hRn
  set x := ξ * 2 ^ c with hx
  have hper : ∀ j, eN q ((x * (2 ^ m) ^ (j + R) : ℕ) : ℤ) = eN q ((x * (2 ^ m) ^ j : ℕ) : ℤ) := by
    intro j
    apply eN_congr q hq.ne_zero
    push_cast
    rw [pow_add]
    have : ((2 : ZMod q) ^ m) ^ R = 1 := by
      rw [← orderOf_two_pow_eq q m s R hm hord hs hRm hs0]; exact pow_orderOf_eq_one _
    rw [this, mul_one]
  have hsum := sum_range_periodic (g := fun j => eN q ((x * (2 ^ m) ^ j : ℕ) : ℤ)) hper k 0
  rw [add_zero, Finset.sum_range_zero, add_zero] at hsum
  rw [hsum]
  have hxq : ¬ q ∣ x := by
    rw [hx]
    intro h
    rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
    · simp only [mem_Ico] at hξ; exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
    · have := (Nat.Prime.coprime_iff_not_dvd hq).1 ((coprime_two_pow hq hq2 c).symm)
      exact this h1
  have hbgk := hb q (2 ^ m) x hq hθ hxq (by rw [hT]; exact hR)
  rw [hT] at hbgk
  rw [norm_mul]
  have hk : ‖(k : ℂ)‖ = k := by simp
  rw [hk]
  calc (k : ℝ) * ‖∑ s ∈ range R, eN q ((x * (2 ^ m) ^ s : ℕ) : ℤ)‖
      ≤ k * (C * R * (q : ℝ) ^ (-ν)) := mul_le_mul_of_nonneg_left hbgk (by positivity)
    _ = C * ((R * k : ℕ) : ℝ) * (q : ℝ) ^ (-ν) := by push_cast; ring

/-- The fibre count equals a progression-product count. -/
lemma fibre_count_eq (K m n : ℕ) (h : Nat.Coprime m n) [NeZero m] [NeZero n] (q : ℕ) (t : ℕ → ℕ)
    (o : Cplx K m) :
    (univ.filter (fun i : Cplx K n => hitC q t ((crtEquiv K m n h).symm (o, i)))).card
      = ((Fintype.piFinset (fun j => prog (m * n) m (o j).val)).filter
          (fun x => (∑ j, 2 ^ x j) % q = t q % q)).card := by
  haveI : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  refine Finset.card_bij (fun i _ => fun j => (((crtEquiv K m n h).symm (o, i)) j).val) ?_ ?_ ?_
  · intro i hi
    rw [mem_filter] at hi
    have hi2 := hi.2
    unfold hitC at hi2
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun j => ?_, hi2⟩
    rw [mem_prog hm (ZMod.val_lt _)]
    refine ⟨ZMod.val_lt _, ?_⟩
    have := crtEquiv_fst_val K m n h ((crtEquiv K m n h).symm (o, i)) j
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  · intro i _ i' _ hii
    have : (crtEquiv K m n h).symm (o, i) = (crtEquiv K m n h).symm (o, i') := by
      funext j; exact ZMod.val_injective _ (congrFun hii j)
    have := congrArg (fun a => (crtEquiv K m n h a).2) this
    simpa using this
  · intro x hx
    simp only [mem_filter, Fintype.mem_piFinset] at hx
    obtain ⟨hxS, hxhit⟩ := hx
    have hxlt : ∀ j, x j < m * n := fun j => ((mem_prog hm (ZMod.val_lt _)).1 (hxS j)).1
    have hxmod : ∀ j, x j % m = (o j).val := fun j => ((mem_prog hm (ZMod.val_lt _)).1 (hxS j)).2
    set a : Cplx K (m * n) := fun j => (x j : ZMod (m * n)) with ha
    have hav : ∀ j, (a j).val = x j := fun j => by rw [ha]; exact ZMod.val_cast_of_lt (hxlt j)
    have hfst : (crtEquiv K m n h a).1 = o := by
      funext j
      apply ZMod.val_injective
      rw [crtEquiv_fst_val, hav, hxmod]
    have hsymm : (crtEquiv K m n h).symm (o, (crtEquiv K m n h a).2) = a := by
      rw [← hfst, Prod.mk.eta, Equiv.symm_apply_apply]
    refine ⟨(crtEquiv K m n h a).2, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [hsymm]
      unfold hitC
      simp only [hav]; exact hxhit
    · funext j
      show ((crtEquiv K m n h).symm (o, (crtEquiv K m n h a).2) j).val = x j
      rw [hsymm, hav]

theorem fibreHit (hBGK : BGKPrime) : FibreHit := by
  obtain ⟨ν, C, hν, hexp⟩ := fibre_expsum_le hBGK
  set C1 := max C 1 with hC1
  set q₀ : ℝ := C1 ^ (2 / ν) with hq₀
  refine ⟨⌈4 / ν⌉₊, max 1 (q₀ ^ 2), by positivity, ?_⟩
  intro K hK m n h _ _ q s R t hq hq2 hord hs hRn hR o
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hqpos : (0 : ℝ) < q := by linarith
  rw [fibre_count_eq K m n h q t o]
  have hcardS : ∀ j, ((prog (m * n) m (o j).val).card : ℝ) = n := by
    intro j
    rw [card_prog _ _ _ hm]
    have hc := ZMod.val_lt (o j)
    unfold progLen
    have : m * n + m - 1 - (o j).val = m * n + (m - 1 - (o j).val) := by omega
    rw [this, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
  have hprodS : (∏ j, ((prog (m * n) m (o j).val).card : ℝ)) = (n : ℝ) ^ K := by
    simp_rw [hcardS]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- per-coordinate bound
  have hone : ∀ ξ ∈ Ico 1 q, ∀ j, ‖∑ x ∈ prog (m * n) m (o j).val, eN q (ξ * 2 ^ x : ℤ)‖
      ≤ min (n : ℝ) (C1 * n * (q : ℝ) ^ (-ν)) := by
    intro ξ hξ j
    refine le_min ?_ ?_
    · calc _ ≤ ∑ x ∈ prog (m * n) m (o j).val, ‖eN q (ξ * 2 ^ x : ℤ)‖ := norm_sum_le _ _
        _ = n := by simp only [norm_eN, sum_const, nsmul_eq_mul, mul_one]; exact hcardS j
    · have := hexp m n q s R (o j).val ξ hm hq hq2 hord hs hRn h hR (ZMod.val_lt _) hξ
      calc _ ≤ C * n * (q : ℝ) ^ (-ν) := this
        _ ≤ C1 * n * (q : ℝ) ^ (-ν) := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
              (by positivity)
  set β := min (n : ℝ) (C1 * n * (q : ℝ) ^ (-ν)) with hβ
  have hβ0 : 0 ≤ β := le_min (by positivity) (by positivity)
  have hcount := abs_count_hits_sub_le (K := K) (fun j => prog (m * n) m (o j).val) q hq.ne_zero (t q)
    (β ^ K) (by positivity) (fun ξ hξ => by
      calc ∏ j, ‖∑ x ∈ prog (m * n) m (o j).val, eN q (ξ * 2 ^ x : ℤ)‖ ≤ ∏ _j : Fin K, β :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hone ξ hξ j)
        _ = β ^ K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rw [hprodS] at hcount
  refine le_trans hcount ?_
  -- β^K ≤ max 1 q₀² · n^K / q²
  have hnK : (0 : ℝ) < (n : ℝ) ^ K := by positivity
  by_cases hbig : q₀ ≤ q
  · -- C1 q^{-ν} ≤ q^{-ν/2}
    have h1 : C1 * (q : ℝ) ^ (-ν) ≤ (q : ℝ) ^ (-(ν / 2)) := by
      have hC1q : C1 ≤ (q : ℝ) ^ (ν / 2) := by
        calc C1 = (C1 ^ (2 / ν)) ^ (ν / 2) := by
              rw [← Real.rpow_mul (by positivity)]; field_simp; simp
          _ ≤ (q : ℝ) ^ (ν / 2) := Real.rpow_le_rpow (by positivity) hbig (by positivity)
      calc C1 * (q : ℝ) ^ (-ν) ≤ (q : ℝ) ^ (ν / 2) * (q : ℝ) ^ (-ν) :=
            mul_le_mul_of_nonneg_right hC1q (by positivity)
        _ = (q : ℝ) ^ (-(ν / 2)) := by rw [← Real.rpow_add hqpos]; ring_nf
    have h2 : β ≤ n * (q : ℝ) ^ (-(ν / 2)) := by
      calc β ≤ C1 * n * (q : ℝ) ^ (-ν) := min_le_right _ _
        _ = n * (C1 * (q : ℝ) ^ (-ν)) := by ring
        _ ≤ n * (q : ℝ) ^ (-(ν / 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : β ^ K ≤ (n : ℝ) ^ K * (q : ℝ) ^ (-(ν / 2) * K) := by
      calc β ^ K ≤ (n * (q : ℝ) ^ (-(ν / 2))) ^ K := pow_le_pow_left₀ hβ0 h2 K
        _ = (n : ℝ) ^ K * (q : ℝ) ^ (-(ν / 2) * K) := by
            rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hqpos.le]
    have h4 : (q : ℝ) ^ (-(ν / 2) * K) ≤ (q : ℝ) ^ (-2 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      have hK' : 4 / ν ≤ (K : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hK)
      have := mul_le_mul_of_nonneg_left hK' (show 0 ≤ ν / 2 by positivity)
      rw [show ν / 2 * (4 / ν) = 2 by field_simp; ring] at this
      linarith
    have h5 : (q : ℝ) ^ (-2 : ℝ) = 1 / (q : ℝ) ^ 2 := by
      rw [Real.rpow_neg hqpos.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    calc β ^ K ≤ (n : ℝ) ^ K * (q : ℝ) ^ (-2 : ℝ) := le_trans h3 (mul_le_mul_of_nonneg_left h4 hnK.le)
      _ = 1 * (n : ℝ) ^ K / (q : ℝ) ^ 2 := by rw [h5]; ring
      _ ≤ max 1 (q₀ ^ 2) * (n : ℝ) ^ K / (q : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnK.le
  · push_neg at hbig
    have h1 : β ^ K ≤ (n : ℝ) ^ K := pow_le_pow_left₀ hβ0 (min_le_left _ _) K
    have h2 : (n : ℝ) ^ K ≤ q₀ ^ 2 * (n : ℝ) ^ K / (q : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : (q : ℝ) ^ 2 ≤ q₀ ^ 2 := pow_le_pow_left₀ hqpos.le hbig.le 2
      nlinarith
    calc β ^ K ≤ q₀ ^ 2 * (n : ℝ) ^ K / (q : ℝ) ^ 2 := h1.trans h2
      _ ≤ max 1 (q₀ ^ 2) * (n : ℝ) ^ K / (q : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hnK.le

end E3

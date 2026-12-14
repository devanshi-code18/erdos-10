import E2.WG12

/-!
# Proposition 6.16(ii), part 13: the conditional expectation of the ball

`ballZ n β = {x unit : wt((n − x).val) ≤ βK}`. Every class modulo `2^j` has at least `2^{K−j}`
elements (`card_cls_ge`), and at most `#{h < 2^{K−j} : wt h ≤ βK}` of them lie in the ball
(`card_cls_ball_le`), so `|P_j 1_B (x)| ≤ 2^{(K−j)(H2 δ₀ − 1)}` whenever `βK ≤ δ₀ (K − j)`,
`δ₀ ≤ 1/2` (`P_ball_le`). Kernel proofs.
-/

open Finset Complex

namespace Erdos10.E2.WG

open Erdos10.E2.Weight Erdos10.E2.Equiv

variable {K : ℕ}

theorem red_natCast (j : ℕ) (hj : j ≤ K) (m : ℕ) : red j (m : ZMod (2 ^ K)) = (m : ZMod (2 ^ j)) := by
  have := red_intCast (K := K) j hj m; simpa using this

theorem red_sub (j : ℕ) (hj : j ≤ K) (x y : ZMod (2 ^ K)) : red j (x - y) = red j x - red j y := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  have hx : x = ((x.val : ℤ) : ZMod (2 ^ K)) := by simp
  have hy : y = ((y.val : ℤ) : ZMod (2 ^ K)) := by simp
  rw [hx, hy, ← Int.cast_sub, red_intCast j hj, red_intCast j hj, red_intCast j hj]; push_cast; ring

/-- The ball, as residues. -/
noncomputable def ballZ (n : ℕ) (β : ℝ) : Finset (ZMod (2 ^ K)) :=
  univ.filter (fun x => IsUnit x ∧ (wt ((n : ZMod (2 ^ K)) - x).val : ℝ) ≤ β * K)

theorem card_cls_ge (j : ℕ) (hj : j ≤ K) (x : ZMod (2 ^ K)) : 2 ^ (K - j) ≤ (cls j x).card := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  have hK : 2 ^ K = 2 ^ j * 2 ^ (K - j) := by rw [← pow_add]; congr 1; omega
  set a := x.val % 2 ^ j
  have ha : a < 2 ^ j := Nat.mod_lt _ (by positivity)
  have hlt : ∀ c < 2 ^ (K - j), a + 2 ^ j * c < 2 ^ K := by
    intro c hc
    have : 2 ^ j * c + 2 ^ j ≤ 2 ^ j * 2 ^ (K - j) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
    omega
  calc 2 ^ (K - j) = (range (2 ^ (K - j))).card := (Finset.card_range _).symm
    _ ≤ (cls j x).card := by
      apply Finset.card_le_card_of_injOn (fun c => ((a + 2 ^ j * c : ℕ) : ZMod (2 ^ K)))
      · intro c hc
        simp only [coe_range, Set.mem_Iio] at hc
        simp only [cls, coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter]
        rw [red_natCast j hj, red]
        rw [show ((x.val : ℤ) : ZMod (2 ^ j)) = ((x.val : ℕ) : ZMod (2 ^ j)) by push_cast; rfl,
          ZMod.natCast_eq_natCast_iff' _ _ (2 ^ j)]
        simp [a, Nat.add_mul_mod_self_left]
      · intro c hc c' hc' h
        simp only [coe_range, Set.mem_Iio] at hc hc'
        simp only at h
        have h1 := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt c hc), Nat.mod_eq_of_lt (hlt c' hc')] at h1
        have : 2 ^ j * c = 2 ^ j * c' := by omega
        exact Nat.eq_of_mul_eq_mul_left (by positivity) this

theorem card_cls_ball_le (n : ℕ) (β : ℝ) (j : ℕ) (hj : j ≤ K) (x : ZMod (2 ^ K)) :
    (cls j x ∩ ballZ n β).card ≤ ((range (2 ^ (K - j))).filter (fun h => (wt h : ℝ) ≤ β * K)).card := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  have hK : 2 ^ K = 2 ^ j * 2 ^ (K - j) := by rw [← pow_add]; congr 1; omega
  apply Finset.card_le_card_of_injOn (fun x' => ((n : ZMod (2 ^ K)) - x').val / 2 ^ j)
  · intro x' hx'
    simp only [coe_inter, Set.mem_inter_iff, Finset.mem_coe, ballZ, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx'
    simp only [coe_filter, mem_range, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter]
    set v := ((n : ZMod (2 ^ K)) - x').val
    have hv : v < 2 ^ K := ZMod.val_lt _
    refine ⟨?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hK]; exact hv
    · have h1 := wt_add_shift j (v % 2 ^ j) (v / 2 ^ j) (Nat.mod_lt _ (by positivity))
      rw [Nat.mod_add_div] at h1
      have : (wt (v / 2 ^ j) : ℝ) ≤ wt v := by exact_mod_cast (show wt (v / 2 ^ j) ≤ wt v by omega)
      linarith [hx'.2.2]
  · intro x' hx' x'' hx'' h
    simp only [coe_inter, Set.mem_inter_iff, Finset.mem_coe, cls, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx' hx''
    simp only at h
    set v' := ((n : ZMod (2 ^ K)) - x').val
    set v'' := ((n : ZMod (2 ^ K)) - x'').val
    have hred : red j ((n : ZMod (2 ^ K)) - x') = red j ((n : ZMod (2 ^ K)) - x'') := by
      rw [red_sub j hj, red_sub j hj, hx'.1, hx''.1]
    have hmod : v' % 2 ^ j = v'' % 2 ^ j := by
      unfold red at hred
      rw [show ((v' : ℤ) : ZMod (2 ^ j)) = ((v' : ℕ) : ZMod (2 ^ j)) by push_cast; rfl,
        show ((v'' : ℤ) : ZMod (2 ^ j)) = ((v'' : ℕ) : ZMod (2 ^ j)) by push_cast; rfl,
        ZMod.natCast_eq_natCast_iff' _ _ (2 ^ j)] at hred
      exact hred
    have hv : v' = v'' := by
      have := Nat.mod_add_div v' (2 ^ j); have := Nat.mod_add_div v'' (2 ^ j)
      rw [hmod, h] at *; omega
    have := ZMod.val_injective (2 ^ K) hv
    have := congrArg (fun z => (n : ZMod (2 ^ K)) - z) this
    simpa using this

/-- **The conditional expectation of the ball is small.** -/
theorem P_ball_le (n : ℕ) (β : ℝ) (j : ℕ) (hj : j ≤ K) (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (hδ₀2 : δ₀ ≤ 1 / 2)
    (hβ : β * K ≤ δ₀ * (K - j : ℕ)) (x : ZMod (2 ^ K)) :
    ‖Pj j (fun x' => if x' ∈ ballZ n β then (1 : ℂ) else 0) x‖ ≤ (2 : ℝ) ^ ((K - j : ℕ) * (H2 δ₀ - 1)) := by
  unfold Pj
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, norm_div, Complex.norm_natCast,
    Complex.norm_natCast]
  have hc : (2 : ℝ) ^ (K - j) ≤ (cls j x).card := by exact_mod_cast card_cls_ge j hj x
  have hfilt : (cls j x).filter (fun x' => x' ∈ ballZ n β) = cls j x ∩ ballZ n β := by
    ext z; simp
  rw [hfilt]
  have hb : ((cls j x ∩ ballZ n β).card : ℝ) ≤ (2 : ℝ) ^ ((K - j : ℕ) * H2 δ₀) := by
    have h1 : ((cls j x ∩ ballZ n β).card : ℝ) ≤
        (((range (2 ^ (K - j))).filter (fun h => (wt h : ℝ) ≤ β * K)).card : ℝ) := by
      exact_mod_cast card_cls_ball_le n β j hj x
    refine h1.trans (le_trans ?_ (strings_le (K - j) δ₀ hδ₀ hδ₀2))
    exact_mod_cast Finset.card_le_card (fun h hh => by
      simp only [mem_filter] at hh ⊢; exact ⟨hh.1, le_trans hh.2 hβ⟩)
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hc)]
  calc ((cls j x ∩ ballZ n β).card : ℝ) ≤ (2 : ℝ) ^ ((K - j : ℕ) * H2 δ₀) := hb
    _ = (2 : ℝ) ^ ((K - j : ℕ) * (H2 δ₀ - 1)) * (2 : ℝ) ^ (K - j) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ ((K - j : ℕ) * (H2 δ₀ - 1)) * (cls j x).card :=
        mul_le_mul_of_nonneg_left hc (by positivity)

end Erdos10.E2.WG

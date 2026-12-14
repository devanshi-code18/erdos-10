import E3.HeadSandwichLift
import E3.HeadSandwichInterval
import E3.HeadSandwichCells
import Mathlib.Data.ZMod.QuotientRing

/-!
# The prime-power blocks of a head period

The block decoder rounds a binary word to an interval index, then reverses its radix digits.
A constraint on the low digits is consequently a binary interval.
-/

namespace E3.HeadSandwich

open Finset

abbrev HeadBlock (K M : ℕ) := Fin K × {p : ℕ // p ∈ M.primeFactors}

abbrev blockD {K M : ℕ} (i : HeadBlock K M) : ℕ := i.2.val ^ M.factorization i.2.val

lemma block_prime {K M : ℕ} (i : HeadBlock K M) : i.2.val.Prime :=
  Nat.prime_of_mem_primeFactors i.2.property

lemma blockD_pos {K M : ℕ} (i : HeadBlock K M) : 0 < blockD i :=
  pow_pos (block_prime i).pos _

noncomputable def headWords (K M : ℕ) (i : HeadBlock K M) : ℕ :=
  Nat.clog 2 (8 * (Fintype.card (HeadBlock K M) + 1) * blockD i)

theorem headWords_budget {K M : ℕ} (i : HeadBlock K M) :
    8 * (Fintype.card (HeadBlock K M) + 1) * blockD i ≤ 2 ^ headWords K M i :=
  Nat.le_pow_clog (by decide) _

/-- The decoder for the reversed prime-power blocks. -/
noncomputable def headDecode (K M : ℕ) : BlockDecoder (headWords K M) (@blockD K M) :=
  fun i w => (digitRev (block_prime i).two_le (M.factorization i.2.val)).symm
    (roundIndex (blockD_pos i) (E3.HeadSandwichInterval.binaryEquiv (headWords K M i) w))

/-- The actual prime-power residue assignments of a tuple. -/
def headPoints {K M : ℕ} (a : Fin K → ℕ) : BlockPoints (@blockD K M) :=
  fun i => ⟨a i.1 % blockD i, Nat.mod_lt _ (blockD_pos i)⟩

/-- Exact Chinese-remainder coordinates of the complete model. -/
noncomputable def headEquiv (K M : ℕ) (hM : 0 < M) :
    (Fin K → Fin M) ≃ BlockPoints (@blockD K M) := by
  letI : NeZero M := ⟨hM.ne'⟩
  let one : Fin M ≃ ((p : M.primeFactors) → Fin (p.val ^ M.factorization p.val)) :=
    (ZMod.finEquiv M).toEquiv.trans <|
      (ZMod.equivPi M hM.ne').toEquiv.trans <| Equiv.piCongrRight fun p =>
        letI : NeZero (p.val ^ M.factorization p.val) :=
          ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
        (ZMod.finEquiv _).symm.toEquiv
  exact (Equiv.piCongrRight fun _ : Fin K => one).trans
    { toFun := fun f i => f i.1 i.2
      invFun := fun f i p => f (i,p)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma equivPi_natCast (M : ℕ) (hM : M ≠ 0) (p : M.primeFactors) (n : ℕ) :
    (ZMod.equivPi M hM (n : ZMod M)) p = (n : ZMod (p.val ^ M.factorization p.val)) := by
  rw [map_natCast]
  rfl

lemma headEquiv_eq_headPoints (K M : ℕ) (hM : 0 < M) (a : Fin K → Fin M) :
    headEquiv K M hM a = headPoints (fun i => (a i : ℕ)) := by
  classical
  letI : NeZero M := ⟨hM.ne'⟩
  funext i
  apply Fin.ext
  haveI : NeZero (blockD i) := ⟨(blockD_pos i).ne'⟩
  change (((ZMod.finEquiv (blockD i)).symm ((ZMod.equivPi M hM.ne')
    ((ZMod.finEquiv M) (a i.1)) i.2) : Fin (blockD i)) : ℕ) = a i.1 % blockD i
  have ha : (ZMod.finEquiv M) (a i.1) = ((a i.1 : ℕ) : ZMod M) := by
    apply ZMod.val_injective M
    rw [finEquiv_val, ZMod.val_natCast, Nat.mod_eq_of_lt (a i.1).isLt]
  rw [ha, equivPi_natCast]
  rw [← finEquiv_val (blockD i), RingEquiv.apply_symm_apply, ZMod.val_natCast]

/-- The lift of a block-constant function has the exact desired mean over the complete law. -/
lemma cplxMean_headPoints {K M : ℕ} (hM : 0 < M) (f : BlockPoints (@blockD K M) → ℝ) :
    MS.cplxMean K M (fun a => f (headPoints a)) = expectation uniform f := by
  unfold MS.cplxMean expectation uniform
  have hcard : Fintype.card (BlockPoints (@blockD K M)) = M ^ K := by
    rw [← Fintype.card_congr (headEquiv K M hM), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have he := Fintype.sum_equiv (headEquiv K M hM)
    (fun a : Fin K → Fin M => f (headPoints (fun i => (a i : ℕ)))) f
    (by intro a; rw [headEquiv_eq_headPoints])
  rw [he, hcard, Nat.cast_pow, ← Finset.mul_sum, inv_mul_eq_div]

lemma blockFiber_headDecode_card_ge {K M : ℕ} (i : HeadBlock K M) (z : Fin (blockD i)) :
    2 ^ headWords K M i / blockD i ≤ (blockFiber (headDecode K M) i z).card := by
  classical
  let eq := E3.HeadSandwichInterval.binaryEquiv (headWords K M i)
  let z' := digitRev (block_prime i).two_le (M.factorization i.2.val) z
  have hcard : (blockFiber (headDecode K M) i z).card =
      (univ.filter (fun y : Fin (2 ^ headWords K M i) => roundIndex (blockD_pos i) y = z')).card := by
    refine Finset.card_bij (fun x _ => eq x) ?_ ?_ ?_
    · intro x hx
      simp only [blockFiber, mem_filter, mem_univ, true_and] at hx ⊢
      change (digitRev (block_prime i).two_le _).symm (roundIndex (blockD_pos i) (eq x)) = z at hx
      simpa [z'] using congrArg (digitRev (block_prime i).two_le (M.factorization i.2.val)) hx
    · intro x _ y _ h; exact eq.injective h
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      refine ⟨eq.symm y, ?_, eq.apply_symm_apply y⟩
      rw [blockFiber, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      change (digitRev (block_prime i).two_le _).symm (roundIndex (blockD_pos i) (eq (eq.symm y))) = z
      rw [Equiv.apply_symm_apply, hy]
      exact Equiv.symm_apply_apply _ _
  rw [hcard]
  exact roundIndex_fiber_card_ge (N := 2 ^ headWords K M i) (blockD_pos i) z'

lemma headDecode_fiber_nonempty {K M : ℕ} (i : HeadBlock K M) (z : Fin (blockD i)) :
    (blockFiber (headDecode K M) i z).Nonempty := by
  apply Finset.card_pos.mp
  refine lt_of_lt_of_le ?_ (blockFiber_headDecode_card_ge i z)
  have hb : blockD i ≤ 8 * (Fintype.card (HeadBlock K M) + 1) * blockD i :=
    Nat.le_mul_of_pos_left _ (by positivity)
  exact Nat.div_pos (hb.trans (headWords_budget i)) (blockD_pos i)

/-- A fixed prefix of the reversed decoded block is a single interval in the original words. -/
lemma headDecode_prefix_clause {K M : ℕ} (i : HeadBlock K M) (z : Fin (blockD i))
    (j : ℕ) (hj : j ≤ M.factorization i.2.val) :
    ∃ A : DNF (Fin (headWords K M i)), A.card ≤ (headWords K M i + 1) ^ 2 ∧
      ∀ w, ((headDecode K M i w).val % i.2.val ^ j = z.val % i.2.val ^ j) ↔
        (∃ C ∈ A, ∀ l ∈ C, w l.1 = l.2) := by
  classical
  let p := i.2.val
  let v := M.factorization p
  let t := (digitRev (block_prime i).two_le v z).val / p ^ (v - j)
  let N := 2 ^ headWords K M i
  obtain ⟨A, hA, hDNF⟩ := E3.HeadSandwichInterval.exists_intervalDNF (headWords K M i)
    (roundCeil (t * N) (p ^ j)) (roundCeil ((t + 1) * N) (p ^ j))
  refine ⟨A, hA, fun w => ?_⟩
  rw [← hDNF]
  rw [mod_pow_eq_iff_digitRev_div_eq (block_prime i).two_le hj (headDecode K M i w) z]
  simp only [headDecode, Equiv.apply_symm_apply]
  change (roundIndex (blockD_pos i) (E3.HeadSandwichInterval.binaryEquiv _ w)).val / p ^ (v-j) = t ↔ _
  have hD : blockD i = p ^ (v-j) * p ^ j := by
    unfold blockD p v
    rw [← pow_add, Nat.sub_add_cancel hj]
  let r := p ^ (v-j)
  let s := p ^ j
  have hr : 0 < r := pow_pos (block_prime i).pos _
  have hs : 0 < s := pow_pos (block_prime i).pos _
  have q := roundIndex_prefix_eq_iff (N := N) hr hs (E3.HeadSandwichInterval.binaryEquiv _ w) t
  change (blockD i * (E3.HeadSandwichInterval.binaryEquiv _ w).val / N) / r = t ↔ _
  rw [hD]
  exact q

private noncomputable def headRho (K M : ℕ) : ℝ :=
  1 - 1 / (8 * ((Fintype.card (HeadBlock K M) : ℝ) + 1))

lemma headDecode_averaged_lift {K M : ℕ} (f : Bits (BitPositions (headWords K M)) → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    expectation uniform (fun u => liftValue (headDecode K M) u f) ≤ 2 * expectation fair f := by
  apply expectation_uniform_lift_le _ _ hf
  intro x
  let n := Fintype.card (HeadBlock K M)
  have hn : (0 : ℝ) ≤ n := by positivity
  have hden : (0 : ℝ) < 8 * ((n : ℝ) + 1) := by positivity
  have hfrac : (1 : ℝ) / (8 * ((n : ℝ) + 1)) ≤ 1 / 8 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  have hr : 0 < headRho K M := by unfold headRho; dsimp [n] at hfrac; linarith
  have hbern : (1 / 2 : ℝ) ≤ (headRho K M) ^ n := by
    have h := one_add_mul_le_pow (a := -(1 / (8 * ((n : ℝ) + 1)))) (by linarith : (-2 : ℝ) ≤ -_) n
    have hr' : (n : ℝ) * (1 / (8 * ((n : ℝ) + 1))) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_iff₀ hden]
      linarith
    have hpow : (1 + -(1 / (8 * ((n : ℝ) + 1)))) ^ n = (headRho K M) ^ n := by
      unfold headRho; rfl
    rw [hpow] at h
    linarith
  refine uniform_lift_dominated (headDecode K M) (headRho K M) hr blockD_pos ?_ hbern x
  intro i z
  have hword : Fintype.card (Bits (Fin (headWords K M i))) = 2 ^ headWords K M i := by
    rw [Fintype.card_congr (E3.HeadSandwichInterval.binaryEquiv _), Fintype.card_fin]
  rw [hword]
  let N : ℕ := 2 ^ headWords K M i
  let D : ℕ := blockD i
  have hD : 0 < D := blockD_pos i
  have hug := headWords_budget i
  change 8 * (n + 1) * D ≤ N at hug
  have hugR : (8 : ℝ) * ((n : ℝ) + 1) * D ≤ N := by exact_mod_cast hug
  have hsmall : (D : ℝ) ≤ (N : ℝ) / (8 * ((n : ℝ) + 1)) := by
    rw [le_div_iff₀ hden]; nlinarith
  have hmod : ((N % D : ℕ) : ℝ) < D := by exact_mod_cast Nat.mod_lt N hD
  have hdiv : ((N % D : ℕ) : ℝ) + (D : ℝ) * (N / D : ℕ) = N := by exact_mod_cast Nat.mod_add_div N D
  have hF : ((N / D : ℕ) : ℝ) ≤ ((blockFiber (headDecode K M) i z).card : ℝ) := by
    exact_mod_cast blockFiber_headDecode_card_ge i z
  have hD' : (0 : ℝ) ≤ D := by positivity
  have hF' := mul_le_mul_of_nonneg_left hF hD'
  change (1 - 1 / (8 * ((n : ℝ) + 1))) * (N : ℝ) ≤ _
  calc
    _ = (N : ℝ) - (N : ℝ) / (8 * ((n : ℝ) + 1)) := by ring
    _ ≤ (N : ℝ) - D := sub_le_sub_left hsmall _
    _ ≤ (D : ℝ) * ((N / D : ℕ) : ℝ) := by linarith
    _ ≤ _ := hF'

lemma blockD_dvd {K M : ℕ} (i : HeadBlock K M) : blockD i ∣ M := Nat.ordProj_dvd _ _

open Classical in
/-- Exponent modulus of a lifted Walsh character, independently in each coordinate. -/
noncomputable def charMod {K M : ℕ} (s : Finset (BitPositions (headWords K M))) (j : Fin K) : ℕ :=
  ((s.image Sigma.fst).filter (fun i => i.1 = j)).lcm blockD

lemma charMod_dvd {K M : ℕ} (s : Finset (BitPositions (headWords K M))) (j : Fin K) :
    charMod s j ∣ M := by
  classical
  unfold charMod
  exact Finset.lcm_dvd (fun i _ => blockD_dvd i)

lemma charMod_pos {K M : ℕ} (hM : 0 < M) (s : Finset (BitPositions (headWords K M))) (j : Fin K) :
    0 < charMod s j := Nat.pos_of_dvd_of_pos (charMod_dvd s j) hM

lemma charMod_le {K M Z : ℕ} (hZ : 1 ≤ Z) (hD : ∀ i : HeadBlock K M, blockD i ≤ Z)
    (s : Finset (BitPositions (headWords K M))) (j : Fin K) : charMod s j ≤ Z ^ s.card := by
  classical
  let sr := (s.image Sigma.fst).filter (fun i => i.1 = j)
  have hp : 0 < ∏ i ∈ sr, blockD i := prod_pos (fun i _ => blockD_pos i)
  have hc : sr.card ≤ s.card := (Finset.card_filter_le _ _).trans Finset.card_image_le
  calc
    charMod s j ≤ ∏ i ∈ sr, blockD i := Nat.le_of_dvd hp (Finset.lcm_dvd (fun i hi => dvd_prod_of_mem blockD hi))
    _ ≤ ∏ _ ∈ sr, Z := prod_le_prod' (fun i _ => hD i)
    _ = Z ^ sr.card := Finset.prod_const _
    _ ≤ Z ^ s.card := pow_le_pow_right₀ hZ hc

/-- Lifted Walsh characters are bounded periodic functions, in the exact CRT residues. -/
noncomputable def headChar {K M : ℕ} (s : Finset (BitPositions (headWords K M))) (a : Fin K → ℕ) : ℝ :=
  liftValue (headDecode K M) (headPoints a) (walsh s)

lemma headChar_bound {K M : ℕ} (s : Finset (BitPositions (headWords K M))) (a : Fin K → ℕ) :
    |headChar s a| ≤ 1 :=
  abs_liftValue_le_one _ _ _ (fun i => headDecode_fiber_nonempty i _) (fun x => (abs_walsh s x).le)

lemma headChar_periodic {K M : ℕ} (s : Finset (BitPositions (headWords K M))) :
    Periodic (charMod s) (headChar s) := by
  classical
  intro a b h
  apply liftValue_walsh_congr _ s headDecode_fiber_nonempty
  intro i hi
  apply Fin.ext
  have hd : blockD i ∣ charMod s i.1 := Finset.dvd_lcm (by simp [hi])
  change a i.1 % blockD i = b i.1 % blockD i
  rw [← Nat.mod_mod_of_dvd (a i.1) hd, ← Nat.mod_mod_of_dvd (b i.1) hd]
  exact congrArg (fun k => k % blockD i) (congrFun h i.1)

end E3.HeadSandwich

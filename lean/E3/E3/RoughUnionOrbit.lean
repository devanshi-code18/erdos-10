import E3.HeadSandwichInsert
import E3.HeadConv
import E3.HUIter

/-!
# Complete and finite progression means in the rough-remainder argument

The exact relative-period mean is a function of the initial exponents modulo `gcd(d,M)`.
The finite progression mean need not have that property. We first transport it to the exact
relative-period mean, then apply a density bound to that mean alone.
-/

namespace E3.RoughUnion

open Finset HeadSandwich

/-- Relative exponent period associated to an absolute period `d` and step `M`. -/
def relPeriod (d M : ℕ) : ℕ := d / Nat.gcd d M

lemma relPeriod_pos {d M : ℕ} (hd : 0 < d) : 0 < relPeriod d M := by
  unfold relPeriod
  have hg : 0 < Nat.gcd d M := Nat.gcd_pos_of_pos_left M hd
  exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d M)) hg

lemma dvd_mul_relPeriod (d M : ℕ) : d ∣ M * relPeriod d M := by
  unfold relPeriod
  rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_left d M), mul_comm M d,
    Nat.mul_div_assoc _ (Nat.gcd_dvd_right d M)]
  exact dvd_mul_right _ _

/-- A tuple in an arithmetic progression with starting exponents `β` and step `M`. -/
def onProgression {K : ℕ} (M s : ℕ) (β j : Fin K → ℕ) : Fin K → ℕ :=
  fun i => s + β i + M * j i

lemma progression_periodic {K d M s : ℕ} {f : (Fin K → ℕ) → ℝ}
    (hf : Periodic (fun _ : Fin K => d) f) (β : Fin K → ℕ) :
    Periodic (fun _ : Fin K => relPeriod d M) (fun j => f (onProgression M s β j)) := by
  have hd := dvd_mul_relPeriod d M
  intro j j' h
  apply hf
  funext i
  have he : j i % relPeriod d M = j' i % relPeriod d M := congrFun h i
  have hj : j i ≡ j' i [MOD relPeriod d M] := he
  have hm := (hj.mul_left' M).of_dvd hd
  exact hm.add_left (s + β i)

/-- Averaging over a finite progression differs from averaging over one relative period by the
usual coordinatewise residue-counting bound. -/
theorem progression_transport {K d M s J : ℕ} (hJ : 0 < J) (hd : 0 < d)
    {f : (Fin K → ℕ) → ℝ} (hf : Periodic (fun _ : Fin K => d) f) (hbounded : ∀ x, |f x| ≤ 1)
    (β : Fin K → ℕ) :
    |MS.cplxMean K J (fun j => f (onProgression M s β j)) -
      MS.cplxMean K (relPeriod d M) (fun j => f (onProgression M s β j))| ≤
      2 * (K : ℝ) * relPeriod d M / J := by
  rw [← boxMean_eq_cplxMean K J]
  have hr : 0 < relPeriod d M := relPeriod_pos hd
  exact box_complete_abs hJ hr (fun _ => relPeriod d M) (fun _ => hr) (fun _ => le_rfl)
    (fun _ => dvd_refl _) (progression_periodic hf β) (fun j => hbounded _)

/-- Addition by a fixed natural number permutes a full set of residues. -/
noncomputable def shiftFin (T : ℕ) (hT : 0 < T) (n : ℕ) : Fin T ≃ Fin T := by
  letI : NeZero T := ⟨hT.ne'⟩
  exact (ZMod.finEquiv T).toEquiv.trans <|
    (Equiv.addRight (n : ZMod T)).trans (ZMod.finEquiv T).symm.toEquiv

lemma shiftFin_value (T : ℕ) (hT : 0 < T) (n : ℕ) (u : Fin T) :
    (shiftFin T hT n u).val = (u.val + n) % T := by
  letI : NeZero T := ⟨hT.ne'⟩
  have h (a : Fin T) : (ZMod.finEquiv T) a = (a.val : ZMod T) := by
    apply ZMod.val_injective T
    rw [finEquiv_val, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]
  rw [← finEquiv_val T]
  change ((ZMod.finEquiv T) ((ZMod.finEquiv T).symm ((ZMod.finEquiv T) u + (n : ZMod T)))).val = _
  rw [RingEquiv.apply_symm_apply, h, ← Nat.cast_add, ZMod.val_natCast]

/-- Compatible starting residues give the exact same average over a full relative period. -/
theorem exactProgression_dependsOn_gcd {K d M s : ℕ} (hM : 0 < M) (hd : 0 < d)
    {f : (Fin K → ℕ) → ℝ} (hf : Periodic (fun _ : Fin K => d) f)
    (β β' : Fin K → Fin M) (hβ : ∀ i, (β i).val % Nat.gcd d M = (β' i).val % Nat.gcd d M) :
    MS.cplxMean K (relPeriod d M) (fun j => f (onProgression M s (fun i => (β i).val) j)) =
    MS.cplxMean K (relPeriod d M) (fun j => f (onProgression M s (fun i => (β' i).val) j)) := by
  classical
  let T := relPeriod d M
  have hT : 0 < T := relPeriod_pos hd
  have hb (i : Fin K) : (β' i).val ≡ (β i).val [MOD Nat.gcd M d] := by
    rw [Nat.gcd_comm]
    exact (hβ i).symm
  let c (i : Fin K) : ℕ := (Nat.chineseRemainder' (hb i)).val
  have hc₁ (i : Fin K) : c i % M = (β' i).val := by
    have h : c i ≡ (β' i).val [MOD M] := (Nat.chineseRemainder' (hb i)).property.1
    exact (show c i % M = (β' i).val % M from h).trans (Nat.mod_eq_of_lt (β' i).isLt)
  have hc₂ (i : Fin K) : c i ≡ (β i).val [MOD d] := (Nat.chineseRemainder' (hb i)).property.2
  have hc (i : Fin K) : (β' i).val + M * (c i / M) = c i := by rw [← hc₁ i, Nat.mod_add_div]
  let e : (Fin K → Fin T) ≃ (Fin K → Fin T) := Equiv.piCongrRight (fun i => shiftFin T hT (c i / M))
  unfold MS.cplxMean
  congr 1
  apply Fintype.sum_equiv e _ _
  intro j
  apply hf
  funext i
  have hval : ((e j) i).val = (((j i).val + c i / M) % T) := shiftFin_value T hT _ (j i)
  have hstep : M * ((e j) i).val ≡ M * ((j i).val + c i / M) [MOD d] := by
    apply Nat.ModEq.of_dvd (dvd_mul_relPeriod d M)
    apply Nat.ModEq.mul_left'
    change ((e j) i).val % T = ((j i).val + c i / M) % T
    rw [hval, Nat.mod_mod]
  have hβ' : s + (β i).val + M * (j i).val ≡ s + c i + M * (j i).val [MOD d] :=
    (hc₂ i).symm.add_left s |>.add_right _
  have hnorm : s + (β' i).val + M * ((j i).val + c i / M) =
      s + c i + M * (j i).val := by
    rw [Nat.mul_add]
    calc
      _ = s + ((β' i).val + M * (c i / M)) + M * (j i).val := by ring
      _ = _ := by rw [hc i]
  exact hβ'.trans (hnorm ▸ hstep.symm.add_left (s + (β' i).val))

/-- Exact uniform mixing of a residue representative and a quotient coordinate. -/
def quotientRemainderEquiv (M T : ℕ) (hM : 0 < M) : Fin M × Fin T ≃ Fin (M*T) where
  toFun a := ⟨a.1.val + M * a.2.val, by
    calc
      _ < M + M * a.2.val := Nat.add_lt_add_right a.1.isLt _
      _ = M*(a.2.val+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ a.2.isLt⟩
  invFun x := (⟨x.val % M, Nat.mod_lt _ hM⟩,⟨x.val / M, (Nat.div_lt_iff_lt_mul hM).2 (by simpa [mul_comm] using x.isLt)⟩)
  left_inv a := by
    apply Prod.ext <;> apply Fin.ext
    · change (a.1.val + M * a.2.val) % M = a.1.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.1.isLt]
    · change (a.1.val + M * a.2.val) / M = a.2.val
      rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt a.1.isLt, zero_add]
  right_inv a := Fin.ext (Nat.mod_add_div _ _)

def progressionEquiv (K M T : ℕ) (hM : 0 < M) :
    ((Fin K → Fin M) × (Fin K → Fin T)) ≃ (Fin K → Fin (M*T)) :=
  { toFun := fun a i => quotientRemainderEquiv M T hM (a.1 i,a.2 i)
    invFun := fun a => (fun i => ((quotientRemainderEquiv M T hM).symm (a i)).1,
      fun i => ((quotientRemainderEquiv M T hM).symm (a i)).2)
    left_inv := by
      intro a; apply Prod.ext <;> funext i
      · exact congrArg Prod.fst ((quotientRemainderEquiv M T hM).symm_apply_apply (a.1 i,a.2 i))
      · exact congrArg Prod.snd ((quotientRemainderEquiv M T hM).symm_apply_apply (a.1 i,a.2 i))
    right_inv := by intro a; funext i; exact (quotientRemainderEquiv M T hM).apply_symm_apply (a i) }

/-- Averaging uniformly over both progression coordinates is exactly the whole translated box. -/
theorem progression_uniform {K M T s : ℕ} (hM : 0 < M) (f : (Fin K → ℕ) → ℝ) :
    MS.cplxMean K M (fun β => MS.cplxMean K T (fun j => f (onProgression M s β j))) =
    MS.cplxMean K (M*T) (fun x => f (fun i => s+x i)) := by
  unfold MS.cplxMean
  rw [← Finset.sum_div, div_div, ← mul_pow, ← Nat.cast_mul, Nat.mul_comm T M]
  apply congrArg (fun v : ℝ => v / ((M*T:ℕ):ℝ)^K)
  let F (a : (Fin K → Fin M) × (Fin K → Fin T)) : ℝ :=
    f (onProgression M s (fun i => (a.1 i).val) (fun i => (a.2 i).val))
  change (∑ b : Fin K → Fin M, ∑ j : Fin K → Fin T, F (b,j)) = _
  rw [← Fintype.sum_prod_type F]
  exact Fintype.sum_equiv (progressionEquiv K M T hM) _ _ (fun a => by
    unfold F
    congr 1
    funext i
    simp only [onProgression,progressionEquiv,quotientRemainderEquiv,Equiv.coe_fn_mk,add_assoc])

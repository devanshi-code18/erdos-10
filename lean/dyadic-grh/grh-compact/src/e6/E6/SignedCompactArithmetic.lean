import E6.SignedFrozenCenters
import E6.Actual
import E6.Delta10.HeadId

/-! # Arithmetic limits of the frozen compact-core centers -/

namespace Erdos10.Explicit.Signed

open Finset Filter Erdos10.Variance Erdos10.Delta10
open scoped Classical Topology

noncomputable section

/-- The periodic orbit average at an odd denominator, or its odd projection at an even one. -/
def centerLimit (u : ℕ × ℕ) : ℂ :=
  if Odd u.1 then phi u.1 (u.2 : ZMod u.1)
  else phi (u.1 / 2) (u.2 : ZMod (u.1 / 2))

/-- The local contribution for an odd squarefree denominator other than one. -/
def compactLocal (g : ℂ → ℝ) (e : ℕ) : ℝ :=
  if Odd e ∧ Squarefree e ∧ 1 < e then
    cc e * ∑ b ∈ (range e).filter (fun b => Nat.Coprime b e), g (phi e (b : ZMod e))
  else 0

private lemma even_squarefree_projection {q : ℕ} (hq : Squarefree q) (hn : ¬ Odd q) :
    2 * (q / 2) = q ∧ Odd (q / 2) ∧ Squarefree (q / 2) := by
  have hm : q % 2 ≠ 1 := fun h => hn (Nat.odd_iff.mpr h)
  have he : 2 * (q / 2) = q := by omega
  have ht : Squarefree (2 * (q / 2)) := by simpa only [he] using hq
  have hs := Nat.squarefree_mul_iff.mp ht
  exact ⟨he, Nat.coprime_two_left.mp hs.1, hs.2.2⟩

private lemma dyadic_eq_Vr (L : ℕ) (x : ℝ) : dyadic L x = Vr L (2 * x) := by
  unfold dyadic Vr
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [phase_eq_ex']
  change Erdos10.Delta10.ex (((2 ^ (i + 1) : ℕ) : ℝ) * x) = _
  congr 1
  rw [Nat.cast_pow, pow_succ]
  push_cast
  ring

private lemma Vr_eq_phiT (e L b : ℕ) [NeZero e] :
    Vr L ((b : ℝ) / e) = phiT e L (b : ZMod e) := (Vb_eq_Vr e L b).symm

/-- The same full-length average used by the unconditional prefix converges at any fixed
squarefree reduced center. The power of two from the starting index cancels the even factor. -/
theorem tendsto_center_dyadic {Q : ℕ} {u : ℕ × ℕ} (_hu : u ∈ centersAt Q)
    (hsq : Squarefree u.1) :
    Tendsto (fun L : ℕ => dyadic L (center u)) atTop (𝓝 (centerLimit u)) := by
  rcases u with ⟨q, b⟩
  by_cases hodd : Odd q
  · have : NeZero q := ⟨hsq.ne_zero⟩
    have hmul : ((2 * b : ℕ) : ZMod q) = (b : ZMod q) * 2 ^ 1 := by push_cast; ring
    have h := tendsto_phiT hodd ((2 * b : ℕ) : ZMod q)
    rw [hmul, phi_mul_two_pow, ← hmul] at h
    rw [centerLimit, Prod.fst, ite_eq_left hodd]
    refine h.congr fun L => ?_
    rw [dyadic_eq_Vr]
    change phiT q L (((2 * b : ℕ) : ZMod q)) = Vr L (2 * ((b : ℝ) / q))
    rw [← Vr_eq_phiT]
    congr 1
    push_cast
    ring
  · obtain ⟨he, ho, hs⟩ := even_squarefree_projection hsq hodd
    have : NeZero (q / 2) := ⟨hs.ne_zero⟩
    rw [centerLimit, Prod.fst, ite_eq_right hodd]
    refine (tendsto_phiT ho (b : ZMod (q / 2))).congr fun L => ?_
    rw [dyadic_eq_Vr, ← Vr_eq_phiT]
    congr 1
    change (b : ℝ) / ((q / 2 : ℕ) : ℝ) = 2 * ((b : ℝ) / q)
    have hc : 2 * ((q / 2 : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast he
    rw [← hc]
    ring

/-- Every squarefree center limit is in the closed unit disk. -/
theorem norm_centerLimit_le_one {Q : ℕ} {u : ℕ × ℕ} (_hu : u ∈ centersAt Q)
    (hsq : Squarefree u.1) : ‖centerLimit u‖ ≤ 1 := by
  unfold centerLimit
  split_ifs with ho
  · exact norm_phi_le_one ho _
  · exact norm_phi_le_one (even_squarefree_projection hsq ho).2.1 _

private lemma phi_modulus_one (ξ : ZMod 1) : phi 1 ξ = 1 := by
  have ho : ordTwo 1 = 1 := by
    rw [ordTwo, show (2 : ZMod 1) = 1 from Subsingleton.elim _ _, orderOf_one]
  have he : ∀ z : ZMod 1, ee 1 z = 1 := by
    intro z
    rw [show z = 0 from Subsingleton.elim _ _]
    simp [ee]
  rw [phi, ho]
  simp [he]

@[simp] theorem centerLimit_one (b : ℕ) : centerLimit (1, b) = 1 := by
  rw [centerLimit, Prod.fst, ite_eq_left (by decide : Odd (1 : ℕ))]
  exact phi_modulus_one _

@[simp] theorem centerLimit_two (b : ℕ) : centerLimit (2, b) = 1 := by
  simp only [centerLimit, ite_eq_right (by decide : ¬ Odd (2 : ℕ))]
  have h : ∀ e : ℕ, e = 1 → ∀ ξ : ZMod e, phi e ξ = 1 := by
    rintro e rfl ξ
    exact phi_modulus_one ξ
  exact h (2 / 2) (by decide) _

private def oddLift (e a : ℕ) : ℕ := if Odd a then a else a + e

private lemma coprime_mod_iff (b e : ℕ) : Nat.Coprime (b % e) e ↔ Nat.Coprime b e := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm e b]

private lemma coprime_double_iff (b e : ℕ) : Nat.Coprime b (2 * e) ↔ Odd b ∧ Nat.Coprime b e := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right]

private lemma oddLift_mod {e a : ℕ} (ha : a < e) : oddLift e a % e = a := by
  unfold oddLift
  split_ifs
  · exact Nat.mod_eq_of_lt ha
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma oddLift_of_mod {e b : ℕ} (he : Odd e) (hb : b < 2 * e) (ho : Odd b) :
    oddLift e (b % e) = b := by
  by_cases h : b < e
  · simp [oddLift, Nat.mod_eq_of_lt h, ho]
  · have hdecomp : b - e + e = b := by omega
    have hmod : b % e = b - e := by
      calc
        _ = (b - e + e) % e := congrArg (· % e) hdecomp.symm
        _ = _ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : b - e < e)]
    have hn : ¬ Odd (b - e) := by
      rw [Nat.odd_iff] at he ho ⊢
      omega
    simpa [oddLift, hmod, hn] using hdecomp

/-- Projection modulo an odd `e` identifies primitive residues modulo `2e` with
primitive residues modulo `e`. The inverse chooses the odd lift of each residue. -/
theorem sum_even_reduced_projection {e : ℕ} (he : Odd e) (f : ZMod e → ℝ) :
    (∑ b ∈ (range (2 * e)).filter (fun b => Nat.Coprime b (2 * e)), f (b : ZMod e)) =
      ∑ a ∈ (range e).filter (fun a => Nat.Coprime a e), f (a : ZMod e) := by
  have hepos : 0 < e := by rw [Nat.odd_iff] at he; omega
  refine sum_nbij' (fun b => b % e) (oddLift e) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    have hc := (coprime_double_iff ..).1 (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hepos), (coprime_mod_iff ..).2 hc.2⟩
  · intro a ha
    obtain ⟨ha, hc⟩ := mem_filter.mp ha
    have hae := mem_range.mp ha
    have hlt : oddLift e a < 2 * e := by unfold oddLift; split_ifs <;> omega
    have ho : Odd (oddLift e a) := by
      unfold oddLift
      split_ifs with h
      · exact h
      · rw [Nat.odd_iff] at he h ⊢
        omega
    have hc' : Nat.Coprime (oddLift e a) e := by
      rw [← coprime_mod_iff, oddLift_mod hae]
      exact hc
    exact mem_filter.mpr ⟨mem_range.mpr hlt, (coprime_double_iff ..).2 ⟨ho, hc'⟩⟩
  · intro b hb
    exact oddLift_of_mod he (mem_range.mp (mem_filter.mp hb).1)
      ((coprime_double_iff ..).1 (mem_filter.mp hb).2).1
  · intro a ha
    exact oddLift_mod (mem_range.mp (mem_filter.mp ha).1)
  · intro b _
    rw [ZMod.natCast_mod]

/-- The exact finite contribution of one denominator. -/
def compactDenTerm (g : ℂ → ℝ) (q : ℕ) : ℝ :=
  ∑ b ∈ (range (q + 1)).filter (fun b => Nat.Coprime b q),
    cellWeight (q, b) * denSize (q, b) * g (centerLimit (q, b))

private lemma cellWeight_squarefree {q b : ℕ} (hs : Squarefree q) :
    cellWeight (q, b) = cc q := by
  have hμ : (ArithmeticFunction.moebius q : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs
  change ‖arcCoeff q‖ ^ 2 = cc q
  rw [arcCoeff, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    div_pow, hμ, one_div, cc_eq_totient hs]

private lemma compactDenTerm_zero_of_not_squarefree (g : ℂ → ℝ) {q : ℕ}
    (hq : ¬ Squarefree q) : compactDenTerm g q = 0 := by
  simp [compactDenTerm, cellWeight, arcCoeff, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]

/-- The two denominator-one half cells contribute exactly one copy of `g 1`. -/
@[simp] theorem compactDenTerm_one (g : ℂ → ℝ) : compactDenTerm g 1 = g 1 := by
  unfold compactDenTerm
  rw [centers_one, sum_insert (by decide), sum_singleton]
  norm_num [denSize, cellWeight, arcCoeff_one]
  ring

/-- At an odd denominator `q > 1`, the finite center term is exactly the local term. -/
theorem compactDenTerm_odd (g : ℂ → ℝ) {q : ℕ} (ho : Odd q) (hq : 1 < q) :
    compactDenTerm g q = compactLocal g q := by
  by_cases hsq : Squarefree q
  · rw [compactDenTerm, centers_b_eq_cop hq, compactLocal, ite_eq_left ⟨ho, hsq, hq⟩, mul_sum]
    apply sum_congr rfl
    intro b _
    rw [cellWeight_squarefree hsq]
    simp [denSize, hq.ne', centerLimit, ho]
  · rw [compactDenTerm_zero_of_not_squarefree g hsq, compactLocal]
    simp [hsq]

private lemma centerLimit_double (e b : ℕ) : centerLimit (2 * e, b) = phi e (b : ZMod e) := by
  have hn : ¬ Odd (2 * e) := by rw [Nat.odd_iff]; omega
  simp only [centerLimit, ite_eq_right hn]
  exact congrArg (fun d : ℕ => phi d (b : ZMod d)) (by omega : 2 * e / 2 = e)

/-- A squarefree doubled odd denominator contributes one copy of its odd local term;
its `e = 1` case is the whole denominator-two cell. -/
theorem compactDenTerm_two_mul (g : ℂ → ℝ) {e : ℕ} (ho : Odd e) (hs : Squarefree e) :
    compactDenTerm g (2 * e) = if e = 1 then g 1 else compactLocal g e := by
  have he : 0 < e := Nat.pos_of_ne_zero hs.ne_zero
  have hd : 1 < 2 * e := by omega
  have hsq : Squarefree (2 * e) := (Nat.squarefree_mul (Nat.coprime_two_left.mpr ho)).2
    ⟨Nat.prime_two.squarefree, hs⟩
  have htot : Nat.totient (2 * e) = Nat.totient e := by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr ho)]
    norm_num
  have hcc : cc (2 * e) = cc e := by rw [cc_eq_totient hsq, cc_eq_totient hs, htot]
  have hf : compactDenTerm g (2 * e) =
      cc e * ∑ a ∈ (range e).filter (fun a => Nat.Coprime a e), g (phi e (a : ZMod e)) := by
    rw [compactDenTerm, centers_b_eq_cop hd]
    simp only [cellWeight_squarefree hsq, denSize, ite_eq_right hd.ne', mul_one,
      centerLimit_double, hcc, ← mul_sum]
    rw [Erdos10.GRH.cop, sum_even_reduced_projection ho (fun z => g (phi e z))]
  rw [hf]
  by_cases h : e = 1
  · subst e
    have hc : cc 1 = 1 := by rw [cc_eq_totient squarefree_one]; norm_num
    simp [hc, phi_modulus_one]
  · have hgt : 1 < e := by omega
    simp [compactLocal, ho, hs, hgt, h]

private lemma not_odd_double {q : ℕ} (h : ¬ Odd q) : 2 * (q / 2) = q := by
  rw [Nat.odd_iff] at h
  omega

private lemma compactDenTerm_split (g : ℂ → ℝ) {q : ℕ} (hq : 1 ≤ q) :
    compactDenTerm g q = (if q = 1 then g 1 else 0) + (if q = 2 then g 1 else 0) +
      compactLocal g q + (if ¬ Odd q then compactLocal g (q / 2) else 0) := by
  by_cases h₁ : q = 1
  · subst q
    simp [compactLocal, show Odd (1 : ℕ) by decide]
  by_cases h₂ : q = 2
  · subst q
    have ht := compactDenTerm_two_mul g (e := 1) (by decide) squarefree_one
    norm_num at ht
    simpa [compactLocal, show ¬ Odd (2 : ℕ) by decide] using ht
  by_cases ho : Odd q
  · rw [compactDenTerm_odd g ho (by omega)]
    simp [h₁, h₂, ho]
  have hd := not_odd_double ho
  have he₁ : q / 2 ≠ 1 := by omega
  by_cases hsq : Squarefree q
  · obtain ⟨_, heo, hes⟩ := even_squarefree_projection hsq ho
    have hf := compactDenTerm_two_mul g heo hes
    rw [hd, ite_eq_right he₁] at hf
    simpa [h₁, h₂, ho, compactLocal] using hf
  · rw [compactDenTerm_zero_of_not_squarefree g hsq]
    have hz : compactLocal g (q / 2) = 0 := by
      unfold compactLocal
      refine ite_eq_right fun he => hsq ?_
      rw [← hd]
      exact (Nat.squarefree_mul (Nat.coprime_two_left.mpr he.1)).2
        ⟨Nat.prime_two.squarefree, he.2.1⟩
    have hq₀ : compactLocal g q = 0 := by simp [compactLocal, ho]
    simp [h₁, h₂, ho, hz, hq₀]

private lemma sum_doubled_prefix (f : ℕ → ℝ) (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, if ¬ Odd q then f (q / 2) else 0) = ∑ e ∈ Icc 1 (Q / 2), f e := by
  rw [← sum_filter]
  refine sum_nbij' (fun q => q / 2) (fun e => 2 * e) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨h, hpar⟩ := mem_filter.mp hq
    have hd := not_odd_double hpar
    obtain ⟨hl, hh⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro e he
    obtain ⟨hl, hh⟩ := mem_Icc.mp he
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.odd_iff]
    omega
  · exact fun q hq => not_odd_double (mem_filter.mp hq).2
  · intro e _; omega
  · intros; rfl

/-- Exact finite decomposition: the odd and even copies have cutoffs `Q` and `Q/2`.
The two terms `g 1` enter at their respective denominators, so this also covers `Q < 2`. -/
theorem frozen_center_sum_eq (g : ℂ → ℝ) (Q : ℕ) :
    (∑ u ∈ centersAt Q, cellWeight u * denSize u * g (centerLimit u)) =
      (if 1 ≤ Q then g 1 else 0) + (if 2 ≤ Q then g 1 else 0) +
        (∑ e ∈ Icc 1 Q, compactLocal g e) + (∑ e ∈ Icc 1 (Q / 2), compactLocal g e) := by
  rw [sum_centersAt]
  change (∑ q ∈ Icc 1 Q, compactDenTerm g q) = _
  rw [sum_congr rfl (fun _ hq => compactDenTerm_split g (mem_Icc.mp hq).1)]
  simp only [sum_add_distrib, sum_ite_eq', mem_Icc, le_refl, show 1 ≤ (2 : ℕ) by decide, true_and]
  rw [sum_doubled_prefix]

private lemma compactLocal_partial_tendsto (g : ℂ → ℝ) (hg : Summable (compactLocal g)) :
    Tendsto (fun Q : ℕ => ∑ e ∈ Icc 1 Q, compactLocal g e) atTop
      (𝓝 (∑' e, compactLocal g e)) := by
  have hsucc : Tendsto (fun Q : ℕ => Q + 1) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun Q hQ => by omega
  refine (hg.hasSum.tendsto_sum_nat.comp hsucc).congr fun Q => ?_
  have he : range (Q + 1) = insert 0 (Icc 1 Q) := by
    ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
  change (∑ e ∈ range (Q + 1), compactLocal g e) = _
  rw [he, sum_insert (by simp)]
  simp [compactLocal]

/-- The frozen center arithmetic sum is the odd squarefree series counted twice,
including one copy of `g 1` from each of the first two denominators. -/
theorem tendsto_frozen_center_sum (g : ℂ → ℝ) (hg : Summable (compactLocal g)) :
    Tendsto (fun Q : ℕ => ∑ u ∈ centersAt Q, cellWeight u * denSize u * g (centerLimit u))
      atTop (𝓝 (2 * (g 1 + ∑' e, compactLocal g e))) := by
  have hhalf : Tendsto (fun Q : ℕ => Q / 2) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (2 * n)).mono fun Q hQ => by omega
  have hmain := compactLocal_partial_tendsto g hg
  have ht := ((tendsto_const_nhds (x := g 1 + g 1)).add hmain).add (hmain.comp hhalf)
  have hlimit : g 1 + g 1 + (∑' e, compactLocal g e) + (∑' e, compactLocal g e) =
      2 * (g 1 + ∑' e, compactLocal g e) := by ring
  rw [hlimit] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with Q hQ
  simpa [show 1 ≤ Q by omega, hQ] using (frozen_center_sum_eq g Q).symm

end
end Erdos10.Explicit.Signed

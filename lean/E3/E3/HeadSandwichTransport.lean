import E3.HeadDimOne
import E3.MSnatPieces
import E3.NCKPoint

/-!
# The head sandwich: finite box transport

This file compares normalized counting in a finite interval with complete residue counting,
for functions with a possibly different period in each exponent coordinate.
-/

namespace E3.HeadSandwich

open Finset

/-- Representatives of residue tuples with different coordinate moduli. -/
def residues {K : ℕ} (M : Fin K → ℕ) : Finset (Fin K → ℕ) :=
  Fintype.piFinset (fun i => range (M i))

/-- The fiber of one residue tuple in the exponent box. -/
def fiber {K : ℕ} (E : ℕ) (M c : Fin K → ℕ) : Finset (Fin K → ℕ) :=
  Fintype.piFinset (fun i => prog E (M i) (c i))

/-- Coordinatewise reduction. -/
def reduce {K : ℕ} (M a : Fin K → ℕ) : Fin K → ℕ := fun i => a i % M i

lemma reduce_mem {K : ℕ} (M : Fin K → ℕ) (hM : ∀ i, 0 < M i) (a : Fin K → ℕ) :
    reduce M a ∈ residues M := by
  simp only [residues, Fintype.mem_piFinset, mem_range, reduce]
  exact fun i => Nat.mod_lt _ (hM i)

lemma mem_fiber {K E : ℕ} {M c : Fin K → ℕ} (hM : ∀ i, 0 < M i) (hc : c ∈ residues M)
    (a : Fin K → ℕ) : a ∈ fiber E M c ↔ a ∈ box K E ∧ reduce M a = c := by
  simp only [residues, Fintype.mem_piFinset, mem_range] at hc
  simp only [fiber, box, Fintype.mem_piFinset, mem_range, funext_iff, reduce,
    mem_prog (hM _) (hc _)]
  exact forall_and

lemma card_fiber {K E : ℕ} {M c : Fin K → ℕ} (hM : ∀ i, 0 < M i) :
    (fiber E M c).card = ∏ i, progLen E (M i) (c i) := by
  simp [fiber, Fintype.card_piFinset, card_prog _ _ _ (hM _)]

lemma card_residues {K : ℕ} (M : Fin K → ℕ) : (residues M).card = ∏ i, M i := by
  simp [residues, Fintype.card_piFinset]

lemma sum_box_reduce {K E : ℕ} (M : Fin K → ℕ) (hM : ∀ i, 0 < M i)
    (f : (Fin K → ℕ) → ℝ) :
    (∑ a ∈ box K E, f (reduce M a)) =
      ∑ c ∈ residues M, (fiber E M c).card * f c := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := box K E) (t := residues M)
    (g := reduce M) (fun a _ => reduce_mem M hM a) (f := fun a => f (reduce M a))]
  apply Finset.sum_congr rfl
  intro c hc
  have heq : (box K E).filter (fun a => reduce M a = c) = fiber E M c := by
    ext a
    rw [Finset.mem_filter, mem_fiber hM hc]
  calc
    (∑ a ∈ (box K E).filter (fun a => reduce M a = c), f (reduce M a)) =
        ∑ _a ∈ (box K E).filter (fun a => reduce M a = c), f c := by
      exact Finset.sum_congr rfl (fun a ha => congrArg f (Finset.mem_filter.mp ha).2)
    _ = _ := by simp [heq, nsmul_eq_mul]

lemma progLen_close (E m c : ℕ) (hm : 0 < m) (hc : c < m) :
    (E : ℝ) / m - 1 ≤ (progLen E m c : ℝ) ∧
      (progLen E m c : ℝ) ≤ (E : ℝ) / m + 1 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have he := Nat.mod_add_div E m
  have heR : ((E % m : ℕ) : ℝ) + (m : ℝ) * (E / m : ℕ) = E := by exact_mod_cast he
  have hr0 : (0 : ℝ) ≤ (E % m : ℕ) := by positivity
  have hrm : ((E % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt E hm
  have h1 : (E : ℝ) / m - 1 ≤ (E / m : ℕ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hmR]
    nlinarith
  have h2 : ((E / m : ℕ) : ℝ) ≤ (E : ℝ) / m := by
    rw [le_div_iff₀ hmR]
    nlinarith
  have h3 : ((E / m : ℕ) : ℝ) ≤ (progLen E m c : ℝ) := by
    exact_mod_cast progLen_ge E m c hc
  have h4 : (progLen E m c : ℝ) ≤ ((E / m : ℕ) : ℝ) + 1 := by
    exact_mod_cast progLen_le E m c hm
  exact ⟨h1.trans h3, by linarith⟩

/-- General finite expectation comparison by a common dominated part of two laws. -/
lemma abs_sum_sub_le_of_domination {α : Type*} (s : Finset α) (p q f : α → ℝ) (δ : ℝ)
    (hq : ∀ x ∈ s, 0 ≤ q x) (hp1 : ∑ x ∈ s, p x = 1) (hq1 : ∑ x ∈ s, q x = 1)
    (hdom : ∀ x ∈ s, (1 - δ) * q x ≤ p x) (hf : ∀ x ∈ s, |f x| ≤ 1) :
    |(∑ x ∈ s, p x * f x) - ∑ x ∈ s, q x * f x| ≤ 2 * δ := by
  have hδ : 0 ≤ δ := by
    have h := sum_le_sum hdom
    rw [← mul_sum, hp1, hq1, mul_one] at h
    linarith
  let r (x : α) := p x - (1 - δ) * q x
  have hr : ∀ x ∈ s, 0 ≤ r x := fun x hx => sub_nonneg.mpr (hdom x hx)
  have hr1 : ∑ x ∈ s, r x = δ := by simp [r, sum_sub_distrib, ← mul_sum, hp1, hq1]
  have hs (g : α → ℝ) (hn : ∀ x ∈ s, 0 ≤ g x) :
      |∑ x ∈ s, g x * f x| ≤ ∑ x ∈ s, g x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
    rw [abs_mul, abs_of_nonneg (hn x hx)]
    simpa using mul_le_mul_of_nonneg_left (hf x hx) (hn x hx)
  have he : (∑ x ∈ s, p x * f x) - ∑ x ∈ s, q x * f x =
      (∑ x ∈ s, r x * f x) - δ * (∑ x ∈ s, q x * f x) := by
    simp only [r, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    ring
  rw [he]
  calc
    _ ≤ |∑ x ∈ s, r x * f x| + |δ * ∑ x ∈ s, q x * f x| := abs_sub _ _
    _ ≤ δ + δ * 1 := by
      rw [abs_mul, abs_of_nonneg hδ]
      exact add_le_add (hr1 ▸ hs r hr) (mul_le_mul_of_nonneg_left (hq1 ▸ hs q hq) hδ)
    _ = _ := by ring

/-- Uniform mean over one representative of each joint residue cell. -/
noncomputable def residueMean {K : ℕ} (M : Fin K → ℕ) (f : (Fin K → ℕ) → ℝ) : ℝ :=
  (∑ c ∈ residues M, f c) / ((residues M).card : ℝ)

lemma card_box (K E : ℕ) : (box K E).card = E ^ K := by
  simp [box, Fintype.card_piFinset]

lemma sum_fiber_card {K E : ℕ} (M : Fin K → ℕ) (hM : ∀ i, 0 < M i) :
    ∑ c ∈ residues M, ((fiber E M c).card : ℝ) = (E : ℝ) ^ K := by
  have h := sum_box_reduce (E := E) M hM (fun _ => 1)
  simpa [card_box] using h.symm

/-- Transport for a bounded function of coordinatewise residues. This bound is valid even for
periods above the interval length (when its right side is only a trivial bound). -/
theorem boxMean_reduce_sub_residueMean {K E D : ℕ} (hE : 0 < E) (M : Fin K → ℕ)
    (hM : ∀ i, 0 < M i) (hD : ∀ i, M i ≤ D) (f : (Fin K → ℕ) → ℝ)
    (hf : ∀ c ∈ residues M, |f c| ≤ 1) :
    |boxMean K E (fun a => f (reduce M a)) - residueMean M f| ≤ 2 * K * D / E := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have hcard : 0 < (residues M).card := by
    rw [card_residues]; exact Finset.prod_pos (fun i _ => hM i)
  have hcard' : (0 : ℝ) < (residues M).card := by exact_mod_cast hcard
  let p (c : Fin K → ℕ) := ((fiber E M c).card : ℝ) / (E : ℝ) ^ K
  let q (_ : Fin K → ℕ) := 1 / ((residues M).card : ℝ)
  have hp1 : ∑ c ∈ residues M, p c = 1 := by
    simp only [p, ← sum_div, sum_fiber_card M hM]; exact div_self (by positivity)
  have hq1 : ∑ c ∈ residues M, q c = 1 := by simp [q, nsmul_eq_mul, hcard'.ne']
  have hpb : boxMean K E (fun a => f (reduce M a)) = ∑ c ∈ residues M, p c * f c := by
    unfold boxMean
    rw [sum_box_reduce M hM, Finset.sum_div]
    refine sum_congr rfl (fun c _ => ?_)
    unfold p; ring
  have hqb : residueMean M f = ∑ c ∈ residues M, q c * f c := by
    unfold residueMean
    rw [Finset.sum_div]
    exact sum_congr rfl (fun c _ => by unfold q; ring)
  rw [hpb, hqb]
  set δ : ℝ := K * (D : ℝ) / E
  have h := abs_sum_sub_le_of_domination (residues M) p q f δ
    (fun _ _ => by unfold q; positivity) hp1 hq1 ?_ hf
  · convert h using 1 <;> dsimp [δ] <;> ring
  intro c hc
  by_cases hdE : D ≤ E
  · have hmR : ∀ i, (0 : ℝ) < M i := fun i => by exact_mod_cast hM i
    have hdE' : (D : ℝ) ≤ E := by exact_mod_cast hdE
    have hratio : 0 ≤ 1 - (D : ℝ) / E := sub_nonneg.mpr ((div_le_one hE').2 hdE')
    have hprog : ∀ i, (1 - (D : ℝ) / E) * ((E : ℝ) / M i) ≤ (progLen E (M i) (c i) : ℝ) := by
      intro i
      have hci : c i < M i := by simpa [residues] using (Fintype.mem_piFinset.mp hc i)
      refine le_trans ?_ (progLen_close E (M i) (c i) (hM i) hci).1
      have hMD : (M i : ℝ) ≤ D := by exact_mod_cast hD i
      have hi : (1 : ℝ) ≤ (D : ℝ) / (M i) := (one_le_div (hmR i)).2 hMD
      calc
        _ = (E : ℝ) / M i - (D : ℝ) / M i := by field_simp
        _ ≤ (E : ℝ) / M i - 1 := by linarith
    have hprod := Finset.prod_le_prod₀ (s := (univ : Finset (Fin K)))
      (fun i _ => mul_nonneg hratio (by positivity : 0 ≤ (E : ℝ) / M i)) (fun i _ => hprog i)
    have hbern : 1 - δ ≤ (1 - (D : ℝ) / E) ^ K := by
      have hb := one_add_mul_le_pow (a := -((D : ℝ) / E)) (by linarith : (-2 : ℝ) ≤ -((D : ℝ) / E)) K
      convert hb using 1 <;> dsimp [δ] <;> ring
    have hprodE : ∏ i : Fin K, (E : ℝ) / M i = (E : ℝ) ^ K / ((residues M).card : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, card_residues]
      push_cast
      simp
    rw [prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin, hprodE] at hprod
    have hcardc : ((fiber E M c).card : ℝ) = ∏ i, (progLen E (M i) (c i) : ℝ) := by
      rw [card_fiber hM]; push_cast; rfl
    dsimp [p, q]
    rw [le_div_iff₀ (by positivity)]
    calc
      (1 - δ) * (1 / ((residues M).card : ℝ)) * (E : ℝ) ^ K =
          (1 - δ) * ((E : ℝ) ^ K / ((residues M).card : ℝ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hbern (by positivity)).trans (hprod.trans_eq hcardc.symm)
  · by_cases hK : K = 0
    · subst K
      simp [δ, p, q, fiber, residues, Fintype.card_piFinset]
    · have hK' : (1 : ℝ) ≤ K := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hK)
      have hdE' : (E : ℝ) ≤ D := by exact_mod_cast (le_of_lt (Nat.lt_of_not_ge hdE))
      have hδ : 1 ≤ δ := by
        dsimp [δ]
        rw [le_div_iff₀ hE', one_mul]
        nlinarith
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδ) (by unfold q; positivity)).trans
        (by unfold p; positivity)

lemma progLen_eq_of_dvd (L m c : ℕ) (hm : 0 < m) (hc : c < m) (hd : m ∣ L) :
    progLen L m c = L / m := by
  obtain ⟨n, rfl⟩ := hd
  unfold progLen
  have he : m * n + m - 1 - c = m * n + (m - 1 - c) := by omega
  rw [he, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
  exact (Nat.mul_div_cancel_left _ hm).symm

lemma boxMean_eq_residueMean_of_dvd {K L : ℕ} (hL : 0 < L) (M : Fin K → ℕ)
    (hM : ∀ i, 0 < M i) (hdvd : ∀ i, M i ∣ L) (f : (Fin K → ℕ) → ℝ) :
    boxMean K L (fun a => f (reduce M a)) = residueMean M f := by
  unfold boxMean residueMean
  rw [sum_box_reduce M hM]
  simp only [Finset.sum_div]
  refine sum_congr rfl fun c hc => ?_
  have hci : ∀ i, c i < M i := by simpa [residues] using (Fintype.mem_piFinset.mp hc)
  have hmul : (fiber L M c).card * (residues M).card = L ^ K := by
    rw [card_fiber hM, card_residues, ← prod_mul_distrib]
    simp_rw [fun i => progLen_eq_of_dvd L (M i) (c i) (hM i) (hci i) (hdvd i)]
    simp_rw [Nat.div_mul_cancel (hdvd _)]
    simp
  have hmul' : ((fiber L M c).card : ℝ) * (residues M).card = (L : ℝ) ^ K := by
    exact_mod_cast hmul
  have hcard : 0 < (residues M).card := by
    rw [card_residues]; exact Finset.prod_pos (fun i _ => hM i)
  have hcard' : (0 : ℝ) < (residues M).card := by exact_mod_cast hcard
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [div_eq_div_iff (by positivity) hcard'.ne']
  linear_combination f c * hmul'

/-- Dependence on the specified residue in each coordinate, with no constraint on the
product of all the coordinate periods. -/
def Periodic {K : ℕ} (M : Fin K → ℕ) (f : (Fin K → ℕ) → ℝ) : Prop :=
  ∀ x y, reduce M x = reduce M y → f x = f y

lemma periodic_reduce {K : ℕ} {M : Fin K → ℕ} {f : (Fin K → ℕ) → ℝ}
    (hf : Periodic M f) (x : Fin K → ℕ) : f (reduce M x) = f x := by
  apply hf
  funext i
  simp [reduce]

lemma periodic_dvd {K : ℕ} {M N : Fin K → ℕ} {f : (Fin K → ℕ) → ℝ} (hf : Periodic M f)
    (hMN : ∀ i, M i ∣ N i) : Periodic N f := by
  intro a b hab
  apply hf
  funext i
  have hi := congrFun hab i
  change a i % N i = b i % N i at hi
  simp only [reduce]
  rw [← Nat.mod_mod_of_dvd (a i) (hMN i), ← Nat.mod_mod_of_dvd (b i) (hMN i), hi]

lemma periodic_mul {K : ℕ} {M : Fin K → ℕ} {f g : (Fin K → ℕ) → ℝ}
    (hf : Periodic M f) (hg : Periodic M g) : Periodic M (fun a => f a * g a) := by
  intro a b hab
  change f a * g a = f b * g b
  rw [hf a b hab, hg a b hab]

lemma periodic_sub {K : ℕ} {M : Fin K → ℕ} {f g : (Fin K → ℕ) → ℝ}
    (hf : Periodic M f) (hg : Periodic M g) : Periodic M (fun a => f a - g a) := by
  intro a b hab
  change f a - g a = f b - g b
  rw [hf a b hab, hg a b hab]

lemma boxMean_eq_cplxMean (K L : ℕ) (f : (Fin K → ℕ) → ℝ) : boxMean K L f = MS.cplxMean K L f := by
  unfold boxMean MS.cplxMean
  congr 1
  classical
  symm
  refine Finset.sum_bij (fun a _ => fun i => (a i : ℕ)) ?_ ?_ ?_ ?_
  · intro a _
    simp only [box, Fintype.mem_piFinset, mem_range]
    exact fun i => (a i).isLt
  · intro a _ b _ h
    funext i
    exact Fin.ext (congrFun h i)
  · intro a ha
    simp only [box, Fintype.mem_piFinset, mem_range] at ha
    exact ⟨fun i => ⟨a i, ha i⟩, Finset.mem_univ _, rfl⟩
  · intro a _; rfl

/-- The exact complete mean on a common multiple of a vector of coordinate periods. -/
lemma complete_eq_residueMean {K L : ℕ} (hL : 0 < L) (M : Fin K → ℕ) (hM : ∀ i, 0 < M i)
    (hML : ∀ i, M i ∣ L) {f : (Fin K → ℕ) → ℝ} (hf : Periodic M f) :
    MS.cplxMean K L f = residueMean M f := by
  rw [← boxMean_eq_cplxMean]
  simpa only [periodic_reduce hf] using boxMean_eq_residueMean_of_dvd hL M hM hML f

/-- Box-to-complete transport for bounded coordinate-periodic functions. -/
theorem box_complete_abs {K E L D : ℕ} (hE : 0 < E) (hL : 0 < L) (M : Fin K → ℕ)
    (hM : ∀ i, 0 < M i) (hMD : ∀ i, M i ≤ D) (hML : ∀ i, M i ∣ L)
    {f : (Fin K → ℕ) → ℝ} (hf : Periodic M f) (hbound : ∀ a, |f a| ≤ 1) :
    |boxMean K E f - MS.cplxMean K L f| ≤ 2 * K * D / E := by
  rw [complete_eq_residueMean hL M hM hML hf]
  simpa only [periodic_reduce hf] using boxMean_reduce_sub_residueMean hE M hM hMD f (fun a _ => hbound a)

lemma periodic_hitI {K q m : ℕ} (hd : ord2 q ∣ m) (t : ℕ → ℕ) :
    Periodic (fun _ : Fin K => m) (hitI (K := K) q t) := by
  intro a b h
  unfold hitI hit
  rw [if_congr (hit_congr_of_ord_dvd hd a b (congrFun h) (t q)) rfl rfl]

lemma periodic_xS {K : ℕ} (S : Finset ℕ) (t : ℕ → ℕ) :
    Periodic (fun _ : Fin K => lcmOrd S) (xS (K := K) S t) := by
  intro a b hab
  unfold xS
  exact prod_congr rfl (fun p hp => periodic_hitI (ord2_dvd_lcmOrd hp) t a b hab)

lemma periodic_avoidI {K : ℕ} (P : Finset ℕ) (t : ℕ → ℕ) :
    Periodic (fun _ : Fin K => lcmOrd P) (avoidI (K := K) P t) := by
  intro a b hab
  unfold avoidI
  exact prod_congr rfl (fun p hp => by rw [periodic_hitI (ord2_dvd_lcmOrd hp) t a b hab])

lemma abs_xS_le_one {K : ℕ} (S : Finset ℕ) (t : ℕ → ℕ) (a : Fin K → ℕ) : |xS S t a| ≤ 1 := by
  rw [abs_of_nonneg (xS_nonneg _ _ _)]
  exact Finset.prod_le_one₀ (fun p _ => hitI_nonneg p t a) (fun p _ => hitI_le_one p t a)

lemma cplxMean_avoidI_eq_headProb (K : ℕ) (P : Finset ℕ) (t : ℕ → ℕ) :
    MS.cplxMean K (lcmOrd P) (avoidI P t) = headProb K P t := by
  unfold MS.cplxMean headProb completeAvoid
  congr 1
  simp_rw [avoidI_eq_ite, avoid, Finset.card_filter]
  push_cast
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> norm_num

end E3.HeadSandwich

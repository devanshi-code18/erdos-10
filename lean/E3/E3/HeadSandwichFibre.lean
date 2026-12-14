import E3.FibreHit
import E3.HeadLowerStep

/-!
# Weighted complete-model domination on Chinese-remainder fibres

The subgroup-size exponent can be any positive real. A hit test can be removed at cost
`1/q + C/q²` if the weight is constant outside its assigned block. For iterating the removal,
each of the other tests must also be constant on that block's fibres.
-/

namespace E3

open Finset Real

noncomputable section

private lemma progLen_mul_of_lt {m n c : ℕ} (hm : 0 < m) (hc : c < m) :
    progLen (m * n) m c = n := by
  unfold progLen
  have heq : m * n + m - 1 - c = m * n + (m - 1 - c) := by omega
  rw [heq, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]

/-- The exponential-sum bound on a progression, with arbitrary positive size exponent. -/
theorem fibre_expsum_le_gamma (hBGK : BGKPrime) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ν C : ℝ, 0 < ν ∧ ∀ (m n q s R c ξ : ℕ), 0 < m → q.Prime → q ≠ 2 →
      ord2 q = s * R → s ∣ m → R ∣ n → Nat.Coprime m n → (q : ℝ) ^ γ ≤ R →
      c < m → ξ ∈ Ico 1 q →
      ‖∑ x ∈ prog (m * n) m c, eN q (ξ * 2 ^ x : ℤ)‖ ≤ C * n * (q : ℝ) ^ (-ν) := by
  obtain ⟨ν, C, hν, hb⟩ := bgk_orbit hBGK γ hγ
  refine ⟨ν, C, hν, fun m n q s R c ξ hm hq hq2 hord hs hRn hmn hR hc hξ => ?_⟩
  have : Fact q.Prime := ⟨hq⟩
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · rw [zero_mul] at hord; exact False.elim ((ord2_pos' hq hq2).ne' hord)
    · exact h
  have hRm : Nat.Coprime R m := Nat.Coprime.coprime_dvd_left hRn hmn.symm
  have hθ : Nat.Coprime (2 ^ m) q := coprime_two_pow hq hq2 m
  have hT : orderOf (((2 ^ m : ℕ) : ZMod q)) = R := by
    push_cast; exact orderOf_two_pow_eq q m s R hm hord hs hRm hs0
  rw [prog_sum_eq (m * n) m c q hm ξ, progLen_mul_of_lt hm hc]
  obtain ⟨k, rfl⟩ := hRn
  set x := ξ * 2 ^ c with hx
  have hper (j : ℕ) :
      eN q ((x * (2 ^ m) ^ (j + R) : ℕ) : ℤ) = eN q ((x * (2 ^ m) ^ j : ℕ) : ℤ) := by
    apply eN_congr q hq.ne_zero
    push_cast
    rw [pow_add]
    have hpow : ((2 : ZMod q) ^ m) ^ R = 1 := by
      rw [← orderOf_two_pow_eq q m s R hm hord hs hRm hs0]
      exact pow_orderOf_eq_one _
    rw [hpow, mul_one]
  have hsum := sum_range_periodic (g := fun j => eN q ((x * (2 ^ m) ^ j : ℕ) : ℤ)) hper k 0
  rw [add_zero, Finset.sum_range_zero, add_zero] at hsum
  rw [hsum]
  have hxq : ¬ q ∣ x := by
    rw [hx]
    intro h
    rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
    · simp only [mem_Ico] at hξ
      exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
    · exact ((Nat.Prime.coprime_iff_not_dvd hq).1 (coprime_two_pow hq hq2 c).symm) h1
  have hbgk := hb q (2 ^ m) x hq hθ hxq (by rw [hT]; exact hR)
  rw [hT] at hbgk
  rw [norm_mul, show ‖(k : ℂ)‖ = k by simp]
  calc (k : ℝ) * ‖∑ s ∈ range R, eN q ((x * (2 ^ m) ^ s : ℕ) : ℤ)‖
      ≤ k * (C * R * (q : ℝ) ^ (-ν)) := mul_le_mul_of_nonneg_left hbgk (by positivity)
    _ = C * ((R * k : ℕ) : ℝ) * (q : ℝ) ^ (-ν) := by push_cast; ring

/-- Every fibre has hit density at most `1/q + C/q²` for the specified size exponent and
number of exponents. -/
def FibreHitUpperAt (γ : ℝ) (K : ℕ) (C : ℝ) : Prop :=
  ∀ (m n : ℕ) (h : Nat.Coprime m n) [NeZero m] [NeZero n] (q s R : ℕ) (t : ℕ → ℕ),
    q.Prime → q ≠ 2 → ord2 q = s * R → s ∣ m → R ∣ n → (q : ℝ) ^ γ ≤ R →
    ∀ o : Cplx K m,
      ((univ.filter (fun i : Cplx K n => hitC q t ((crtEquiv K m n h).symm (o, i)))).card : ℝ)
        ≤ (1 / (q : ℝ) + C / (q : ℝ) ^ 2) * (n : ℝ) ^ K

/-- An arbitrary positive subgroup-size threshold yields the same quadratic density error,
with a constant allowed to depend on the fixed `K`. -/
theorem fibreHit_upper_gamma (hBGK : BGKPrime) {γ : ℝ} (hγ : 0 < γ) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∃ C : ℝ, 0 ≤ C ∧ FibreHitUpperAt γ K C := by
  obtain ⟨ν, A, hν, hexp⟩ := fibre_expsum_le_gamma hBGK hγ
  let A₁ := max A 1
  have hA₁ : 0 ≤ A₁ := zero_le_one.trans (le_max_right A 1)
  refine ⟨⌈2 / ν⌉₊, fun K hK => ⟨A₁ ^ K, pow_nonneg hA₁ _, ?_⟩⟩
  intro m n h _ _ q s R t hq hq2 hord hs hRn hR o
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  let c : Fin K → ℕ := fun j => (o j).val
  let β := A₁ * (q : ℝ) ^ (-ν)
  have hβ : 0 ≤ β := mul_nonneg hA₁ (by positivity)
  have hlen (j : Fin K) : progLen (m * n) m (c j) = n :=
    progLen_mul_of_lt hm (ZMod.val_lt (o j))
  have hcard : (cell K (m * n) m c).card = n ^ K := by
    rw [card_cell K (m * n) m hm, show (∏ j, progLen (m * n) m (c j)) = ∏ _j : Fin K, n by simp_rw [hlen]]
    simp
  have hcell := card_cell_hit_le K (m * n) m hm c q hq.ne_zero t β hβ (by
    intro ξ hξ j
    rw [hlen]
    have hsum := hexp m n q s R (c j) ξ hm hq hq2 hord hs hRn h hR (ZMod.val_lt (o j)) hξ
    calc
      _ ≤ A * n * (q : ℝ) ^ (-ν) := hsum
      _ ≤ A₁ * n * (q : ℝ) ^ (-ν) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left A 1) (by positivity))
          (by positivity)
      _ = β * n := by dsimp [β]; ring)
  have hK' : 2 / ν ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hK)
  have hpow : (q : ℝ) ^ (-ν * K) ≤ 1 / (q : ℝ) ^ 2 := by
    have hexponent : -ν * (K : ℝ) ≤ -2 := by
      have hm := (div_le_iff₀ hν).1 hK'
      linarith
    calc
      _ ≤ (q : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 hexponent
      _ = _ := by rw [Real.rpow_neg hqpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div]
  have hβpow : β ^ K ≤ A₁ ^ K / (q : ℝ) ^ 2 := by
    calc β ^ K = A₁ ^ K * (q : ℝ) ^ (-ν * K) := by
          dsimp [β]
          rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (-ν)), ← Real.rpow_mul hqpos.le]
      _ ≤ A₁ ^ K * (1 / (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hpow (pow_nonneg hA₁ _)
      _ = _ := by ring
  rw [fibre_count_eq K m n h q t o]
  change (((cell K (m * n) m c).filter (hit q t)).card : ℝ) ≤ _
  calc
    _ ≤ ((cell K (m * n) m c).card : ℝ) * (1 / (q : ℝ) + β ^ K) := hcell
    _ ≤ ((cell K (m * n) m c).card : ℝ) * (1 / (q : ℝ) + A₁ ^ K / (q : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hβpow _) (by positivity)
    _ = _ := by rw [hcard]; push_cast; ring

/-- A weight depends only on the exponents modulo `d`. -/
def WeightDependsOn {K M : ℕ} (f : Cplx K M → ℝ) (d : ℕ) : Prop :=
  ∀ a b : Cplx K M, (∀ j, (a j).val % d = (b j).val % d) → f a = f b

/-- A weight depending on `d` also depends on any multiple of `d`. -/
theorem WeightDependsOn.of_dvd {K M d e : ℕ} {f : Cplx K M → ℝ}
    (hf : WeightDependsOn f d) (hde : d ∣ e) : WeightDependsOn f e := by
  intro a b hab
  apply hf a b
  intro j
  have h := congrArg (· % d) (hab j)
  simpa only [Nat.mod_mod_of_dvd _ hde] using h

/-- The indicator of the complete-model hit at `q`. -/
def hitInd {K M : ℕ} (q : ℕ) (t : ℕ → ℕ) (a : Cplx K M) : ℝ :=
  if hitC q t a then 1 else 0

lemma hitInd_nonneg {K M : ℕ} (q : ℕ) (t : ℕ → ℕ) (a : Cplx K M) :
    0 ≤ hitInd q t a := by unfold hitInd; split <;> norm_num

lemma hitInd_dependsOn {K M : ℕ} (q : ℕ) (t : ℕ → ℕ) (d : ℕ) (hd : ord2 q ∣ d) :
    WeightDependsOn (hitInd (K := K) (M := M) q t) d := by
  intro a b hab
  simp only [hitInd, (hitC_dependsOn q t d hd) a b hab]

/-- Uniform mean of a real weight in the complete model. -/
def completeMean {K M : ℕ} [NeZero M] (f : Cplx K M → ℝ) : ℝ :=
  (∑ a, f a) / (M : ℝ) ^ K

private theorem sum_weighted_fibre_le {Ω O J : Type*}
    [Fintype Ω] [Fintype O] [Fintype J] [Nonempty J]
    (e : Ω ≃ O × J) (B : Ω → Prop) [DecidablePred B] (β : ℝ) (f : Ω → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hf : ∀ a b, (e a).1 = (e b).1 → f a = f b)
    (hB : ∀ o : O, ((univ.filter (fun j : J => B (e.symm (o, j)))).card : ℝ)
      ≤ β * Fintype.card J) :
    (∑ a, f a * (if B a then 1 else 0)) ≤ β * ∑ a, f a := by
  classical
  let g (o : O) := f (e.symm (o, Classical.choice ‹Nonempty J›))
  have hg (o : O) (j : J) : f (e.symm (o, j)) = g o := hf _ _ (by simp)
  have hsum (w : Ω → ℝ) : (∑ a, w a) = ∑ o : O, ∑ j : J, w (e.symm (o, j)) := by
    rw [← Fintype.sum_equiv e.symm (fun x => w (e.symm x)) w (fun _ => rfl), Fintype.sum_prod_type]
  have htotal : (∑ a, f a) = ∑ o : O, g o * (Fintype.card J : ℝ) := by
    rw [hsum f]
    refine sum_congr rfl (fun o _ => ?_)
    simp [hg, mul_comm]
  calc
    _ = ∑ o : O, g o * ((univ.filter (fun j : J => B (e.symm (o, j)))).card : ℝ) := by
      rw [hsum (fun a => f a * (if B a then 1 else 0))]
      refine sum_congr rfl (fun o _ => ?_)
      simp only [hg, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ o : O, β * (g o * (Fintype.card J : ℝ)) := by
      refine sum_le_sum (fun o _ => ?_)
      calc
        _ ≤ g o * (β * (Fintype.card J : ℝ)) := mul_le_mul_of_nonneg_left (hB o) (hf0 _)
        _ = _ := by ring
    _ = _ := by rw [← Finset.mul_sum, htotal]

/-- One-step weighted domination: the weight is allowed to depend on every coordinate
outside the block of the chosen test. -/
theorem completeMean_mul_hitInd_le {γ : ℝ} {K M : ℕ} [NeZero M] {C : ℝ}
    (hFib : FibreHitUpperAt γ K C) (q : ℕ) (t : ℕ → ℕ) (I : Finset ℕ)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqM : ord2 q ∣ M)
    (hR : (q : ℝ) ^ γ ≤ blockOf (ord2 q) I) (f : Cplx K M → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hf : WeightDependsOn f (coblockOf M I)) :
    completeMean (fun a => f a * hitInd q t a) ≤
      completeMean f * (1 / (q : ℝ) + C / (q : ℝ) ^ 2) := by
  have hM0 : M ≠ 0 := NeZero.ne M
  have hsR := coblock_mul_block (ord2 q) (ord2_pos' hq hq2).ne' I
  have hs := coblockOf_dvd _ _ hM0 hqM I
  have hRd := blockOf_dvd _ _ hM0 hqM I
  have hmn := coblock_mul_block M hM0 I
  have hcop := coprime_coblock_block M I
  have hm0 := coblockOf_pos M I
  have hn0 := blockOf_pos M I
  generalize coblockOf M I = m at hs hmn hcop hm0 hf
  generalize blockOf M I = n at hRd hmn hcop hn0
  subst M
  have : NeZero m := ⟨hm0.ne'⟩
  have : NeZero n := ⟨hn0.ne'⟩
  have : Nonempty (Cplx K n) := ⟨fun _ => 0⟩
  let e := crtEquiv K m n hcop
  let β := 1 / (q : ℝ) + C / (q : ℝ) ^ 2
  have hconst : ∀ a b, (e a).1 = (e b).1 → f a = f b := by
    intro a b hab
    apply hf a b
    intro j
    have hj := congrArg (fun x : Cplx K m => (x j).val) hab
    simpa only [e, crtEquiv_fst_val] using hj
  have hsum := sum_weighted_fibre_le e (hitC q t) β f hf0 hconst (by
    intro o
    rw [card_cplx]
    push_cast
    exact hFib m n hcop q (coblockOf (ord2 q) I) (blockOf (ord2 q) I) t hq hq2 hsR.symm hs hRd hR o)
  change (∑ a, f a * hitInd q t a) ≤ β * ∑ a, f a at hsum
  unfold completeMean
  calc
    _ ≤ (β * ∑ a, f a) / ((m * n : ℕ) : ℝ) ^ K :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ = _ := by dsimp [β]; ring

/-- A weight measurable outside a larger block is also measurable outside a smaller one. -/
theorem WeightDependsOn.coblock_mono {K M : ℕ} {I J : Finset ℕ} {f : Cplx K M → ℝ}
    (hf : WeightDependsOn f (coblockOf M J)) (hIJ : I ⊆ J) :
    WeightDependsOn f (coblockOf M I) := by
  apply hf.of_dvd
  unfold coblockOf
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hpM, hpJ⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hpM, fun hpI => hpJ (hIJ hpI)⟩

/-- Measurability outside the union of the test blocks implies the separate conditions. -/
theorem WeightDependsOn.coblock_biUnion {K M : ℕ} {f : Cplx K M → ℝ} {S : Finset ℕ}
    {I : ℕ → Finset ℕ} (hf : WeightDependsOn f (coblockOf M (S.biUnion I)))
    {q : ℕ} (hq : q ∈ S) : WeightDependsOn f (coblockOf M (I q)) :=
  hf.coblock_mono (fun _ hℓ => Finset.mem_biUnion.mpr ⟨q, hq, hℓ⟩)

/-- A support condition that lets pairwise disjoint blocks certify cross-block non-touching. -/
theorem not_touches_of_disjoint_support {p : ℕ} {I J : Finset ℕ}
    (hIJ : Disjoint I J) (hcover : ∀ ℓ ∈ I, ℓ ∣ ord2 p → ℓ ∈ J) : ¬ Touches I p := by
  rintro ⟨ℓ, hℓ, hdiv⟩
  exact Finset.disjoint_left.mp hIJ hℓ (hcover ℓ hℓ hdiv)

/-- For blocks defined by a common cutoff, disjointness already implies non-touching. -/
theorem not_touches_of_disjoint_Ival {Y : ℝ} {p q : ℕ} (hp : ord2 p ≠ 0)
    (hdisj : Disjoint (Ival Y q) (Ival Y p)) : ¬ Touches (Ival Y q) p := by
  apply not_touches_of_disjoint_support hdisj
  intro ℓ hℓ hdiv
  unfold Ival at hℓ ⊢
  obtain ⟨hqFactor, hY⟩ := Finset.mem_filter.mp hℓ
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hqFactor, hdiv, hp⟩, hY⟩

/-- Multiply the single-fibre bounds by peeling one test at a time. The non-touch condition
ensures the remaining hit factors can be included in the outside-measurable weight. -/
theorem completeMean_mul_prod_hitInd_le_of_fibres {γ : ℝ} {K M : ℕ} [NeZero M] {C : ℝ}
    (hFib : FibreHitUpperAt γ K C) (hC : 0 ≤ C) (S : Finset ℕ) (t : ℕ → ℕ)
    (I : ℕ → Finset ℕ)
    (htests : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ord2 q ∣ M ∧ (q : ℝ) ^ γ ≤ blockOf (ord2 q) (I q))
    (hcross : ∀ q ∈ S, ∀ p ∈ S, p ≠ q → ¬ Touches (I q) p)
    (f : Cplx K M → ℝ) (hf0 : ∀ a, 0 ≤ f a)
    (hf : ∀ q ∈ S, WeightDependsOn f (coblockOf M (I q))) :
    completeMean (fun a => f a * ∏ q ∈ S, hitInd q t a) ≤
      completeMean f * ∏ q ∈ S, (1 / (q : ℝ) + C / (q : ℝ) ^ 2) := by
  classical
  revert htests hcross hf
  induction S using Finset.induction_on with
  | empty => intro _ _ _; simp
  | insert q Q hqQ ih =>
    intro htests hcross hf
    have hqS := Finset.mem_insert_self q Q
    have hQS {p : ℕ} (hp : p ∈ Q) : p ∈ insert q Q := Finset.mem_insert_of_mem hp
    obtain ⟨hq, hq2, hqM, hqR⟩ := htests q hqS
    have hIH := ih (fun p hp => htests p (hQS hp))
      (fun p hp r hr => hcross p (hQS hp) r (hQS hr)) (fun p hp => hf p (hQS hp))
    let g (a : Cplx K M) := f a * ∏ p ∈ Q, hitInd p t a
    let β := 1 / (q : ℝ) + C / (q : ℝ) ^ 2
    have hβ0 : 0 ≤ β := by dsimp [β]; positivity
    have hg0 (a : Cplx K M) : 0 ≤ g a :=
      mul_nonneg (hf0 a) (Finset.prod_nonneg (fun p _ => hitInd_nonneg p t a))
    have hg : WeightDependsOn g (coblockOf M (I q)) := by
      intro a b hab
      dsimp only [g]
      rw [hf q hqS a b hab]
      congr 1
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hpM := (htests p (hQS hp)).2.2.1
      have hpq : p ≠ q := fun hpq => hqQ (hpq ▸ hp)
      have hnt := hcross q hqS p (hQS hp) hpq
      have hpd := dvd_coblock_of_disjoint _ _ (NeZero.ne M) hpM (I q)
        (fun ℓ hℓ hdiv => hnt ⟨ℓ, hℓ, hdiv⟩)
      exact hitInd_dependsOn p t _ hpd a b hab
    calc
      _ = completeMean (fun a => g a * hitInd q t a) := by
        congr 1
        funext a
        rw [Finset.prod_insert hqQ]
        dsimp only [g]
        ring
      _ ≤ completeMean g * β := completeMean_mul_hitInd_le hFib q t (I q) hq hq2 hqM hqR g hg0 hg
      _ ≤ (completeMean f * ∏ p ∈ Q, (1 / (p : ℝ) + C / (p : ℝ) ^ 2)) * β :=
        mul_le_mul_of_nonneg_right hIH hβ0
      _ = _ := by rw [Finset.prod_insert hqQ]; dsimp [β]; ring

/-- Weighted domination for any finite family of independent middle tests, with no analytic
input other than `BGKPrime`. The constants work uniformly in the modulus, tests and weight. -/
theorem completeMean_mul_prod_hitInd_le (hBGK : BGKPrime) {γ : ℝ} (hγ : 0 < γ) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (M : ℕ) [NeZero M] (S : Finset ℕ) (t : ℕ → ℕ) (I : ℕ → Finset ℕ),
        (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ord2 q ∣ M ∧ (q : ℝ) ^ γ ≤ blockOf (ord2 q) (I q)) →
        (∀ q ∈ S, ∀ p ∈ S, p ≠ q → ¬ Touches (I q) p) →
        ∀ f : Cplx K M → ℝ, (∀ a, 0 ≤ f a) →
          (∀ q ∈ S, WeightDependsOn f (coblockOf M (I q))) →
          completeMean (fun a => f a * ∏ q ∈ S, hitInd q t a) ≤
            completeMean f * ∏ q ∈ S, (1 / (q : ℝ) + C / (q : ℝ) ^ 2) := by
  obtain ⟨K₀, hK₀⟩ := fibreHit_upper_gamma hBGK hγ
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨C, hC, hfib⟩ := hK₀ K hK
  refine ⟨C, hC, ?_⟩
  intro M _ S t I htests hcross f hf0 hf
  exact completeMean_mul_prod_hitInd_le_of_fibres hfib hC S t I htests hcross f hf0 hf

/-- Common-cutoff form: pairwise disjoint rough supports and outside-union measurability
suffice for the product bound. Obtain `hFib` and `hC` from `fibreHit_upper_gamma`. -/
theorem completeMean_mul_prod_hitInd_le_Ival {γ : ℝ} {K M : ℕ} [NeZero M] {C : ℝ}
    (hFib : FibreHitUpperAt γ K C) (hC : 0 ≤ C) (Y : ℝ) (S : Finset ℕ) (t : ℕ → ℕ)
    (htests : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ord2 q ∣ M ∧ (q : ℝ) ^ γ ≤ roughPart Y (ord2 q))
    (hdisj : ∀ q ∈ S, ∀ p ∈ S, p ≠ q → Disjoint (Ival Y q) (Ival Y p))
    (f : Cplx K M → ℝ) (hf0 : ∀ a, 0 ≤ f a)
    (hf : WeightDependsOn f (coblockOf M (S.biUnion (Ival Y)))) :
    completeMean (fun a => f a * ∏ q ∈ S, hitInd q t a) ≤
      completeMean f * ∏ q ∈ S, (1 / (q : ℝ) + C / (q : ℝ) ^ 2) := by
  refine completeMean_mul_prod_hitInd_le_of_fibres hFib hC S t (Ival Y) ?_ ?_ f hf0
    (fun _ hq => hf.coblock_biUnion hq)
  · intro q hqS
    obtain ⟨hq, hq2, hqM, hqR⟩ := htests q hqS
    refine ⟨hq, hq2, hqM, ?_⟩
    rw [Ival, ← roughPart_eq_blockOf]
    exact hqR
  · intro q hq p hp hpq
    obtain ⟨hp', hp2, _, _⟩ := htests p hp
    exact not_touches_of_disjoint_Ival (ord2_pos' hp' hp2).ne' (hdisj q hq p hp hpq)

end

end E3

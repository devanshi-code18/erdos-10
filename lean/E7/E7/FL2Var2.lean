import E7.FL2Var1

/-!
# E7 / 8.3 conjunct 2, piece P4b: the cross terms

For shifts `s, s'` (even, `≤ X/4`), with `P = P_z`, `V = φ(P)/P`:
* `C_le`: `Σ_{n∈(X,2X]} Λ_z(n−s)Λ_z(n−s') ≤ X·ld(s'−s) + 4P/V²` (counting in classes mod `2P`);
* `B_ge` (named input `PNT_AP`): for every `δ > 0`, eventually in `X`, uniformly in `s, s'`,
  `Σ_n Λ(n−s)Λ_z(n−s') ≥ X·ld(s'−s) − δX`;
* `diag_le`: `Σ_n (Λ(n−s) − Λ_z(n−s))² ≤ log(2X)·ψ(2X) + 4X/V²`.

`PNT_AP` is the prime number theorem in arithmetic progressions to a fixed modulus
(de la Vallée Poussin 1896; e.g. Montgomery–Vaughan, *Multiplicative Number Theory I*, Cor. 11.21):
`Σ_{m ≤ x, m ≡ v (mod q)} Λ(m) ∼ x/φ(q)` for `(v, q) = 1`.
-/

open Finset Filter Real

namespace E7.FL2

open Erdos10.Variance ArithmeticFunction

/-- **named input**: the prime number theorem in arithmetic progressions to a fixed modulus. -/
def PNT_AP : Prop :=
  ∀ q : ℕ, 0 < q → ∀ v : ℕ, Nat.Coprime v q →
    Tendsto (fun x : ℕ => (∑ m ∈ (Icc 1 x).filter (fun m => m ≡ v [MOD q]), vonMangoldt m) / x)
      atTop (nhds (1 / (Nat.totient q : ℝ)))

/-- `ψ(x; q, v)` -/
noncomputable def psiAP (q v x : ℕ) : ℝ := ∑ m ∈ (Icc 1 x).filter (fun m => m ≡ v [MOD q]), vonMangoldt m

lemma totient_PP (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    (Nat.totient (PP Q) : ℝ) = ∏ q ∈ Q, ((q : ℝ) - 1) := by
  induction Q using Finset.induction_on with
  | empty => simp [PP]
  | insert p Q hp ih =>
    have hpp := hQ p (mem_insert_self p Q)
    have hQ' : ∀ q ∈ Q, q.Prime := fun q hq => hQ q (mem_insert_of_mem hq)
    simp only [PP, prod_insert hp] at ih ⊢
    have hcop : Nat.Coprime p (∏ q ∈ Q, q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      exact (Nat.coprime_primes hpp (hQ' q hq)).mpr (fun h => hp (h ▸ hq))
    rw [Nat.totient_mul hcop, Nat.totient_prime hpp]
    push_cast [hpp.one_le]
    rw [ih hQ']

lemma totient_2P (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 2 < q) :
    (Nat.totient (2 * PP Q) : ℝ) = (PP Q : ℝ) * VV Q := by
  have hodd : Odd (PP Q) := Erdos10.E1.prod_odd_of_good Q hQ
  rw [Nat.totient_mul ((Nat.coprime_two_left).mpr hodd), Nat.totient_two, one_mul,
    totient_PP Q (fun q hq => (hQ q hq).1)]
  unfold VV PP
  push_cast
  rw [← prod_mul_distrib]
  apply prod_congr rfl; intro q hq
  have : (q : ℝ) ≠ 0 := by have := (hQ q hq).1.pos; positivity
  field_simp

lemma cpair_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 2 < q) (x : ℤ) : cpair Q x ≤ PP Q := by
  unfold cpair PP; push_cast
  apply Finset.prod_le_prod₀
  · intro q hq; have : (3:ℝ) ≤ q := by exact_mod_cast (hQ q hq).2
    split_ifs <;> linarith
  · intro q hq; split_ifs <;> linarith

lemma cpair_nonneg (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 2 < q) (x : ℤ) : 0 ≤ cpair Q x := by
  unfold cpair; apply prod_nonneg; intro q hq
  have : (3:ℝ) ≤ q := by exact_mod_cast (hQ q hq).2
  split_ifs <;> linarith

/-- the pair count of E6 in terms of `cpair` -/
lemma card_pair_eq (z : ℕ) (s s' : ℕ) :
    (((univ : Finset (ZMod (PP (Qz z)))).filter (fun c => IsUnit (c - (s' : ZMod (PP (Qz z)))) ∧
      IsUnit (c - (s : ZMod (PP (Qz z)))))).card : ℝ) = cpair (Qz z) ((s' : ℤ) - s) := by
  set P := PP (Qz z)
  have h1 : ((univ : Finset (ZMod P)).filter (fun c => IsUnit (c - (s' : ZMod P)) ∧ IsUnit (c - (s : ZMod P)))).card =
      ((univ : Finset (ZMod P)).filter (fun r => IsUnit r ∧ IsUnit (r + (((s' : ℤ) - s : ℤ) : ZMod P)))).card := by
    apply card_bij (fun c _ => c - (s' : ZMod P))
    · intro c hc; simp only [mem_filter, mem_univ, true_and] at hc ⊢
      refine ⟨hc.1, ?_⟩; push_cast; convert hc.2 using 1; ring
    · intro a _ b _ h; simpa using h
    · intro r hr; simp only [mem_filter, mem_univ, true_and] at hr
      refine ⟨r + (s' : ZMod P), ?_, by ring⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨by simpa using hr.1, ?_⟩; push_cast at hr; convert hr.2 using 1; ring
  rw [h1, count_pair]
  unfold cpair
  apply prod_congr rfl; intro q hq
  haveI : Fact q.Prime := ⟨(Qz_spec z q hq).1⟩
  have hdvd : q ∣ P := Finset.dvd_prod_of_mem _ hq
  have : ((((s' : ℤ) - s : ℤ) : ZMod P).cast : ZMod q) = (((s' : ℤ) - s : ℤ) : ZMod q) :=
    ZMod.cast_intCast hdvd _
  have key : ((((s' : ℤ) - s : ℤ) : ZMod P).cast : ZMod q) = 0 ↔ (q : ℤ) ∣ (s' : ℤ) - s := by
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact if_congr key rfl rfl

/-- the odd lift of a residue modulo odd `P` -/
def oddLift (P : ℕ) (r : ZMod P) : ℕ := if Odd r.val then r.val else r.val + P

lemma modEq_oddLift_iff (P : ℕ) (hP : Odd P) (r : ZMod P) (m : ℕ) :
    m ≡ oddLift P r [MOD 2 * P] ↔ Odd m ∧ (m : ZMod P) = r := by
  haveI : NeZero P := ⟨by rintro rfl; simp at hP⟩
  set v := oddLift P r
  have hvodd : Odd v := by
    simp only [v, oddLift]; split_ifs with h
    · exact h
    · exact (Nat.not_odd_iff_even.mp h).add_odd hP
  have hvr : ((v : ℕ) : ZMod P) = r := by
    simp only [v, oddLift]; split_ifs
    · exact ZMod.natCast_zmod_val r
    · push_cast; rw [ZMod.natCast_self, add_zero]; exact ZMod.natCast_zmod_val r
  have hcop : Nat.Coprime 2 P := (Nat.coprime_two_left).mpr hP
  constructor
  · intro hm
    refine ⟨?_, ?_⟩
    · have h2 : m ≡ v [MOD 2] := Nat.ModEq.of_mul_right P hm
      rw [Nat.odd_iff]; rw [Nat.ModEq] at h2; rw [h2]; exact Nat.odd_iff.mp hvodd
    · have hP' : m ≡ v [MOD P] := Nat.ModEq.of_mul_left 2 hm
      rw [← hvr]; exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hP'
  · rintro ⟨hodd, hr⟩
    have h2 : m ≡ v [MOD 2] := by rw [Nat.ModEq, Nat.odd_iff.mp hodd, Nat.odd_iff.mp hvodd]
    have hP' : m ≡ v [MOD P] := by rw [← ZMod.natCast_eq_natCast_iff, hr, hvr]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, hP'⟩

lemma oddLift_lt (P : ℕ) (hP : Odd P) (r : ZMod P) : oddLift P r < 2 * P := by
  haveI : NeZero P := ⟨by rintro rfl; simp at hP⟩
  have := ZMod.val_lt r
  unfold oddLift; split_ifs <;> omega

lemma Lz_shift (z n s : ℕ) (hs : s ≤ n) (hse : Even s) :
    Lz z (n - s) = if Odd n ∧ IsUnit ((n : ZMod (PP (Qz z))) - s) then 2 / VV (Qz z) else 0 := by
  unfold Lz
  have h1 : Odd (n - s) ↔ Odd n := by
    rw [Nat.odd_sub hs]; simp [hse]
  rw [Nat.cast_sub hs]
  simp only [h1]

lemma ite_mul_ite' (A B : Prop) [Decidable A] [Decidable B] (c : ℝ) :
    (if A then c else 0) * (if B then c else 0) = if A ∧ B then c ^ 2 else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB, sq]

/-- **the C term** -/
lemma C_le (z X s s' : ℕ) (hs : s ≤ X) (hs' : s' ≤ X) (hse : Even s) (hse' : Even s') :
    ∑ n ∈ Ioc X (2 * X), Lz z (n - s) * Lz z (n - s') ≤
      X * ld (Qz z) ((s' : ℤ) - s) + 4 * (PP (Qz z) : ℝ) / VV (Qz z) ^ 2 := by
  have hV : 0 < VV (Qz z) := Vz_pos z
  set S := (univ : Finset (ZMod (PP (Qz z)))).filter (fun c => IsUnit (c - (s' : ZMod (PP (Qz z)))) ∧ IsUnit (c - (s : ZMod (PP (Qz z)))))
  have hterm : ∀ n ∈ Ioc X (2 * X), Lz z (n - s) * Lz z (n - s') =
      if Odd n ∧ (n : ZMod (PP (Qz z))) ∈ S then (2 / VV (Qz z)) ^ 2 else 0 := by
    intro n hn
    have hns : s ≤ n := by have := (mem_Ioc.mp hn).1; omega
    have hns' : s' ≤ n := by have := (mem_Ioc.mp hn).1; omega
    rw [Lz_shift z n s hns hse, Lz_shift z n s' hns' hse', ite_mul_ite']
    apply if_congr _ rfl rfl
    simp only [S, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, h4⟩; exact ⟨h1, h4, h2⟩
    · rintro ⟨h1, h4, h2⟩; exact ⟨⟨h1, h2⟩, h1, h4⟩
  rw [sum_congr rfl hterm, ← sum_filter, sum_const, nsmul_eq_mul]
  have hcount := count_odd_upper (PP (Qz z)) (Pz_odd z) S X
  have hS : (S.card : ℝ) = cpair (Qz z) ((s' : ℤ) - s) := card_pair_eq z s s'
  have hcp := cpair_le (Qz z) (Qz_spec z) ((s' : ℤ) - s)
  have hcp0 := cpair_nonneg (Qz z) (Qz_spec z) ((s' : ℤ) - s)
  have hP0 : (0:ℝ) < PP (Qz z) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (PP (Qz z)))
  calc (((Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod (PP (Qz z))) ∈ S)).card : ℝ) * (2 / VV (Qz z)) ^ 2
      ≤ S.card * ((X : ℝ) / (2 * (PP (Qz z) : ℕ)) + 1) * (2 / VV (Qz z)) ^ 2 := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = X * ld (Qz z) ((s' : ℤ) - s) + 4 * cpair (Qz z) ((s' : ℤ) - s) / VV (Qz z) ^ 2 := by
        rw [hS]; unfold ld; field_simp; ring
    _ ≤ X * ld (Qz z) ((s' : ℤ) - s) + 4 * (PP (Qz z) : ℝ) / VV (Qz z) ^ 2 := by
        gcongr

lemma psiAP_interval (q v x y : ℕ) (hxy : x ≤ y) :
    psiAP q v y - psiAP q v x = ∑ m ∈ (Ioc x y).filter (fun m => m ≡ v [MOD q]), vonMangoldt m := by
  unfold psiAP
  have h : (Icc 1 y).filter (fun m => m ≡ v [MOD q]) =
      (Icc 1 x).filter (fun m => m ≡ v [MOD q]) ∪ (Ioc x y).filter (fun m => m ≡ v [MOD q]) := by
    ext m; simp only [mem_filter, mem_union, mem_Icc, mem_Ioc]
    by_cases hc : m ≡ v [MOD q]
    · simp only [hc, and_true]; omega
    · simp [hc]
  rw [h, sum_union (by rw [disjoint_left]; intro m h1 h2; simp only [mem_filter, mem_Icc, mem_Ioc] at h1 h2; omega)]
  ring

/-- **the B term** (modulo `PNT_AP`) -/
lemma B_ge (hPNT : PNT_AP) (z : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ s s' : ℕ, 4 * s ≤ X → 4 * s' ≤ X → Even s → Even s' →
      (X : ℝ) * ld (Qz z) ((s' : ℤ) - s) - δ * X ≤
        ∑ n ∈ Ioc X (2 * X), vonMangoldt (n - s) * Lz z (n - s') := by
  have hV : 0 < VV (Qz z) := Vz_pos z
  have hPodd := Pz_odd z
  have hP0 : (0:ℝ) < PP (Qz z) := by exact_mod_cast hPodd.pos
  have hφ := totient_2P (Qz z) (Qz_spec z)
  set δ₁ : ℝ := δ * VV (Qz z) / (6 * PP (Qz z))
  have hδ₁ : 0 < δ₁ := div_pos (mul_pos hδ hV) (by positivity)
  set R := (range (2 * PP (Qz z))).filter (fun v => Nat.Coprime v (2 * PP (Qz z)))
  have hev : ∀ᶠ x : ℕ in atTop, ∀ v ∈ R,
      |psiAP (2 * PP (Qz z)) v x / x - 1 / (Nat.totient (2 * PP (Qz z)) : ℝ)| < δ₁ := by
    rw [Finset.eventually_all]
    intro v hv
    have ht := hPNT (2 * PP (Qz z)) (by have := hPodd.pos; omega) v (mem_filter.mp hv).2
    have := (Metric.tendsto_nhds.mp ht) δ₁ hδ₁
    filter_upwards [this] with x hx
    rw [Real.dist_eq] at hx; exact hx
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hev
  -- the uniform bound `|ψ(x) − x/φ| ≤ δ₁ x`
  have hpsi : ∀ x ≥ max x₀ 1, ∀ v ∈ R,
      |psiAP (2 * PP (Qz z)) v x - x / (PP (Qz z) * VV (Qz z))| ≤ δ₁ * x := by
    intro x hx v hv
    have h1 := hx₀ x (le_of_max_le_left hx) v hv
    have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by have := le_of_max_le_right hx; omega)
    rw [hφ] at h1
    have e : psiAP (2 * PP (Qz z)) v x - x / (PP (Qz z) * VV (Qz z)) =
        x * (psiAP (2 * PP (Qz z)) v x / x - 1 / (PP (Qz z) * VV (Qz z))) := by field_simp
    rw [e, abs_mul, abs_of_pos hx0, mul_comm]
    exact mul_le_mul_of_nonneg_right h1.le hx0.le
  filter_upwards [eventually_ge_atTop (2 * max x₀ 1)] with X hX s s' hs hs' hse hse'
  set S := (univ : Finset (ZMod (PP (Qz z)))).filter
    (fun c => IsUnit (c - (s' : ZMod (PP (Qz z)))) ∧ IsUnit (c - (s : ZMod (PP (Qz z)))))
  -- Step A
  have hA : ∑ n ∈ Ioc X (2 * X), vonMangoldt (n - s) * Lz z (n - s') ≥
      2 / VV (Qz z) * ∑ c ∈ S, ∑ n ∈ (Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod (PP (Qz z))) = c),
        vonMangoldt (n - s) := by
    have h1 : ∑ n ∈ Ioc X (2 * X), vonMangoldt (n - s) * Lz z (n - s') ≥
        ∑ n ∈ Ioc X (2 * X), (if Odd n ∧ (n : ZMod (PP (Qz z))) ∈ S then 2 / VV (Qz z) * vonMangoldt (n - s) else 0) := by
      apply sum_le_sum; intro n hn
      have hns' : s' ≤ n := by have := (mem_Ioc.mp hn).1; omega
      rw [Lz_shift z n s' hns' hse']
      split_ifs with h1 h2
      · rw [mul_comm]
      · exfalso; simp only [S, mem_filter, mem_univ, true_and] at h1; exact h2 ⟨h1.1, h1.2.1⟩
      · exact mul_nonneg vonMangoldt_nonneg (div_nonneg (by norm_num) hV.le)
      · simp
    rw [← sum_filter, ← mul_sum] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    rw [← sum_fiberwise_of_maps_to (s := (Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod (PP (Qz z))) ∈ S))
      (g := fun n : ℕ => (n : ZMod (PP (Qz z)))) (t := S)
      (fun n hn => (mem_filter.mp hn).2.2)]
    apply sum_congr rfl; intro c hc
    apply sum_congr _ (fun _ _ => rfl)
    ext n; simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, h3 ▸ hc⟩, h3⟩
    · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
  -- Step B + C
  have hBC : ∀ c ∈ S, (X : ℝ) / (PP (Qz z) * VV (Qz z)) - 3 * δ₁ * X ≤
      ∑ n ∈ (Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod (PP (Qz z))) = c), vonMangoldt (n - s) := by
    intro c hc
    set v := oddLift (PP (Qz z)) (c - (s : ZMod (PP (Qz z))))
    have hvR : v ∈ R := by
      simp only [R, mem_filter, mem_range]
      refine ⟨oddLift_lt _ hPodd _, ?_⟩
      have hm := (modEq_oddLift_iff (PP (Qz z)) hPodd (c - (s : ZMod (PP (Qz z)))) v).mp rfl
      have hu : IsUnit ((v : ℕ) : ZMod (PP (Qz z))) := by
        rw [hm.2]; exact (mem_filter.mp hc).2.2
      rw [ZMod.isUnit_iff_coprime] at hu
      exact Nat.Coprime.mul_right ((Nat.coprime_two_right).mpr hm.1) hu
    have hsum : ∑ n ∈ (Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod (PP (Qz z))) = c), vonMangoldt (n - s) =
        psiAP (2 * PP (Qz z)) v (2 * X - s) - psiAP (2 * PP (Qz z)) v (X - s) := by
      rw [psiAP_interval _ _ _ _ (by omega)]
      apply sum_nbij' (fun n => n - s) (fun m => m + s)
      · intro n hn
        simp only [mem_filter, mem_Ioc] at hn ⊢
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [modEq_oddLift_iff (PP (Qz z)) hPodd]
        refine ⟨Nat.Odd.sub_even (by omega) hn.2.1 hse, ?_⟩
        rw [Nat.cast_sub (by omega), hn.2.2]
      · intro m hm
        simp only [mem_filter, mem_Ioc] at hm ⊢
        have h := (modEq_oddLift_iff (PP (Qz z)) hPodd _ m).mp hm.2
        refine ⟨⟨by omega, by omega⟩, Odd.add_even h.1 hse, ?_⟩
        push_cast; rw [h.2]; ring
      · intro n hn; simp only [mem_filter, mem_Ioc] at hn; omega
      · intro m hm; simp only [mem_filter, mem_Ioc] at hm; omega
      · intro n hn; rfl
    rw [hsum]
    have hx1 : 2 * X - s ≥ max x₀ 1 := by omega
    have hx2 : X - s ≥ max x₀ 1 := by omega
    have h1 := hpsi _ hx1 v hvR
    have h2 := hpsi _ hx2 v hvR
    rw [abs_le] at h1 h2
    have c1 : ((2 * X - s : ℕ) : ℝ) = 2 * X - s := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have c2 : ((X - s : ℕ) : ℝ) = X - s := by rw [Nat.cast_sub (by omega)]
    rw [c1] at h1; rw [c2] at h2
    have hsX : (s : ℝ) ≤ X := by exact_mod_cast (show s ≤ X by omega)
    have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
    have e : (2 * (X : ℝ) - s) / (PP (Qz z) * VV (Qz z)) - ((X : ℝ) - s) / (PP (Qz z) * VV (Qz z)) =
        X / (PP (Qz z) * VV (Qz z)) := by field_simp; ring
    nlinarith
  -- Step D
  have hS : (S.card : ℝ) = cpair (Qz z) ((s' : ℤ) - s) := card_pair_eq z s s'
  have hcp := cpair_le (Qz z) (Qz_spec z) ((s' : ℤ) - s)
  have hcp0 := cpair_nonneg (Qz z) (Qz_spec z) ((s' : ℤ) - s)
  have hD : 2 / VV (Qz z) * ∑ _c ∈ S, ((X : ℝ) / (PP (Qz z) * VV (Qz z)) - 3 * δ₁ * X) ≤
      2 / VV (Qz z) * ∑ c ∈ S, ∑ n ∈ (Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod (PP (Qz z))) = c),
        vonMangoldt (n - s) :=
    mul_le_mul_of_nonneg_left (sum_le_sum hBC) (by positivity)
  rw [sum_const, nsmul_eq_mul, hS] at hD
  have hX0 : (0:ℝ) ≤ X := Nat.cast_nonneg X
  have hfin : (X : ℝ) * ld (Qz z) ((s' : ℤ) - s) - δ * X ≤
      2 / VV (Qz z) * (cpair (Qz z) ((s' : ℤ) - s) * ((X : ℝ) / (PP (Qz z) * VV (Qz z)) - 3 * δ₁ * X)) := by
    have e : 2 / VV (Qz z) * (cpair (Qz z) ((s' : ℤ) - s) * ((X : ℝ) / (PP (Qz z) * VV (Qz z)) - 3 * δ₁ * X)) =
        X * ld (Qz z) ((s' : ℤ) - s) - cpair (Qz z) ((s' : ℤ) - s) * (δ * X / PP (Qz z)) := by
      unfold ld; simp only [δ₁]; field_simp; ring
    rw [e]
    have : cpair (Qz z) ((s' : ℤ) - s) * (δ * X / PP (Qz z)) ≤ δ * X := by
      calc cpair (Qz z) ((s' : ℤ) - s) * (δ * X / PP (Qz z)) ≤ (PP (Qz z) : ℝ) * (δ * X / PP (Qz z)) :=
            mul_le_mul_of_nonneg_right hcp (by positivity)
        _ = δ * X := by field_simp
    linarith
  linarith

/-- `ψ(Y) ≤ log Y·(π(Y) + (√Y+1)(log₂Y+1))` -/
lemma psi_le (Y : ℕ) : ∑ m ∈ Icc 1 Y, vonMangoldt m ≤
    Real.log Y * (((Icc 1 Y).filter Nat.Prime).card + (Nat.sqrt Y + 1) * (Nat.log 2 Y + 1)) := by
  have hsplit : ∑ m ∈ Icc 1 Y, vonMangoldt m =
      ∑ m ∈ (Icc 1 Y).filter Nat.Prime, vonMangoldt m + ∑ m ∈ Icc 1 Y, hp m := by
    rw [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl; intro m _
    unfold hp; split_ifs <;> simp
  rw [hsplit]
  have h1 : ∑ m ∈ (Icc 1 Y).filter Nat.Prime, vonMangoldt m ≤ ((Icc 1 Y).filter Nat.Prime).card * Real.log Y := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum; intro m hm
    simp only [mem_filter, mem_Icc] at hm
    exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hm.1.1) (by exact_mod_cast hm.1.2))
  have h2 := sum_hp_le Y
  nlinarith

/-- **the diagonal** -/
lemma diag_le (z X s : ℕ) (hs : 4 * s ≤ X) (hse : Even s) :
    ∑ n ∈ Ioc X (2 * X), (vonMangoldt (n - s) - Lz z (n - s)) ^ 2 ≤
      Real.log (2 * X) * ∑ m ∈ Icc 1 (2 * X), vonMangoldt m + X * (2 / VV (Qz z)) ^ 2 := by
  have hV : 0 < VV (Qz z) := Vz_pos z
  have h1 : ∀ n ∈ Ioc X (2 * X), (vonMangoldt (n - s) - Lz z (n - s)) ^ 2 ≤
      vonMangoldt (n - s) ^ 2 + (2 / VV (Qz z)) ^ 2 := by
    intro n _
    have ha := (vonMangoldt_nonneg : 0 ≤ vonMangoldt (n - s))
    have hb := Lz_nonneg z (n - s)
    have hb2 := Lz_le z (n - s)
    nlinarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have h2 : ∑ n ∈ Ioc X (2 * X), vonMangoldt (n - s) ^ 2 ≤ ∑ m ∈ Icc 1 (2 * X), vonMangoldt m ^ 2 := by
    rw [← sum_image (s := Ioc X (2 * X)) (g := fun n => n - s) (f := fun m => vonMangoldt m ^ 2)
      (fun a ha b hb h => by simp only [mem_coe, mem_Ioc] at ha hb; simp only at h; omega)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm; simp only [mem_image, mem_Ioc] at hm; obtain ⟨n, hn, rfl⟩ := hm
      simp only [mem_Icc]; omega
    · intro _ _ _; positivity
  have h3 : ∑ m ∈ Icc 1 (2 * X), vonMangoldt m ^ 2 ≤ Real.log (2 * X) * ∑ m ∈ Icc 1 (2 * X), vonMangoldt m := by
    rw [mul_sum]
    apply sum_le_sum; intro m hm
    simp only [mem_Icc] at hm
    have hl : vonMangoldt m ≤ Real.log (2 * X) :=
      vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast hm.2))
    have := (vonMangoldt_nonneg : 0 ≤ vonMangoldt m)
    nlinarith
  have e : ((2 * X - X : ℕ) : ℝ) = X := by rw [show 2 * X - X = X by omega]
  rw [e]
  linarith

end E7.FL2

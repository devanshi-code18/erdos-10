import E7.Capacity

/-!
# E7 / Theorem 10.2 `thm:barriers-capacity` (capacity criterion)

`E_k(H)` = the `k`-subsets of `[0,H)`, `s(A) = Σ_{a∈A} 2^a`, `𝒰 = {A : gcd(β − s(A), W) = 1}`,
`ρ_H = H^k/(k!·C(H,k))`. For `k ≥ 3`, `H ≥ 2k`, `W` odd squarefree, `β ∈ ℤ`:
`|𝒰 ∩ E_k(H)|/C(H,k) ≥ 1 − ρ_H Σ_{q∣W, d_q<H} (1 + d_q/H)^k M_3(q) − ρ_H ω'/H`,
`ω' = #{q ∣ W : d_q ≥ H} ≤ log₂W/log₂(H+1)` (`capacity_criterion`, `omega_le`).
-/

open Finset BigOperators E7.Korobov E7.Capacity

namespace E7.CapCrit

/-- `s(A)` -/
def sA (A : Finset ℕ) : ℕ := ∑ a ∈ A, 2 ^ a

/-- `M_3(q)`, total in `q` -/
noncomputable def M3 (q : ℕ) : ℝ := if h : q ≠ 0 then @M q 3 ⟨h⟩ else 0

/-- `k!·#{A ∈ E_k(H) : P(s(A))} ≤ #{a ∈ [0,H)^k : P(Σ 2^{a_i})}` (orderings) -/
lemma fact_mul_card_le (k H : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    k.factorial * ((powersetCard k (range H)).filter (fun A => P (sA A))).card ≤
      (univ.filter (fun a : Fin k → Fin H => P (∑ i, 2 ^ (a i : ℕ)))).card := by
  set S := (powersetCard k (range H)).filter (fun A => P (sA A))
  have hk : ∀ A ∈ S, A.card = k := fun A hA => (mem_powersetCard.mp (mem_filter.mp hA).1).2
  have hsub : ∀ A ∈ S, A ⊆ range H := fun A hA => (mem_powersetCard.mp (mem_filter.mp hA).1).1
  -- (A, σ) ↦ the tuple i ↦ (A.orderEmbOfFin) (σ i)
  let f : (Σ _A : S, Equiv.Perm (Fin k)) → (Fin k → Fin H) := fun x i =>
    ⟨(x.1.1.orderEmbOfFin (hk x.1.1 x.1.2)) (x.2 i), by
      exact mem_range.mp (hsub x.1.1 x.1.2 (Finset.orderEmbOfFin_mem x.1.1 (hk x.1.1 x.1.2) (x.2 i)))⟩
  have hcardL : (univ : Finset (Σ _A : S, Equiv.Perm (Fin k))).card = S.card * k.factorial := by
    rw [card_univ, Fintype.card_sigma]
    simp only [Fintype.card_perm, Fintype.card_fin, sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
  rw [mul_comm, ← hcardL]
  apply card_le_card_of_injOn f
  · intro x _
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hP := (mem_filter.mp x.1.2).2
    unfold sA at hP
    have h1 : ∑ a ∈ x.1.1, 2 ^ a = ∑ i, 2 ^ (x.1.1.orderEmbOfFin (hk x.1.1 x.1.2) i) := by
      conv_lhs => rw [← Finset.image_orderEmbOfFin_univ x.1.1 (hk x.1.1 x.1.2)]
      rw [sum_image (fun a _ b _ h => (x.1.1.orderEmbOfFin (hk x.1.1 x.1.2)).injective h)]
    have h2 : ∑ a ∈ x.1.1, 2 ^ a = ∑ i, 2 ^ ((f x i : Fin H) : ℕ) := by
      rw [h1]; exact (Equiv.sum_comp x.2 (fun i => 2 ^ (x.1.1.orderEmbOfFin (hk x.1.1 x.1.2) i))).symm
    rw [← h2]; exact hP
  · intro x _ y _ hxy
    have hval : ∀ i, (x.1.1.orderEmbOfFin (hk x.1.1 x.1.2)) (x.2 i) =
        (y.1.1.orderEmbOfFin (hk y.1.1 y.1.2)) (y.2 i) := fun i => congrArg Fin.val (congrFun hxy i)
    have hA : x.1.1 = y.1.1 := by
      rw [← Finset.image_orderEmbOfFin_univ x.1.1 (hk x.1.1 x.1.2),
        ← Finset.image_orderEmbOfFin_univ y.1.1 (hk y.1.1 y.1.2)]
      ext v; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨y.2 (x.2.symm i), by rw [← hval]; simp⟩
      · rintro ⟨i, rfl⟩; exact ⟨x.2 (y.2.symm i), by rw [hval]; simp⟩
    obtain ⟨⟨A, hAS⟩, σ⟩ := x
    obtain ⟨⟨B, hBS⟩, τ⟩ := y
    simp only at hA
    subst hA
    have hστ : σ = τ := by
      ext i
      have := hval i
      simp only at this
      exact congrArg Fin.val ((A.orderEmbOfFin (hk A hAS)).injective this)
    subst hστ
    rfl

/-- each residue class mod `d` has at most `H/d + 1` members in `[0,H)` -/
lemma card_class_le (H d b : ℕ) (hd : 0 < d) :
    (univ.filter (fun x : Fin H => (x : ℕ) % d = b)).card ≤ H / d + 1 := by
  calc _ ≤ (range (H / d + 1)).card := by
        apply card_le_card_of_injOn (fun x : Fin H => (x : ℕ) / d)
        · intro x _; rw [mem_coe, mem_range]
          show (x : ℕ) / d < H / d + 1
          have := Nat.div_le_div_right (c := d) (show (x : ℕ) ≤ H by have := x.isLt; omega); omega
        · intro x hx y hy h
          rw [mem_coe, mem_filter] at hx hy
          simp only at h
          apply Fin.ext
          rw [← Nat.div_add_mod (x : ℕ) d, ← Nat.div_add_mod (y : ℕ) d, h, hx.2, hy.2]
    _ = H / d + 1 := card_range _

section
variable {q : ℕ} [hq : Fact q.Prime]

/-- tuples in `[0,H)^k` with `Σ 2^{a_i} ≡ β`: at most `(H+d)^k μ^{*k}(β)` -/
lemma tuples_le (hq2 : q ≠ 2) (k H : ℕ) (β : ZMod q) :
    ((univ.filter (fun a : Fin k → Fin H => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = β)).card : ℝ) ≤
      ((H : ℝ) + ordT q) ^ k * conv q k β := by
  have hT : 0 < ordT q := ordT_pos (hq.out.odd_of_ne_two hq2)
  set d := ordT q
  have hdr : (0:ℝ) < d := by exact_mod_cast hT
  set A := univ.filter (fun a : Fin k → Fin H => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = β)
  set B := univ.filter (fun b : Fin k → Fin d => (((∑ i, 2 ^ (b i : ℕ) : ℕ)) : ZMod q) = β)
  let red : (Fin k → Fin H) → (Fin k → Fin d) := fun a i => ⟨(a i : ℕ) % d, Nat.mod_lt _ hT⟩
  have hmaps : ∀ a ∈ A, red a ∈ B := by
    intro a ha
    simp only [A, B, mem_filter, mem_univ, true_and] at ha ⊢
    rw [← ha]; push_cast
    apply sum_congr rfl; intro i _
    exact pow_mod_orderOf _ _
  have h1 : A.card ≤ B.card * (H / d + 1) ^ k := by
    rw [card_eq_sum_card_fiberwise (f := red) (t := B) (fun a ha => hmaps a ha)]
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum; intro b _
    calc (A.filter (fun a => red a = b)).card
        ≤ (Fintype.piFinset (fun i => (univ : Finset (Fin H)).filter (fun x : Fin H => (x : ℕ) % d = b i))).card := by
          apply card_le_card; intro a ha
          simp only [mem_filter] at ha
          rw [Fintype.mem_piFinset]; intro i
          simp only [mem_filter, mem_univ, true_and]
          have := congrFun ha.2 i
          simp only [red, Fin.ext_iff] at this
          exact this
      _ = ∏ i, ((univ : Finset (Fin H)).filter (fun x : Fin H => (x : ℕ) % d = b i)).card := Fintype.card_piFinset _
      _ ≤ ∏ _i : Fin k, (H / d + 1) := Finset.prod_le_prod' (fun i _ => card_class_le H d _ hT)
      _ = (H / d + 1) ^ k := by simp
  have hB : (B.card : ℝ) = (d : ℝ) ^ k * conv q k β := by
    have e : conv q k β = (B.card : ℝ) / (d : ℝ) ^ k := rfl
    rw [e]; field_simp
  have h2 : ((H / d + 1 : ℕ) : ℝ) * d ≤ H + d := by
    have := Nat.div_mul_le_self H d
    push_cast
    have : ((H / d : ℕ) : ℝ) * d ≤ H := by exact_mod_cast this
    linarith
  have hconv : 0 ≤ conv q k β := by unfold conv; positivity
  calc (A.card : ℝ) ≤ (B.card : ℝ) * ((H / d + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast h1
    _ = conv q k β * (((H / d + 1 : ℕ) : ℝ) * d) ^ k := by rw [hB, mul_pow]; ring
    _ ≤ conv q k β * ((H : ℝ) + d) ^ k := by
        apply mul_le_mul_of_nonneg_left _ hconv
        exact pow_le_pow_left₀ (by positivity) h2 k
    _ = _ := by ring

/-- if `d ≥ H`, the first `k − 1` exponents determine the last: at most `H^{k−1}` tuples -/
lemma tuples_large (hq2 : q ≠ 2) (k H : ℕ) (hk : 1 ≤ k) (hdH : H ≤ ordT q) (β : ZMod q) :
    (univ.filter (fun a : Fin k → Fin H => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = β)).card ≤ H ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  calc _ ≤ (univ : Finset (Fin m → Fin H)).card := by
        apply card_le_card_of_injOn (fun a => Fin.init a)
        · intro a _; exact mem_coe.mpr (mem_univ _)
        · intro a ha b hb h
          rw [mem_coe, mem_filter] at ha hb
          simp only at h
          have hs : ∀ c : Fin (m + 1) → Fin H, (((∑ i, 2 ^ (c i : ℕ) : ℕ)) : ZMod q) =
              (((∑ i : Fin m, 2 ^ (Fin.init c i : ℕ) : ℕ)) : ZMod q) + 2 ^ (c (Fin.last m) : ℕ) := by
            intro c; rw [Fin.sum_univ_castSucc]; push_cast; rfl
          have hl : (2 : ZMod q) ^ (a (Fin.last m) : ℕ) = 2 ^ (b (Fin.last m) : ℕ) := by
            have e1 := hs a; have e2 := hs b
            rw [ha.2, h] at e1; rw [hb.2] at e2
            linear_combination e2 - e1
          have hl' : a (Fin.last m) = b (Fin.last m) :=
            Fin.ext (pow_inj' hq2 (lt_of_lt_of_le (a _).isLt hdH) (lt_of_lt_of_le (b _).isLt hdH) hl)
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · exact hl'
          · exact congrFun h j
    _ = H ^ (m + 1 - 1) := by rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; rfl

end

/-- per prime: `k!·#{A ∈ E_k(H) : q ∣ β − s(A)} ≤ (H+d)^k M_3(q)`, or `≤ H^{k−1}` if `d ≥ H` -/
lemma count_prime (q k H : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hk : 3 ≤ k) (β : ℤ) :
    (k.factorial : ℝ) * ((powersetCard k (range H)).filter (fun A => (q : ℤ) ∣ β - sA A)).card ≤
      if ordT q < H then ((H : ℝ) + ordT q) ^ k * M3 q else (H : ℝ) ^ (k - 1) := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hfilt : (powersetCard k (range H)).filter (fun A => (q : ℤ) ∣ β - sA A) =
      (powersetCard k (range H)).filter (fun A => (((sA A : ℕ)) : ZMod q) = (β : ZMod q)) := by
    apply filter_congr; intro A _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    constructor
    · intro h; linear_combination -h
    · intro h; rw [h, sub_self]
  rw [hfilt]
  have h1 := fact_mul_card_le k H (fun n => ((n : ℕ) : ZMod q) = (β : ZMod q))
  have h1r : (k.factorial : ℝ) * ((powersetCard k (range H)).filter
      (fun A => (((sA A : ℕ)) : ZMod q) = (β : ZMod q))).card ≤
      ((univ.filter (fun a : Fin k → Fin H => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = (β : ZMod q))).card : ℝ) := by
    exact_mod_cast h1
  split_ifs with hd
  · refine h1r.trans ((tuples_le hq2 k H _).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hM3 : M3 q = M q 3 := by unfold M3; rw [dif_pos hq.ne_zero]
    rw [hM3]
    exact (conv_le_M q k _).trans (capacity_a q k (hq.odd_of_ne_two hq2) hk)
  · push_neg at hd
    refine h1r.trans ?_
    exact_mod_cast tuples_large hq2 k H (by omega) hd _

/-- **Theorem 10.2** -/
theorem capacity_criterion (k H W : ℕ) (β : ℤ) (hk : 3 ≤ k) (hH : 2 * k ≤ H) (hW : Odd W)
    (_hWsq : Squarefree W) :
    ((((powersetCard k (range H)).filter (fun A => Int.gcd (β - sA A) W = 1)).card : ℝ) /
        (Nat.choose H k : ℝ)) ≥
      1 - (H : ℝ) ^ k / (k.factorial * (Nat.choose H k : ℝ)) *
          ∑ q ∈ W.primeFactors.filter (fun q => ordT q < H), (1 + (ordT q : ℝ) / H) ^ k * M3 q -
        (H : ℝ) ^ k / (k.factorial * (Nat.choose H k : ℝ)) *
          ((W.primeFactors.filter (fun q => H ≤ ordT q)).card : ℝ) / H := by
  set E := powersetCard k (range H)
  set C : ℝ := (Nat.choose H k : ℝ)
  have hkH : k ≤ H := by omega
  have hC : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos hkH)
  have hHr : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hEC : (E.card : ℝ) = C := by simp [E, C, card_powersetCard]
  set good := E.filter (fun A => Int.gcd (β - sA A) W = 1)
  set bad := E.filter (fun A => ¬ Int.gcd (β - sA A) W = 1)
  have hsplit : (E.card : ℝ) = good.card + bad.card := by
    rw [← card_filter_add_card_filter_not (s := E) (p := fun A => Int.gcd (β - sA A) W = 1)]; push_cast; rfl
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hbad : bad ⊆ W.primeFactors.biUnion (fun q => E.filter (fun A => (q : ℤ) ∣ β - sA A)) := by
    intro A hA
    simp only [bad, mem_filter] at hA
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hA.2
    rw [mem_biUnion]
    refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)), hW0⟩,
      mem_filter.mpr ⟨hA.1, ?_⟩⟩
    exact (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_left _ _)
  have hbadle : (bad.card : ℝ) ≤ ∑ q ∈ W.primeFactors, ((E.filter (fun A => (q : ℤ) ∣ β - sA A)).card : ℝ) := by
    exact_mod_cast (card_le_card hbad).trans card_biUnion_le
  have hq2 : ∀ q ∈ W.primeFactors, q.Prime ∧ q ≠ 2 := by
    intro q hq
    have h := Nat.mem_primeFactors.mp hq
    refine ⟨h.1, ?_⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hW) (even_iff_two_dvd.mpr h.2.1)
  have hsum : (k.factorial : ℝ) * ∑ q ∈ W.primeFactors, ((E.filter (fun A => (q : ℤ) ∣ β - sA A)).card : ℝ) ≤
      ∑ q ∈ W.primeFactors, (if ordT q < H then ((H : ℝ) + ordT q) ^ k * M3 q else (H : ℝ) ^ (k - 1)) := by
    rw [mul_sum]
    exact sum_le_sum fun q hq => count_prime q k H (hq2 q hq).1 (hq2 q hq).2 hk β
  rw [sum_ite, sum_const, nsmul_eq_mul] at hsum
  have hrw : ∀ q, ((H : ℝ) + ordT q) ^ k = (H : ℝ) ^ k * (1 + (ordT q : ℝ) / H) ^ k := by
    intro q; rw [← mul_pow]; congr 1; field_simp
  simp_rw [hrw] at hsum
  have hms : ∑ q ∈ W.primeFactors.filter (fun q => ordT q < H), (H : ℝ) ^ k * (1 + (ordT q : ℝ) / H) ^ k * M3 q =
      (H : ℝ) ^ k * ∑ q ∈ W.primeFactors.filter (fun q => ordT q < H), (1 + (ordT q : ℝ) / H) ^ k * M3 q := by
    rw [mul_sum]; apply sum_congr rfl; intro q _; ring
  rw [hms] at hsum
  have hHk : (H : ℝ) ^ (k - 1) = (H : ℝ) ^ k / H := by
    rw [eq_div_iff hHr.ne', ← pow_succ]; congr 1; omega
  rw [hHk] at hsum
  set S := ∑ q ∈ W.primeFactors.filter (fun q => ordT q < H), (1 + (ordT q : ℝ) / H) ^ k * M3 q
  set ω := ((W.primeFactors.filter (fun q => H ≤ ordT q)).card : ℝ)
  have hω : ((W.primeFactors.filter (fun q => ¬ ordT q < H)).card : ℝ) = ω := by
    simp only [ω, not_lt]
  rw [hω] at hsum
  -- divide
  have hbad2 : (bad.card : ℝ) / C ≤ (H : ℝ) ^ k / (k.factorial * C) * S + (H : ℝ) ^ k / (k.factorial * C) * ω / H := by
    have h3 : (k.factorial : ℝ) * bad.card ≤ (H : ℝ) ^ k * S + ω * ((H : ℝ) ^ k / H) := by
      have := mul_le_mul_of_nonneg_left hbadle hf.le; linarith
    rw [div_le_iff₀ hC]
    have e : ((H : ℝ) ^ k / (k.factorial * C) * S + (H : ℝ) ^ k / (k.factorial * C) * ω / H) * C =
        ((H : ℝ) ^ k * S + ω * ((H : ℝ) ^ k / H)) / k.factorial := by field_simp
    rw [e, le_div_iff₀ hf]; linarith
  have hgood : (good.card : ℝ) / C = 1 - (bad.card : ℝ) / C := by
    rw [eq_sub_iff_add_eq, ← add_div, ← hsplit, hEC, div_self hC.ne']
  rw [ge_iff_le, hgood]
  linarith

/-- `ω' ≤ log₂ W / log₂(H+1)` -/
theorem omega_le (H W : ℕ) (hH : 1 ≤ H) (hW : W ≠ 0) :
    ((W.primeFactors.filter (fun q => H ≤ ordT q)).card : ℝ) ≤ Real.logb 2 W / Real.logb 2 (H + 1) := by
  set Ω := W.primeFactors.filter (fun q => H ≤ ordT q)
  have hge : ∀ q ∈ Ω, H + 1 ≤ q := by
    intro q hq
    simp only [Ω, mem_filter, Nat.mem_primeFactors] at hq
    obtain ⟨⟨hp, _, _⟩, hd⟩ := hq
    haveI : Fact q.Prime := ⟨hp⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h0 : ¬ IsOfFinOrder (2 : ZMod 2) := by
        rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨n, hn, h⟩
        rw [show (2 : ZMod 2) = 0 from rfl, zero_pow (by omega)] at h; exact zero_ne_one h
      have : ordT 2 = 0 := orderOf_eq_zero_iff.mpr h0
      omega
    have hdvd : ordT q ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one (E7.Capacity.two_ne_zero' hq2)
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hdvd
    have := hp.two_le
    omega
  have hprod : (H + 1) ^ Ω.card ≤ W := by
    calc (H + 1) ^ Ω.card = ∏ _q ∈ Ω, (H + 1) := by rw [prod_const]
      _ ≤ ∏ q ∈ Ω, q := Finset.prod_le_prod' hge
      _ ≤ ∏ q ∈ W.primeFactors, q := Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
          (fun q hq _ => (Nat.prime_of_mem_primeFactors hq).one_le)
      _ ≤ W := Nat.le_of_dvd (Nat.pos_of_ne_zero hW) (Nat.prod_primeFactors_dvd W)
  have hl : (Ω.card : ℝ) * Real.log (H + 1) ≤ Real.log W := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast hprod
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hlog : 0 < Real.log ((H : ℝ) + 1) := Real.log_pos (by linarith)
  rw [Real.logb, Real.logb, div_div_div_cancel_right₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
    le_div_iff₀ hlog]
  exact hl

/-- `ρ_H = H^k/(k!·C(H,k))` satisfies `1 ≤ ρ_H ≤ (H/(H−k+1))^k` (`= 1 + O(k²/H)`) -/
theorem rho_bounds (k H : ℕ) (hkH : k ≤ H) :
    1 ≤ (H : ℝ) ^ k / (k.factorial * (Nat.choose H k : ℝ)) ∧
    (H : ℝ) ^ k / (k.factorial * (Nat.choose H k : ℝ)) ≤ ((H : ℝ) / (H + 1 - k : ℕ)) ^ k := by
  have hdf : (k.factorial * (Nat.choose H k : ℝ)) = (H.descFactorial k : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  rw [hdf]
  have hpos : (0:ℝ) < H.descFactorial k := by
    exact_mod_cast Nat.descFactorial_pos.mpr hkH
  have hle : (H.descFactorial k : ℝ) ≤ (H : ℝ) ^ k := by exact_mod_cast Nat.descFactorial_le_pow H k
  have hge : ((H + 1 - k : ℕ) : ℝ) ^ k ≤ H.descFactorial k := by exact_mod_cast Nat.pow_sub_le_descFactorial H k
  have hb : (0:ℝ) < (H + 1 - k : ℕ) := by exact_mod_cast (show 0 < H + 1 - k by omega)
  constructor
  · rw [le_div_iff₀ hpos, one_mul]; exact hle
  · rw [div_pow, div_le_div_iff₀ hpos (by positivity)]
    exact mul_le_mul_of_nonneg_left hge (by positivity)

/-- **10.18, arithmetic core**: the primes `q > Y₀` dividing `W` (`log₂ W ≤ A H`) have total
reciprocal mass at most `AH/(Y₀ log₂ Y₀)`. (The rest of Proposition 10.18 is a sieve-theoretic
necessity argument via Selberg's example and is not a formal statement.) -/
theorem sqlevel_mass (W Y₀ : ℕ) (A H : ℝ) (hW : W ≠ 0) (hY : 2 ≤ Y₀) (hWA : Real.logb 2 W ≤ A * H) :
    ∑ q ∈ W.primeFactors.filter (fun q => Y₀ < q), (1 : ℝ) / q ≤ A * H / (Y₀ * Real.logb 2 Y₀) := by
  set S := W.primeFactors.filter (fun q => Y₀ < q)
  have hY0 : (0:ℝ) < Y₀ := by exact_mod_cast (show 0 < Y₀ by omega)
  have hlY : 0 < Real.logb 2 Y₀ := Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < Y₀ by omega))
  have hprod : Y₀ ^ S.card ≤ W := by
    calc Y₀ ^ S.card = ∏ _q ∈ S, Y₀ := by rw [prod_const]
      _ ≤ ∏ q ∈ S, q := Finset.prod_le_prod' (fun q hq => (mem_filter.mp hq).2.le)
      _ ≤ ∏ q ∈ W.primeFactors, q := Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
          (fun q hq _ => (Nat.prime_of_mem_primeFactors hq).one_le)
      _ ≤ W := Nat.le_of_dvd (Nat.pos_of_ne_zero hW) (Nat.prod_primeFactors_dvd W)
  have hcard : (S.card : ℝ) * Real.logb 2 Y₀ ≤ A * H := by
    have : (S.card : ℝ) * Real.logb 2 Y₀ = Real.logb 2 ((Y₀ ^ S.card : ℕ) : ℝ) := by
      push_cast; rw [Real.logb_pow]
    rw [this]
    refine le_trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hprod)) hWA
  have h1 : ∑ q ∈ S, (1 : ℝ) / q ≤ S.card * (1 / Y₀) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum; intro q hq
    apply one_div_le_one_div_of_le hY0
    exact_mod_cast (mem_filter.mp hq).2.le
  calc ∑ q ∈ S, (1 : ℝ) / q ≤ S.card * (1 / Y₀) := h1
    _ = (S.card * Real.logb 2 Y₀) / (Y₀ * Real.logb 2 Y₀) := by field_simp
    _ ≤ A * H / (Y₀ * Real.logb 2 Y₀) := div_le_div_of_nonneg_right hcard (by positivity)

end E7.CapCrit

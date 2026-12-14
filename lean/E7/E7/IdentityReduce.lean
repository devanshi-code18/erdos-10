import E7.LaurentR

/-!
# Theorem `thm:barriers-identity`: integer column reduction

For integer rows `M_0, …, M_k ∈ ℤ^{s+1}`, linearly independent over `ℤ`, there is an automorphism `V` of `ℤ^{s+1}`
such that the rows `V(M_i)` have nonnegative entries, vanish before column `i`, are positive at column `i`, and the
last row is supported on column `k` (`reduce`). (A column Hermite reduction; the automorphisms are compositions of
`2 × 2` Bézout moves, shears and a sign change.)
-/

namespace E7.IdentityReduce

/-- dot product -/
def dot {n : ℕ} (x u : Fin n → ℤ) : ℤ := ∑ j, x j * u j

/-- linear independence over `ℤ` -/
def ZIndep {m n : ℕ} (M : Fin m → Fin n → ℤ) : Prop := ∀ c : Fin m → ℤ, ∑ i, c i • M i = 0 → c = 0

/-- extend an automorphism of `ℤ^s` to `ℤ^{s+1}`, fixing coordinate `0` -/
def consExt {s : ℕ} (V : (Fin s → ℤ) ≃+ (Fin s → ℤ)) : (Fin (s + 1) → ℤ) ≃+ (Fin (s + 1) → ℤ) where
  toFun x := Fin.cons (x 0) (V (Fin.tail x))
  invFun x := Fin.cons (x 0) (V.symm (Fin.tail x))
  left_inv x := by
    simp only [Fin.cons_zero, Fin.tail_cons, AddEquiv.symm_apply_apply]; exact Fin.cons_self_tail x
  right_inv x := by
    simp only [Fin.cons_zero, Fin.tail_cons, AddEquiv.apply_symm_apply]; exact Fin.cons_self_tail x
  map_add' x y := by
    funext j; refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp only [Fin.cons_succ, Pi.add_apply]
      rw [show Fin.tail (x + y) = Fin.tail x + Fin.tail y from rfl, map_add]; rfl

@[simp] lemma consExt_zero {s : ℕ} (V : (Fin s → ℤ) ≃+ (Fin s → ℤ)) (x : Fin (s + 1) → ℤ) :
    consExt V x 0 = x 0 := rfl
@[simp] lemma consExt_succ {s : ℕ} (V : (Fin s → ℤ) ≃+ (Fin s → ℤ)) (x : Fin (s + 1) → ℤ) (j : Fin s) :
    consExt V x j.succ = V (Fin.tail x) j := rfl

/-- a unimodular `2 × 2` move on coordinates `0, 1` -/
def mat01 {s : ℕ} (p q r t : ℤ) (h : p * t - q * r = 1) : (Fin (s + 2) → ℤ) ≃+ (Fin (s + 2) → ℤ) where
  toFun x := Fin.cons (p * x 0 + q * x 1) (Fin.cons (r * x 0 + t * x 1) (fun j => x j.succ.succ))
  invFun y := Fin.cons (t * y 0 - q * y 1) (Fin.cons (-r * y 0 + p * y 1) (fun j => y j.succ.succ))
  left_inv x := by
    funext j; refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
    · simp only [Fin.cons_zero, Fin.cons_one]
      show t * (p * x 0 + q * x 1) - q * (r * x 0 + t * x 1) = x 0
      linear_combination x 0 * h
    · show -r * (p * x 0 + q * x 1) + p * (r * x 0 + t * x 1) = x 1
      linear_combination x 1 * h
    · rfl
  right_inv y := by
    funext j; refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
    · show p * (t * y 0 - q * y 1) + q * (-r * y 0 + p * y 1) = y 0
      linear_combination y 0 * h
    · show r * (t * y 0 - q * y 1) + t * (-r * y 0 + p * y 1) = y 1
      linear_combination y 1 * h
    · rfl
  map_add' x y := by
    funext j; refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
    · show p * (x 0 + y 0) + q * (x 1 + y 1) = (p * x 0 + q * x 1) + (p * y 0 + q * y 1); ring
    · show r * (x 0 + y 0) + t * (x 1 + y 1) = (r * x 0 + t * x 1) + (r * y 0 + t * y 1); ring
    · rfl

@[simp] lemma mat01_zero {s : ℕ} (p q r t : ℤ) (h : p * t - q * r = 1) (x : Fin (s + 2) → ℤ) :
    mat01 p q r t h x 0 = p * x 0 + q * x 1 := rfl
@[simp] lemma mat01_one {s : ℕ} (p q r t : ℤ) (h : p * t - q * r = 1) (x : Fin (s + 2) → ℤ) :
    mat01 p q r t h x 1 = r * x 0 + t * x 1 := rfl
@[simp] lemma mat01_succ_succ {s : ℕ} (p q r t : ℤ) (h : p * t - q * r = 1) (x : Fin (s + 2) → ℤ)
    (j : Fin s) : mat01 p q r t h x j.succ.succ = x j.succ.succ := rfl

/-- Bézout data: for `(a, b) ≠ 0`, `d = gcd > 0`, `a = d a'`, `b = d b'`, `a' x + b' y = 1` -/
lemma bezout_data (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ d a' b' x y : ℤ, 0 < d ∧ a = d * a' ∧ b = d * b' ∧ a' * x + b' * y = 1 := by
  set d : ℤ := (Int.gcd a b : ℤ)
  have hd0 : 0 < d := by
    have : Int.gcd a b ≠ 0 := by
      intro h0; rcases Int.gcd_eq_zero_iff.1 h0 with ⟨h1, h2⟩; rcases hab with h | h <;> contradiction
    simp only [d]; omega
  obtain ⟨a', ha'⟩ : d ∣ a := Int.gcd_dvd_left _ _
  obtain ⟨b', hb'⟩ : d ∣ b := Int.gcd_dvd_right _ _
  have hbez : d = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
  refine ⟨d, a', b', Int.gcdA a b, Int.gcdB a b, hd0, ha', hb', ?_⟩
  have : d * (a' * Int.gcdA a b + b' * Int.gcdB a b) = d * 1 := by
    rw [mul_one]; nth_rewrite 2 [hbez]; rw [ha', hb']; ring
  exact mul_left_cancel₀ hd0.ne' this

lemma dot_succ {s : ℕ} (x u : Fin (s + 1) → ℤ) : dot x u = x 0 * u 0 + dot (Fin.tail x) (Fin.tail u) := by
  simp only [dot, Fin.sum_univ_succ, Fin.tail]

/-- **a functional is a multiple of a coordinate** after an automorphism -/
theorem fun_to_e0 (s : ℕ) (u : Fin (s + 1) → ℤ) :
    ∃ (V : (Fin (s + 1) → ℤ) ≃+ (Fin (s + 1) → ℤ)) (g : ℤ), (g = 0 → u = 0) ∧ ∀ x, dot x u = g * V x 0 := by
  induction s with
  | zero =>
    refine ⟨AddEquiv.refl _, u 0, fun h => ?_, fun x => ?_⟩
    · funext j; fin_cases j; exact h
    · simp [dot, mul_comm]
  | succ s ih =>
    obtain ⟨V', g', hg', hV'⟩ := ih (Fin.tail u)
    by_cases h0 : u 0 = 0 ∧ g' = 0
    · refine ⟨consExt V', 0, fun _ => ?_, fun x => ?_⟩
      · funext j; refine Fin.cases h0.1 (fun j => ?_) j
        have := hg' h0.2; exact congrFun this j
      · rw [dot_succ, hV', h0.1, h0.2]; ring
    · obtain ⟨d, a', b', x₀, y₀, hd, ha, hb, hxy⟩ :=
        bezout_data (u 0) g' (by rw [not_and_or] at h0; exact h0)
      have hdet : a' * x₀ - b' * (-y₀) = 1 := by linarith
      refine ⟨(consExt V').trans (mat01 a' b' (-y₀) x₀ hdet), d, fun h => absurd h hd.ne', fun x => ?_⟩
      simp only [AddEquiv.trans_apply, mat01_zero, consExt_zero]
      rw [dot_succ, hV', show consExt V' x 1 = V' (Fin.tail x) 0 from rfl, ha, hb]; ring

/-- **a vector is a multiple of `e₀`** after an automorphism -/
theorem vec_to_e0 (s : ℕ) (v : Fin (s + 1) → ℤ) :
    ∃ (V : (Fin (s + 1) → ℤ) ≃+ (Fin (s + 1) → ℤ)) (g : ℤ), V v = Pi.single 0 g ∧ (v ≠ 0 → 0 < g) := by
  induction s with
  | zero =>
    by_cases hv : 0 ≤ v 0
    · refine ⟨AddEquiv.refl _, v 0, ?_, fun h => ?_⟩
      · funext j; fin_cases j; simp
      · rcases hv.lt_or_eq with h' | h'
        · exact h'
        · exfalso; apply h; funext j; fin_cases j; exact h'.symm
    · refine ⟨AddEquiv.neg _, -v 0, ?_, fun _ => by omega⟩
      funext j; fin_cases j; simp
  | succ s ih =>
    obtain ⟨V', g', hV', hg'⟩ := ih (Fin.tail v)
    have hV1 : ∀ j : Fin s, consExt V' v j.succ.succ = 0 := by
      intro j; rw [consExt_succ, hV']; simp
    by_cases h0 : v 0 = 0 ∧ g' = 0
    · refine ⟨consExt V', 0, ?_, fun hv => ?_⟩
      · funext j; refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
        · simpa using h0.1
        · rw [consExt_succ, hV']; simp [h0.2]
        · rw [hV1]; simp
      · exfalso; apply hv
        have ht : Fin.tail v = 0 := by
          by_contra ht; have := hg' ht; omega
        funext j; refine Fin.cases h0.1 (fun j => ?_) j
        exact congrFun ht j
    · obtain ⟨d, a', b', x₀, y₀, hd, ha, hb, hxy⟩ :=
        bezout_data (v 0) g' (by rw [not_and_or] at h0; exact h0)
      have hdet : x₀ * a' - y₀ * (-b') = 1 := by linarith
      refine ⟨(consExt V').trans (mat01 x₀ y₀ (-b') a' hdet), d, ?_, fun _ => hd⟩
      have h1 : consExt V' v 1 = g' := by
        rw [show (1 : Fin (s + 2)) = (0 : Fin (s + 1)).succ from rfl, consExt_succ, hV']; simp
      funext j; refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
      · simp only [AddEquiv.trans_apply, mat01_zero, consExt_zero, h1, Pi.single_eq_same]
        rw [ha, hb]; linear_combination d * hxy
      · simp only [AddEquiv.trans_apply]
        rw [show ((0 : Fin (s + 1)).succ : Fin (s + 2)) = 1 from rfl, mat01_one, consExt_zero, h1, ha, hb]
        simp; ring
      · simp only [AddEquiv.trans_apply, mat01_succ_succ, hV1]; simp

/-- sign change of coordinate `0` and a shear `x_j ↦ x_j + c·σx_0` -/
def shear {s : ℕ} (σ c : ℤ) (hσ : σ * σ = 1) : (Fin (s + 1) → ℤ) ≃+ (Fin (s + 1) → ℤ) where
  toFun x := Fin.cons (σ * x 0) (fun j => x j.succ + c * (σ * x 0))
  invFun y := Fin.cons (σ * y 0) (fun j => y j.succ - c * y 0)
  left_inv x := by
    funext j; refine Fin.cases ?_ (fun j => ?_) j
    · show σ * (σ * x 0) = x 0; rw [← mul_assoc, hσ, one_mul]
    · show x j.succ + c * (σ * x 0) - c * (σ * x 0) = x j.succ; ring
  right_inv y := by
    funext j; refine Fin.cases ?_ (fun j => ?_) j
    · show σ * (σ * y 0) = y 0; rw [← mul_assoc, hσ, one_mul]
    · show y j.succ - c * y 0 + c * (σ * (σ * y 0)) = y j.succ; rw [← mul_assoc σ σ, hσ, one_mul]; ring
  map_add' x y := by
    funext j; refine Fin.cases ?_ (fun j => ?_) j
    · show σ * (x 0 + y 0) = σ * x 0 + σ * y 0; ring
    · show x j.succ + y j.succ + c * (σ * (x 0 + y 0)) =
        (x j.succ + c * (σ * x 0)) + (y j.succ + c * (σ * y 0)); ring

@[simp] lemma shear_zero {s : ℕ} (σ c : ℤ) (hσ : σ * σ = 1) (x : Fin (s + 1) → ℤ) :
    shear σ c hσ x 0 = σ * x 0 := rfl
@[simp] lemma shear_succ {s : ℕ} (σ c : ℤ) (hσ : σ * σ = 1) (x : Fin (s + 1) → ℤ) (j : Fin s) :
    shear σ c hσ x j.succ = x j.succ + c * (σ * x 0) := rfl

/-- clearing denominators of a finite family of rationals -/
lemma clear_denoms {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ D : ℤ, D ≠ 0 ∧ ∃ z : ι → ℤ, ∀ i, (z i : ℚ) = D * q i := by
  classical
  set D : ℤ := ∏ i, ((q i).den : ℤ)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (q i).den_nz
  have hdvd : ∀ i, ((q i).den : ℤ) ∣ D := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  refine ⟨D, hD, fun i => (D / (q i).den) * (q i).num, fun i => ?_⟩
  have h1 : ((D / (q i).den : ℤ) : ℚ) * ((q i).den : ℚ) = D := by
    exact_mod_cast Int.ediv_mul_cancel (hdvd i)
  rw [Int.cast_mul, ← Rat.mul_den_eq_num, ← h1]; ring

/-- **separating functional**: a vector vanishing on all rows but the first -/
theorem exists_sep {k s : ℕ} (M : Fin (k + 2) → Fin (s + 1) → ℤ) (hM : ZIndep M) :
    ∃ u, (∀ i : Fin (k + 1), dot (M i.succ) u = 0) ∧ dot (M 0) u ≠ 0 := by
  set Mq : Fin (k + 2) → Fin (s + 1) → ℚ := fun i j => (M i j : ℚ)
  set p : Submodule ℚ (Fin (s + 1) → ℚ) := Submodule.span ℚ (Set.range fun i : Fin (k + 1) => Mq i.succ)
  have hx : Mq 0 ∉ p := by
    intro hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
    obtain ⟨D, hD, z, hz⟩ := clear_denoms c
    have key : ∑ i, (Fin.cons (-D) z : Fin (k + 2) → ℤ) i • M i = 0 := by
      funext j
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      have hj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Mq] at hj
      have : ((-D * M 0 j + ∑ i : Fin (k + 1), z i * M i.succ j : ℤ) : ℚ) = 0 := by
        push_cast
        simp only [hz]
        rw [← hj, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun x _ => by ring
      exact_mod_cast this
    have := congrFun (hM _ key) 0
    simp only [Fin.cons_zero, Pi.zero_apply, neg_eq_zero] at this
    exact hD this
  obtain ⟨f, hf0, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hfv : ∀ i : Fin (k + 1), f (Mq i.succ) = 0 := by
    intro i
    have : f (Mq i.succ) ∈ p.map f := Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
    rw [hfp] at this; exact this
  set w : Fin (s + 1) → ℚ := fun j => f (fun j' => if j = j' then 1 else 0)
  have hfw : ∀ x, f x = ∑ j, x j * w j := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ f x]; simp [w, smul_eq_mul]
  obtain ⟨D, hD, u, hu⟩ := clear_denoms w
  have hdot : ∀ i, ((dot (M i) u : ℤ) : ℚ) = D * f (Mq i) := by
    intro i
    rw [hfw, dot]; push_cast
    simp only [hu, Mq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨u, fun i => ?_, fun h => ?_⟩
  · have := hdot i.succ; rw [hfv, mul_zero] at this; exact_mod_cast this
  · have := hdot 0; rw [h, Int.cast_zero] at this
    exact mul_ne_zero (by exact_mod_cast hD) hf0 this.symm

/-- **column reduction** to the shape of `IdentityPoly.Shape` -/
theorem reduce (k : ℕ) : ∀ (s : ℕ) (M : Fin (k + 1) → Fin (s + 1) → ℤ), ZIndep M →
    ∃ V : (Fin (s + 1) → ℤ) ≃+ (Fin (s + 1) → ℤ),
      (∀ i j, j.val < i.val → V (M i) j = 0) ∧ (∀ i, ∃ j, j.val = i.val ∧ 0 < V (M i) j) ∧
      (∀ j, k < j.val → V (M (Fin.last k)) j = 0) ∧ (∀ i j, 0 ≤ V (M i) j) := by
  induction k with
  | zero =>
    intro s M hM
    have hM0 : M 0 ≠ 0 := by
      intro h
      have := hM (fun _ => 1) (by simp [h])
      exact one_ne_zero (congrFun this 0)
    obtain ⟨V, g, hV, hg⟩ := vec_to_e0 s (M 0)
    have hg' := hg hM0
    have hi : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim i 0
    refine ⟨V, fun i j hij => ?_, fun i => ?_, fun j hj => ?_, fun i j => ?_⟩
    · rw [hi i] at hij; simp at hij
    · rw [hi i, hV]; exact ⟨0, rfl, by simpa using hg'⟩
    · rw [show Fin.last 0 = 0 from rfl, hV, Pi.single_apply, if_neg]; intro h; subst h; simp at hj
    · rw [hi i, hV, Pi.single_apply]; split_ifs <;> omega
  | succ k ih =>
    intro s M hM
    obtain ⟨u, hu1, hu0⟩ := exists_sep M hM
    obtain ⟨V₁, g, hg, hV₁⟩ := fun_to_e0 s u
    have hg0 : g ≠ 0 := fun h => hu0 (by rw [hg h]; simp [dot])
    set N := fun i => V₁ (M i)
    have hN0 : ∀ i : Fin (k + 1), N i.succ 0 = 0 := by
      intro i
      have := hV₁ (M i.succ)
      rw [hu1] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hg0
    have hN00 : N 0 0 ≠ 0 := by intro h; apply hu0; rw [hV₁]; simp only [N] at h; rw [h, mul_zero]
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := by
      rcases s with _ | s'
      · exfalso
        have h1 : N (0 : Fin (k + 1)).succ = 0 := by funext j; fin_cases j; exact hN0 0
        have hM1 : M (0 : Fin (k + 1)).succ = 0 := V₁.injective (by rw [map_zero]; exact h1)
        have := hM (Pi.single (0 : Fin (k + 1)).succ (1 : ℤ)) (by
          simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
            if_true]
          exact hM1)
        have h2 := congrFun this (0 : Fin (k + 1)).succ
        rw [Pi.single_eq_same, Pi.zero_apply] at h2
        exact one_ne_zero h2
      · exact ⟨s', rfl⟩
    set T : Fin (k + 1) → Fin (s' + 1) → ℤ := fun i => Fin.tail (N i.succ)
    have hT : ZIndep T := by
      intro c hc
      have h1 : ∑ i, c i • M i.succ = 0 := by
        apply V₁.injective
        rw [map_zero, map_sum]
        simp only [map_zsmul]
        funext j; refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          exact Finset.sum_eq_zero fun i _ => by rw [show V₁ (M i.succ) 0 = N i.succ 0 from rfl, hN0, mul_zero]
        · have := congrFun hc j
          simpa [T, N, Fin.tail, Finset.sum_apply] using this
      have := hM (Fin.cons 0 c) (by
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, zero_smul, zero_add]; exact h1)
      funext i; have := congrFun this i.succ; simpa using this
    obtain ⟨V', h1, h2, h3, h4⟩ := ih s' T hT
    set σ : ℤ := if 0 < N 0 0 then 1 else -1
    have hσ : σ * σ = 1 := by simp only [σ]; split_ifs <;> norm_num
    have hσN : 0 < σ * N 0 0 := by simp only [σ]; split_ifs with h <;> omega
    set c : ℤ := ∑ j, |V' (Fin.tail (N 0)) j|
    set W := V₁.trans ((consExt V').trans (shear σ c hσ))
    have hW : ∀ i, W (M i) = shear σ c hσ (consExt V' (N i)) := fun i => rfl
    have hWs : ∀ i : Fin (k + 1), W (M i.succ) = Fin.cons 0 (V' (T i)) := by
      intro i; funext j; refine Fin.cases ?_ (fun j => ?_) j
      · rw [hW, shear_zero, consExt_zero, hN0, mul_zero]; rfl
      · rw [hW, shear_succ, consExt_succ, consExt_zero, hN0, mul_zero, mul_zero, add_zero]; rfl
    have hW00 : W (M 0) 0 = σ * N 0 0 := by rw [hW, shear_zero, consExt_zero]
    have hW0 : ∀ j : Fin (s' + 1), W (M 0) j.succ = V' (Fin.tail (N 0)) j + c * (σ * N 0 0) := by
      intro j; rw [hW, shear_succ, consExt_succ, consExt_zero]
    refine ⟨W, fun i j hij => ?_, fun i => ?_, fun j hj => ?_, fun i j => ?_⟩
    · revert hij
      refine Fin.cases (fun hij => by simp at hij) (fun i hij => ?_) i
      rw [hWs]
      revert hij
      refine Fin.cases (fun _ => rfl) (fun j hij => ?_) j
      simp only [Fin.cons_succ]
      exact h1 i j (by simp at hij; omega)
    · refine Fin.cases ⟨0, rfl, by rw [hW00]; exact hσN⟩ (fun i => ?_) i
      obtain ⟨j, hj, hpos⟩ := h2 i
      exact ⟨j.succ, by simp [hj], by rw [hWs]; simpa using hpos⟩
    · rw [← Fin.succ_last, hWs]
      revert hj
      refine Fin.cases (fun hj => by simp at hj) (fun j hj => ?_) j
      simp only [Fin.cons_succ]
      exact h3 j (by simp at hj; omega)
    · refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases (by rw [hW00]; exact hσN.le) (fun j => ?_) j
        rw [hW0]
        have hle : |V' (Fin.tail (N 0)) j| ≤ c :=
          Finset.single_le_sum (f := fun j => |V' (Fin.tail (N 0)) j|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ j)
        have := neg_abs_le (V' (Fin.tail (N 0)) j)
        have hc0 : 0 ≤ c := (abs_nonneg _).trans hle
        nlinarith
      · rw [hWs]
        refine Fin.cases le_rfl (fun j => ?_) j
        simp only [Fin.cons_succ]
        exact h4 i j

end E7.IdentityReduce

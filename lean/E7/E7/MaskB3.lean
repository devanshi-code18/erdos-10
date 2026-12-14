import E7.MaskB2

/-!
# E7 / masked primes (b), part 3: `R_b` in the finite model, its second moment and bounded differences

With `L = ⌊log₂(X/(4k))⌋`, `s(a) = Σ_i 2^{a_i+1}` (`a : Fin k → Fin L`) and `x = 2X`:
* `Rb_eq`: `R_b(n) = RbF(proj ω, n)` for `n ∈ (X, 2X]` (`RbF` uses the finite-model weights `bF`);
* `shift_diff_mem`: `s(a) − s(a') ∈ B_{2k}` modulo `N_m` once `L < L_m`;
* `integral_RbF_sq`: `E RbF(n)² ≥ R_p(n)²`, and `≥ (1 + μ_k e^{−28k}) R_p(n)²` when all `n − s(a)` lie in one band
  of mask `k` with `2k ≤ r` (`R_p(n) = Σ_a 1_{n−s(a) prime} Λ(n − s(a))`);
* `FF_bdd`: flipping centre `i` moves `FF = Σ_{n∈(X,2X]} RbF(n)²` by at most
  `2N² e^{ω/2} log²x · e^{ω/2} · nhit(i)`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal
open ArithmeticFunction

namespace E7.Mask

/-- `L` and the shifts -/
abbrev LX (k X : ℕ) : ℕ := Erdos10.E1.exponentBoxLength k X
abbrev shX (k X : ℕ) (a : Fin k → Fin (LX k X)) : ℕ := Erdos10.E1.fixedShift k (LX k X) a

/-- `R_b` in the finite model -/
noncomputable def RbF (w : ℝ) (x : ℕ) (y : Ix x → Bool) (k X n : ℕ) : ℝ :=
  ∑ a : Fin k → Fin (LX k X), bF w x y (n - shX k X a) * vonMangoldt (n - shX k X a)

/-- the prime part of `R` -/
noncomputable def RRp (k X n : ℕ) : ℝ :=
  ∑ a : Fin k → Fin (LX k X), (if (n - shX k X a).Prime then vonMangoldt (n - shX k X a) else 0)

/-- `Σ_{n ∈ (X, 2X]} RbF(n)²` -/
noncomputable def FF (w : ℝ) (x : ℕ) (y : Ix x → Bool) (k X : ℕ) : ℝ :=
  ∑ n ∈ Ioc X (2 * X), RbF w x y k X n ^ 2

lemma shX_le (k X : ℕ) (hk : 1 ≤ k) (hX : 4 * k ≤ X) (a : Fin k → Fin (LX k X)) : 4 * shX k X a ≤ X :=
  le_trans (Nat.mul_le_mul_left 4 (E7.FL2.fixedShift_le k _ a)) (E7.FL2.box_le k X hk hX)

/-- the bridge from `[1, L]^k` to `Fin k → Fin L` -/
lemma sum_piFinset_bridge (k L : ℕ) (g : ℕ → ℝ) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 L), g (shift a) =
      ∑ a : Fin k → Fin L, g (Erdos10.E1.fixedShift k L a) := by
  symm
  apply sum_bij (fun a _ => E7.FL2.iota a)
  · intro a _; simp only [Fintype.mem_piFinset, mem_Icc]; intro i; simp only [E7.FL2.iota]; have := (a i).isLt; omega
  · intro a _ b _ h; exact E7.FL2.iota_inj h
  · intro b hb
    simp only [Fintype.mem_piFinset, mem_Icc] at hb
    refine ⟨fun i => ⟨b i - 1, by have := hb i; omega⟩, mem_univ _, ?_⟩
    funext i; simp only [E7.FL2.iota]; have := hb i; omega
  · intro a _; rfl

theorem Rb_eq (w : ℝ) (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) (k X n : ℕ) (hk : 1 ≤ k) (hX : 4 * k ≤ X)
    (hn : n ∈ Ioc X (2 * X)) : Rb w ω k X n = RbF w (2 * X) (proj (2 * X) ω) k X n := by
  rw [mem_Ioc] at hn
  unfold Rb RbF
  rw [sum_piFinset_bridge k (Nat.log 2 (X / (4 * k)))
    (fun s => if s < n then bw w ω (n - s) * vonMangoldt (n - s) else 0)]
  apply sum_congr rfl; intro a _
  have hs := shX_le k X hk hX a
  have hlt : Erdos10.E1.fixedShift k (Nat.log 2 (X / (4 * k))) a < n := by
    change shX k X a < n; omega
  simp only [if_pos hlt]
  rw [bw_eq w (2 * X) _ (by omega) ω]
  rfl

/-- sums of `k` powers lie in `B_k` -/
lemma sum_pow_mem_B (N L' : ℕ) {ι : Type*} (s : Finset ι) (e : ι → ℕ) (he : ∀ i ∈ s, e i < L') :
    ∑ i ∈ s, (2 : ZMod N) ^ e i ∈ B N L' s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [B]
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, add_comm s.card 1]
    have h1 := gens_mem_B1 N L' _ (pow_mem_gens N L' (e a) (he a (mem_insert_self a s)))
    exact B_add N L' 1 s.card (mem_add.mpr ⟨_, h1, _, ih (fun i hi => he i (mem_insert_of_mem hi)), rfl⟩)

/-- **shift differences lie in `B_{2k}`** -/
theorem shift_diff_mem (N L' k L : ℕ) (hL : L < L') (a a' : Fin k → Fin L) :
    ((Erdos10.E1.fixedShift k L a : ℕ) : ZMod N) - (Erdos10.E1.fixedShift k L a' : ℕ) ∈ B N L' (2 * k) := by
  unfold Erdos10.E1.fixedShift
  push_cast
  have h1 := sum_pow_mem_B N L' univ (fun i => (a i : ℕ) + 1) (fun i _ => by have := (a i).isLt; omega)
  have h2 := sum_pow_mem_B N L' univ (fun i => (a' i : ℕ) + 1) (fun i _ => by have := (a' i).isLt; omega)
  have h2' := B_neg N L' _ _ h2
  rw [card_univ, Fintype.card_fin] at h1 h2'
  have := B_add N L' k k (mem_add.mpr ⟨_, h1, _, h2', rfl⟩)
  rw [show k + k = 2 * k by ring] at this
  rw [sub_eq_add_neg]; exact this

lemma RbF_sq_expand (w : ℝ) (x : ℕ) (y : Ix x → Bool) (k X n : ℕ) :
    RbF w x y k X n ^ 2 = ∑ aa : (Fin k → Fin (LX k X)) × (Fin k → Fin (LX k X)),
      vonMangoldt (n - shX k X aa.1) * vonMangoldt (n - shX k X aa.2) *
        (bF w x y (n - shX k X aa.1) * bF w x y (n - shX k X aa.2)) := by
  unfold RbF; rw [sq, sum_mul_sum, ← Finset.sum_product']
  apply sum_congr rfl; intro aa _; ring

lemma RRp_sq_expand (k X n : ℕ) :
    RRp k X n ^ 2 = ∑ aa : (Fin k → Fin (LX k X)) × (Fin k → Fin (LX k X)),
      (if (n - shX k X aa.1).Prime then vonMangoldt (n - shX k X aa.1) else 0) *
        (if (n - shX k X aa.2).Prime then vonMangoldt (n - shX k X aa.2) else 0) := by
  unfold RRp; rw [sq, sum_mul_sum, ← Finset.sum_product']; rfl

/-- **the second moment of `R_b(n)`** -/
theorem integral_RbF_sq (w : ℝ) (hw : 0 ≤ w) (k X n : ℕ) (hn : n ≤ 2 * X) (c : ℝ) (hc0 : 0 ≤ c)
    (hpair : ∀ a a' : Fin k → Fin (LX k X), (n - shX k X a).Prime → (n - shX k X a').Prime →
      1 + c ≤ ∫ y, bF w (2 * X) y (n - shX k X a) * bF w (2 * X) y (n - shX k X a') ∂(lawX w (2 * X))) :
    (1 + c) * RRp k X n ^ 2 ≤ ∫ y, RbF w (2 * X) y k X n ^ 2 ∂(lawX w (2 * X)) := by
  classical
  simp_rw [RbF_sq_expand]
  rw [integral_finsetSum _ (fun _ _ => integrable_fin w _ _), RRp_sq_expand, mul_sum]
  apply sum_le_sum; intro aa _
  rw [integral_const_mul]
  by_cases h1 : (n - shX k X aa.1).Prime
  · by_cases h2 : (n - shX k X aa.2).Prime
    · rw [if_pos h1, if_pos h2]
      have hl : 0 ≤ vonMangoldt (n - shX k X aa.1) * vonMangoldt (n - shX k X aa.2) :=
        mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
      have := hpair aa.1 aa.2 h1 h2
      nlinarith
    · rw [if_neg h2]
      have : (fun y => bF w (2 * X) y (n - shX k X aa.1) * bF w (2 * X) y (n - shX k X aa.2)) = fun _ => 0 := by
        funext y; simp only [bF, h2, false_and, if_false, mul_zero]
      rw [this]; simp
  · rw [if_neg h1]
    have : (fun y => bF w (2 * X) y (n - shX k X aa.1) * bF w (2 * X) y (n - shX k X aa.2)) = fun _ => 0 := by
      funext y; simp only [bF, h1, false_and, if_false, zero_mul]
    rw [this]; simp

/-- the pair hypothesis holds with `c = 0` always, and with `c = μ_k e^{−28k}` in a common band -/
theorem pair_hyp_band (w : ℝ) (hw : 0 ≤ w) (k X n j : ℕ) (hn : n ≤ 2 * X)
    (hr : 2 * k ≤ rm (k, j)) (hL : LX k X < Lm (k, j))
    (hband : ∀ a : Fin k → Fin (LX k X), shX k X a ≤ n ∧ inBand (k, j) (n - shX k X a)) :
    ∀ a a' : Fin k → Fin (LX k X), (n - shX k X a).Prime → (n - shX k X a').Prime →
      1 + muk w k * Real.exp (-(28 * (k : ℝ))) ≤
        ∫ y, bF w (2 * X) y (n - shX k X a) * bF w (2 * X) y (n - shX k X a') ∂(lawX w (2 * X)) := by
  intro a a' hp hp'
  obtain ⟨hs, hb⟩ := hband a
  obtain ⟨hs', hb'⟩ := hband a'
  refine pair_ge_band w hw (2 * X) _ _ (by omega) (by omega) hp hp' k j hb hb' hr ?_
  rw [Nat.cast_sub hs', Nat.cast_sub hs]
  have := shift_diff_mem (Nm (k, j)) (Lm (k, j)) k (LX k X) hL a a'
  convert this using 1; ring

theorem pair_hyp_one (w : ℝ) (hw : 0 ≤ w) (k X n : ℕ) (hn : n ≤ 2 * X) :
    ∀ a a' : Fin k → Fin (LX k X), (n - shX k X a).Prime → (n - shX k X a').Prime →
      1 + 0 ≤ ∫ y, bF w (2 * X) y (n - shX k X a) * bF w (2 * X) y (n - shX k X a') ∂(lawX w (2 * X)) := by
  intro a a' hp hp'
  rw [add_zero]
  exact pair_ge_one w hw (2 * X) _ _ (by omega) (by omega) hp hp'

/-! ### bounded differences -/

lemma RbF_le (w : ℝ) (hw : 0 ≤ w) (x : ℕ) (y : Ix x → Bool) (k X n : ℕ) (hn : n ≤ x) :
    0 ≤ RbF w x y k X n ∧ RbF w x y k X n ≤ (LX k X : ℝ) ^ k * (Real.exp (w / 2) * Real.log x) := by
  constructor
  · exact sum_nonneg (fun a _ => mul_nonneg (bF_nonneg w x y _) vonMangoldt_nonneg)
  · calc RbF w x y k X n ≤ ∑ _a : Fin k → Fin (LX k X), Real.exp (w / 2) * Real.log x := by
          apply sum_le_sum; intro a _
          have h1 := bF_le w hw x y (n - shX k X a)
          have h2 : vonMangoldt (n - shX k X a) ≤ Real.log x := by
            refine vonMangoldt_le_log.trans ?_
            rcases Nat.eq_zero_or_pos (n - shX k X a) with h | h
            · rw [h]; simp only [Nat.cast_zero, Real.log_zero]
              exact Real.log_natCast_nonneg x
            · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast (Nat.sub_le _ _).trans hn)
          exact mul_le_mul h1 h2 vonMangoldt_nonneg (Real.exp_pos _).le
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

open Classical in
lemma bF_diff (w : ℝ) (hw : 0 ≤ w) (x m : ℕ) (y : Ix x → Bool) (i : Ix x) (b : Bool) :
    |bF w x (Function.update y i b) m - bF w x y m| ≤
      (if m.Prime ∧ hits x m i then Real.exp (w / 2) else 0) := by
  classical
  by_cases hh : hits x m i
  · by_cases hp : m.Prime
    · rw [if_pos ⟨hp, hh⟩]
      have h1 := bF_nonneg w x (Function.update y i b) m
      have h2 := bF_le w hw x (Function.update y i b) m
      have h3 := bF_nonneg w x y m
      have h4 := bF_le w hw x y m
      rw [abs_le]; constructor <;> linarith
    · rw [if_neg (by tauto)]
      unfold bF; rw [if_neg (by tauto), if_neg (by tauto)]; simp
  · rw [if_neg (by tauto), bF_update w x m y i b hh]; simp

set_option maxHeartbeats 800000 in
/-- **bounded differences of `FF`** -/
theorem FF_bdd (w : ℝ) (hw : 0 ≤ w) (k X : ℕ) (hk : 1 ≤ k) (hX : 4 * k ≤ X) (y : Ix (2 * X) → Bool)
    (i : Ix (2 * X)) (b : Bool) :
    |FF w (2 * X) (Function.update y i b) k X - FF w (2 * X) y k X| ≤
      (2 * (LX k X : ℝ) ^ k * (LX k X : ℝ) ^ k * Real.exp (w / 2) * Real.log (2 * X) ^ 2) * Real.exp (w / 2) *
        nhit (2 * X) ((Icc 1 (2 * X)).filter Nat.Prime) i := by
  classical
  set N := (LX k X : ℝ) ^ k
  set S := (Icc 1 (2 * X)).filter Nat.Prime
  set E := Real.exp (w / 2)
  set lg := Real.log ((2 * X : ℕ) : ℝ)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hlg : 0 ≤ lg := Real.log_natCast_nonneg _
  have hN : 0 ≤ N := by positivity
  -- per-`n` difference
  set g : ℕ → ℝ := fun m => if m.Prime ∧ hits (2 * X) m i then E * lg else 0
  have hdn : ∀ n ∈ Ioc X (2 * X), |RbF w (2 * X) (Function.update y i b) k X n - RbF w (2 * X) y k X n| ≤
      ∑ a : Fin k → Fin (LX k X), g (n - shX k X a) := by
    intro n hn
    rw [mem_Ioc] at hn
    unfold RbF; rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun a _ => ?_))
    rw [← sub_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg]
    have hd := bF_diff w hw (2 * X) (n - shX k X a) y i b
    have hl : vonMangoldt (n - shX k X a) ≤ lg := by
      refine vonMangoldt_le_log.trans ?_
      rcases Nat.eq_zero_or_pos (n - shX k X a) with h | h
      · rw [h]; simp only [Nat.cast_zero, Real.log_zero]; exact hlg
      · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast (show n - shX k X a ≤ (2 * X) by omega))
    simp only [g]
    split_ifs with hpi
    · rw [if_pos hpi] at hd
      exact mul_le_mul hd hl vonMangoldt_nonneg hE
    · rw [if_neg hpi] at hd
      have : |bF w (2 * X) (Function.update y i b) (n - shX k X a) - bF w (2 * X) y (n - shX k X a)| = 0 :=
        le_antisymm hd (abs_nonneg _)
      rw [this, zero_mul]
  -- sum over `n`
  have hsumn : ∑ n ∈ Ioc X (2 * X), ∑ a : Fin k → Fin (LX k X), g (n - shX k X a) ≤
      N * (E * lg * nhit (2 * X) S i) := by
    rw [sum_comm]
    have hper : ∀ a : Fin k → Fin (LX k X), ∑ n ∈ Ioc X (2 * X), g (n - shX k X a) ≤ E * lg * nhit (2 * X) S i := by
      intro a
      have hs := shX_le k X hk hX a
      have hsub : ∑ n ∈ Ioc X (2 * X), g (n - shX k X a) =
          ∑ m ∈ (Ioc X (2 * X)).image (fun n => n - shX k X a), g m := by
        rw [sum_image]; intro n1 h1 n2 h2 h; rw [mem_coe, mem_Ioc] at h1 h2; simp only at h; omega
      rw [hsub]
      set T := S.filter (fun m => hits (2 * X) m i)
      have hg : ∀ m ∈ (Ioc X (2 * X)).image (fun n => n - shX k X a), g m ≤ if m ∈ T then E * lg else 0 := by
        intro m hm
        rw [mem_image] at hm
        obtain ⟨n, hn, rfl⟩ := hm
        rw [mem_Ioc] at hn
        simp only [g]
        split_ifs with hpi hT
        · exact le_rfl
        · exfalso; apply hT
          simp only [T, S, mem_filter, mem_Icc]
          exact ⟨⟨⟨hpi.1.one_lt.le, by omega⟩, hpi.1⟩, hpi.2⟩
        · exact mul_nonneg hE hlg
        · exact le_rfl
      calc ∑ m ∈ (Ioc X (2 * X)).image (fun n => n - shX k X a), g m
          ≤ ∑ m ∈ (Ioc X (2 * X)).image (fun n => n - shX k X a), (if m ∈ T then E * lg else 0) := sum_le_sum hg
        _ = ∑ m ∈ (Ioc X (2 * X)).image (fun n => n - shX k X a) ∩ T, E * lg := sum_ite_mem _ _ _
        _ ≤ ∑ m ∈ T, E * lg := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => mul_nonneg hE hlg)
        _ = E * lg * nhit (2 * X) S i := by rw [sum_const, nsmul_eq_mul]; unfold nhit; ring
    calc ∑ a : Fin k → Fin (LX k X), ∑ n ∈ Ioc X (2 * X), g (n - shX k X a)
        ≤ ∑ _a : Fin k → Fin (LX k X), E * lg * nhit (2 * X) S i := sum_le_sum (fun a _ => hper a)
      _ = N * (E * lg * nhit (2 * X) S i) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  -- squares
  have hsq : ∀ n ∈ Ioc X (2 * X), |RbF w (2 * X) (Function.update y i b) k X n ^ 2 - RbF w (2 * X) y k X n ^ 2| ≤
      2 * (N * (E * lg)) * ∑ a : Fin k → Fin (LX k X), g (n - shX k X a) := by
    intro n hn
    have hnx : n ≤ (2 * X) := (mem_Ioc.mp hn).2
    obtain ⟨u0, u1⟩ := RbF_le w hw (2 * X) (Function.update y i b) k X n hnx
    obtain ⟨v0, v1⟩ := RbF_le w hw (2 * X) y k X n hnx
    have hB0 : 0 ≤ RbF w (2 * X) (Function.update y i b) k X n + RbF w (2 * X) y k X n := by linarith
    have hB : RbF w (2 * X) (Function.update y i b) k X n + RbF w (2 * X) y k X n ≤ 2 * (N * (E * lg)) := by linarith
    rw [show RbF w (2 * X) (Function.update y i b) k X n ^ 2 - RbF w (2 * X) y k X n ^ 2 =
      (RbF w (2 * X) (Function.update y i b) k X n - RbF w (2 * X) y k X n) * (RbF w (2 * X) (Function.update y i b) k X n + RbF w (2 * X) y k X n)
      by ring, abs_mul, abs_of_nonneg hB0]
    calc |RbF w (2 * X) (Function.update y i b) k X n - RbF w (2 * X) y k X n| *
          (RbF w (2 * X) (Function.update y i b) k X n + RbF w (2 * X) y k X n)
        = (RbF w (2 * X) (Function.update y i b) k X n + RbF w (2 * X) y k X n) *
          |RbF w (2 * X) (Function.update y i b) k X n - RbF w (2 * X) y k X n| := mul_comm _ _
      _ ≤ 2 * (N * (E * lg)) * ∑ a : Fin k → Fin (LX k X), g (n - shX k X a) :=
          mul_le_mul hB (hdn n hn) (abs_nonneg _) (by positivity)
  have hfin : ∑ n ∈ Ioc X (2 * X), |RbF w (2 * X) (Function.update y i b) k X n ^ 2 - RbF w (2 * X) y k X n ^ 2| ≤
      2 * (N * (E * lg)) * (N * (E * lg * nhit (2 * X) S i)) := by
    refine (sum_le_sum hsq).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hsumn (by positivity)
  have hlg : lg = Real.log (2 * (X : ℝ)) := by simp only [lg]; push_cast; ring_nf
  have hFF : FF w (2 * X) (Function.update y i b) k X - FF w (2 * X) y k X =
      ∑ n ∈ Ioc X (2 * X), (RbF w (2 * X) (Function.update y i b) k X n ^ 2 - RbF w (2 * X) y k X n ^ 2) := by
    unfold FF; rw [sum_sub_distrib]
  rw [hFF]
  refine (abs_sum_le_sum_abs _ _).trans (hfin.trans (le_of_eq ?_))
  rw [hlg]; ring

end E7.Mask

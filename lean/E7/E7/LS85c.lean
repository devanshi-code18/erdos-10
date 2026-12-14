import E7.LS85b
import E7.FL2Var4

/-!
# E7 / Lemma 8.5 (iii)

`ls_iii`: for `k ≥ 2` and every `ε > 0` there is `z₀` such that for `z ≥ z₀`, all `X ≥ 64k²` and all `Q`
with `4Q² ≤ X` and `P_z ≤ Q`,
`Σ_{n∈(X,2X]} |R_Q(n) − R_z(n)|² ≤ ε X N²` (`N = L^k`, `L = ⌊log₂(X/4k)⌋`),
modulo `DualLargeSieve` and `GMean` (the latter for the convergence of
`Σ_{P⁺(q)>z} (q/φ(q))² q⁻¹ (log q)^{−k}`, via `q/φ(q)² ≤ w(q)` and E7's `tau_tendsto`).
-/

open Finset BigOperators E7.Char

namespace E7.LS

lemma prod_split (k L : ℕ) (f : ℕ → ℂ) :
    ∑ a : Fin k → Fin L, ∏ i, f ((a i : ℕ) + 1) = (∑ e ∈ Ico 1 (L + 1), f e) ^ k := by
  rw [← Fintype.prod_sum (fun _ : Fin k => fun x : Fin L => f ((x : ℕ) + 1)), prod_const, card_univ,
    Fintype.card_fin]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun x => f (x + 1)), sum_Ico_eq_sum_range]
  apply sum_congr rfl; intro x _; ring_nf

lemma norm_Gs (k L q b : ℕ) : ‖Gs k L q b‖ = ‖E7.Collision.U q (Ico 1 (L + 1)) b‖ ^ k := by
  have h : Gs k L q b = (starRingEnd ℂ) (E7.Collision.U q (Ico 1 (L + 1)) b) ^ k := by
    unfold Gs E7.Collision.U
    rw [map_sum, ← prod_split k L (fun e => (starRingEnd ℂ) (ee ((b : ℝ) * 2 ^ e / q)))]
    apply sum_congr rfl; intro a _
    unfold Erdos10.E1.fixedShift
    rw [← map_prod, ← E7.KorobovLevel.ee_sum, ← ee_neg]
    congr 1
    push_cast
    rw [neg_inj, sum_mul]
    apply sum_congr rfl; intro i _
    ring
  rw [h, norm_pow, Complex.norm_conj]

/-- Parseval: `Σ_{b<q} |G(q,b)|² = q·coll(q)` -/
lemma sum_norm_Gs (k L q : ℕ) (hq : 0 < q) :
    ∑ b ∈ range q, ‖Gs k L q b‖ ^ 2 = q * E7.Collision.coll q k (Ico 1 (L + 1)) := by
  rw [E7.Collision.fourier_coll q k hq]
  apply sum_congr rfl; intro b _
  rw [norm_Gs, ← pow_mul, mul_comm]

lemma sum_yG (k L : ℕ) (T : Finset ℕ) (hT : ∀ q ∈ T, 0 < q) :
    ∑ r ∈ RsetT T, ‖yv r * Gs k L r.1 r.2.1‖ ^ 2 ≤
      2 * ∑ q ∈ T, ((ArithmeticFunction.moebius q : ℝ) / Nat.totient q) ^ 2 *
        (q * E7.Collision.coll q k (Ico 1 (L + 1))) := by
  have h := sum_RsetT T (fun r => ((‖yv r * Gs k L r.1 r.2.1‖ ^ 2 : ℝ) : ℂ))
  have h' : ∑ r ∈ RsetT T, ‖yv r * Gs k L r.1 r.2.1‖ ^ 2 = ∑ q ∈ T, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
      ∑ s ∈ range 2, ‖yv (q, b, s) * Gs k L q b‖ ^ 2 := by exact_mod_cast h
  rw [h', mul_sum]
  apply sum_le_sum; intro q hq
  have hval : ∀ b s, s < 2 → ‖yv (q, b, s) * Gs k L q b‖ ^ 2 =
      ((ArithmeticFunction.moebius q : ℝ) / Nat.totient q) ^ 2 * ‖Gs k L q b‖ ^ 2 := by
    intro b s _
    rw [norm_mul, mul_pow]; congr 1
    unfold yv; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; split_ifs <;> ring
  rw [sum_congr rfl (fun b _ => sum_congr rfl (fun s hs => hval b s (mem_range.mp hs)))]
  simp only [sum_const, card_range, nsmul_eq_mul]
  rw [← sum_norm_Gs k L q (hT q hq), ← mul_sum, ← mul_sum]
  have hsub : ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), ‖Gs k L q b‖ ^ 2 ≤ ∑ b ∈ range q, ‖Gs k L q b‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have : 0 ≤ ((ArithmeticFunction.moebius q : ℝ) / Nat.totient q) ^ 2 := by positivity
  push_cast
  nlinarith

/-- the large sieve for `RS` -/
lemma RS_sq_le (hLS : DualLargeSieve) (Q : ℕ) (hQ : 1 ≤ Q) (T : Finset ℕ) (hT : T ⊆ (Icc 1 Q).filter Odd)
    (k L M N : ℕ) (hn : ∀ n ∈ Ioc M (M + N), ∀ a, Erdos10.E1.fixedShift k L a ≤ n) :
    ∑ n ∈ Ioc M (M + N), RS k L T n ^ 2 ≤ (N + 2 * (Q : ℝ) ^ 2) *
      ∑ r ∈ RsetT T, ‖yv r * Gs k L r.1 r.2.1‖ ^ 2 := by
  have hδ : (0:ℝ) < 1 / (2 * (Q : ℝ) ^ 2) := by
    have : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    positivity
  have hls := hLS (RsetT T) alpha (fun r => yv r * Gs k L r.1 r.2.1) (1 / (2 * (Q : ℝ) ^ 2)) hδ
    (fun r hr r' hr' hne n => spacing Q hQ r (RsetT_sub Q T hT hr) r' (RsetT_sub Q T hT hr') hne n) M N
  rw [one_div_one_div] at hls
  refine le_trans (sum_le_sum (fun n hn' => ?_)) hls
  rw [RS_eq_re k L T n (hn n hn')]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-- `q/φ(q)² ≤ w(q) = Π_{p∣q} 1/(p−2)` for odd squarefree `q` -/
lemma q_phi_le_g (q : ℕ) (hq : Odd q) (hsq : Squarefree q) :
    (q : ℝ) / (Nat.totient q : ℝ) ^ 2 ≤ E7.CollisionCons.g q := by
  have hqr : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hsq).symm
    push_cast at this; exact this
  rw [totient_sqfree q hsq, hqr, ← prod_pow, ← prod_div_distrib]
  unfold E7.CollisionCons.g
  apply prod_le_prod₀
  · intro p hp; positivity
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl; exact (Nat.not_even_iff_odd.mpr hq) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hpp.two_le; omega)
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith

set_option maxHeartbeats 1000000 in
/-- **Lemma 8.5 (iii)** (modulo `DualLargeSieve` and `GMean`) -/
theorem ls_iii (hLS : DualLargeSieve) (hG : E7.CollisionCons.DyadicMass) (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ z₀ : ℕ, ∀ z ≥ z₀, ∀ X Q : ℕ, 64 * k ^ 2 ≤ X → 4 * Q ^ 2 ≤ X → Erdos10.Variance.PP (E7.FL2.Qz z) ≤ Q →
      ∑ n ∈ Ioc X (2 * X), (RS k (Erdos10.E1.exponentBoxLength k X) ((Icc 1 Q).filter Odd) n -
          RS k (Erdos10.E1.exponentBoxLength k X) (Erdos10.Variance.PP (E7.FL2.Qz z)).divisors n) ^ 2 ≤
        ε * X * ((Erdos10.E1.exponentBoxLength k X : ℝ) ^ k) ^ 2 := by
  obtain ⟨C, hC⟩ := E7.Collision.collision k (by omega)
  set Cp := max C 0
  have hCp : 0 ≤ Cp := le_max_right _ _
  obtain ⟨z₀, hz₀⟩ := E7.CollisionCons.tau_tendsto hG k hk (ε / (3 * Cp + 1)) (by positivity)
  refine ⟨z₀, fun z hz X Q hX hXQ hPQ => ?_⟩
  set L := Erdos10.E1.exponentBoxLength k X
  set P := Erdos10.Variance.PP (E7.FL2.Qz z)
  have hPodd : Odd P := E7.FL2.Pz_odd z
  have hP0 : P ≠ 0 := hPodd.pos.ne'
  have hQ1 : 1 ≤ Q := le_trans (Nat.one_le_iff_ne_zero.mpr hP0) hPQ
  have hk1 : 1 ≤ k := by omega
  have hX4 : 4 * k ≤ X := by nlinarith
  -- L ≥ 1 and q ≤ k 2^L
  have hL1 : 1 ≤ L := by
    apply Nat.le_log_of_pow_le (by norm_num)
    rw [pow_one, Nat.le_div_iff_mul_le (by omega)]; nlinarith
  have h2L : X / (4 * k) < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hQk : Q ≤ k * 2 ^ L := by
    have h1 : X < 4 * k * 2 ^ (L + 1) := by
      have := Nat.lt_mul_div_succ X (show 0 < 4 * k by omega)
      calc X < 4 * k * (X / (4 * k) + 1) := this
        _ ≤ 4 * k * 2 ^ (L + 1) := Nat.mul_le_mul_left _ h2L
    have h2 : Q * Q ≤ X := by nlinarith
    -- Q² ≤ X < 8k·2^L, and Q ≤ X/8k... use Q ≤ Q² ≤ ... crude: Q ≤ 8k·2^L/Q
    by_contra hcon
    push_neg at hcon
    have : (k * 2 ^ L) * (k * 2 ^ L) < Q * Q := Nat.mul_lt_mul'' hcon hcon
    have h3 : 8 * k * 2 ^ L ≤ (k * 2 ^ L) * (k * 2 ^ L) := by
      -- k 2^L ≥ 8 since X ≥ 64k² gives 2^{L+1} > X/(4k) ≥ 16k
      have h16 : 16 * k ≤ X / (4 * k) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      have : 8 ≤ k * 2 ^ L := by
        have : 16 * k < 2 ^ (L + 1) := lt_of_le_of_lt h16 h2L
        rw [pow_succ] at this; nlinarith
      nlinarith
    rw [pow_succ] at h1
    nlinarith
  -- the difference is RS over T = SQ \ SZ
  set SQ := (Icc 1 Q).filter Odd
  set SZ := P.divisors
  have hsub : SZ ⊆ SQ := by
    intro d hd
    have hdP := Nat.dvd_of_mem_divisors hd
    simp only [SQ, mem_filter, mem_Icc]
    exact ⟨⟨Nat.pos_of_dvd_of_pos hdP hPodd.pos, (Nat.le_of_dvd hPodd.pos hdP).trans hPQ⟩, hPodd.of_dvd_nat hdP⟩
  have hdiff : ∀ n, RS k L SQ n - RS k L SZ n = RS k L (SQ \ SZ) n := by
    intro n; unfold RS; rw [← sum_sub_distrib]
    exact sum_congr rfl (fun a _ => LamSet_sdiff SQ SZ hsub _)
  simp_rw [hdiff]
  have hT : SQ \ SZ ⊆ (Icc 1 Q).filter Odd := sdiff_subset
  have hshift : ∀ n ∈ Ioc X (X + X), ∀ a, Erdos10.E1.fixedShift k L a ≤ n := by
    intro n hn a
    have := le_trans (Nat.mul_le_mul_left 4 (E7.FL2.fixedShift_le k L a)) (E7.FL2.box_le k X hk1 hX4)
    have := (mem_Ioc.mp hn).1; omega
  have hls := RS_sq_le hLS Q hQ1 (SQ \ SZ) hT k L X X hshift
  rw [show X + X = 2 * X by ring] at hls
  have hy := sum_yG k L (SQ \ SZ) (fun q hq => (mem_Icc.mp (mem_filter.mp (hT hq)).1).1)
  -- per-q bound
  set W := (Icc 1 (k * 2 ^ L)).filter (fun q => E7.CollisionCons.oddSqfree q ∧ z < E7.CollisionCons.Pplus q)
  have hL1r : (1:ℝ) ≤ L := by exact_mod_cast hL1
  have hLr : (0:ℝ) < (L : ℝ) ^ (2 * k) := by positivity
  have hper : ∀ q ∈ SQ \ SZ, ((ArithmeticFunction.moebius q : ℝ) / Nat.totient q) ^ 2 *
      (q * E7.Collision.coll q k (Ico 1 (L + 1))) ≤
      (if q ∈ W then Cp * (L : ℝ) ^ (2 * k) * (E7.CollisionCons.g q / (min (L : ℝ) (Real.log q)) ^ k) else 0) := by
    intro q hq
    have hqSQ := mem_filter.mp (hT hq)
    have hq1 := (mem_Icc.mp hqSQ.1).1
    have hqQ := (mem_Icc.mp hqSQ.1).2
    by_cases hsq : Squarefree q
    · have hqP : ¬ q ∣ P := fun h => (mem_sdiff.mp hq).2 (Nat.mem_divisors.mpr ⟨h, hP0⟩)
      have hzq := E7.FL2.Pplus_gt z q ⟨hqSQ.2, hsq⟩ hqP
      have hqW : q ∈ W := mem_filter.mpr ⟨mem_Icc.mpr ⟨hq1, hqQ.trans hQk⟩, ⟨hqSQ.2, hsq⟩, hzq⟩
      rw [if_pos hqW]
      have hq3 : 3 ≤ q := by
        rcases Nat.lt_or_ge q 3 with h | h
        · exfalso
          interval_cases q
          · exact hqP (one_dvd _)
          · exact (Nat.not_even_iff_odd.mpr hqSQ.2) even_two
        · exact h
      have hmu : ((ArithmeticFunction.moebius q : ℝ) / Nat.totient q) ^ 2 * q = (q : ℝ) / (Nat.totient q : ℝ) ^ 2 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, div_pow]
        have : (((-1 : ℤ) ^ (ArithmeticFunction.cardFactors q) : ℤ) : ℝ) ^ 2 = 1 := by
          push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [this]; ring
      have hcoll := hC q L hqSQ.2 hq3 hL1
      rw [div_le_iff₀ hLr] at hcoll
      have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
      have hm0 : 0 < min (L : ℝ) (Real.log q) := lt_min (by exact_mod_cast hL1) hlogq
      have hmm : min (L : ℝ) (Real.log q) ≤ min (L : ℝ) (Real.logb 2 q) := by
        apply min_le_min le_rfl
        rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
        have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        nlinarith
      have hcoll' : (E7.Collision.coll q k (Ico 1 (L + 1)) : ℝ) ≤ Cp / (min (L : ℝ) (Real.log q)) ^ k * (L : ℝ) ^ (2 * k) := by
        refine hcoll.trans (mul_le_mul_of_nonneg_right ?_ hLr.le)
        calc C / (min (L : ℝ) (Real.logb 2 q)) ^ k ≤ Cp / (min (L : ℝ) (Real.logb 2 q)) ^ k :=
              div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg (le_trans hm0.le hmm) k)
          _ ≤ Cp / (min (L : ℝ) (Real.log q)) ^ k :=
              div_le_div_of_nonneg_left hCp (by positivity) (pow_le_pow_left₀ hm0.le hmm k)
      have hg := q_phi_le_g q hqSQ.2 hsq
      calc ((ArithmeticFunction.moebius q : ℝ) / Nat.totient q) ^ 2 * (q * E7.Collision.coll q k (Ico 1 (L + 1)))
          = (q : ℝ) / (Nat.totient q : ℝ) ^ 2 * E7.Collision.coll q k (Ico 1 (L + 1)) := by rw [← hmu]; ring
        _ ≤ E7.CollisionCons.g q * (Cp / (min (L : ℝ) (Real.log q)) ^ k * (L : ℝ) ^ (2 * k)) :=
            mul_le_mul hg hcoll' (by positivity) (E7.CollisionCons.g_nonneg_of_odd hqSQ.2)
        _ = _ := by ring
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp only [Int.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      split_ifs
      · have : 0 ≤ E7.CollisionCons.g q / (min (L : ℝ) (Real.log q)) ^ k := by
          apply div_nonneg (E7.CollisionCons.g_nonneg_of_odd hqSQ.2)
          apply pow_nonneg; apply le_min (by positivity)
          exact Real.log_nonneg (by exact_mod_cast hq1)
        positivity
      · exact le_rfl
  have hsumW : ∑ q ∈ SQ \ SZ, (if q ∈ W then Cp * (L : ℝ) ^ (2 * k) * (E7.CollisionCons.g q / (min (L : ℝ) (Real.log q)) ^ k) else 0)
      ≤ Cp * (L : ℝ) ^ (2 * k) * (ε / (3 * Cp + 1)) := by
    rw [← sum_filter]
    calc ∑ q ∈ (SQ \ SZ).filter (fun q => q ∈ W), Cp * (L : ℝ) ^ (2 * k) * (E7.CollisionCons.g q / (min (L : ℝ) (Real.log q)) ^ k)
        ≤ ∑ q ∈ W, Cp * (L : ℝ) ^ (2 * k) * (E7.CollisionCons.g q / (min (L : ℝ) (Real.log q)) ^ k) := by
          apply sum_le_sum_of_subset_of_nonneg (fun q hq => (mem_filter.mp hq).2)
          intro q hq _
          have hqW := mem_filter.mp hq
          apply mul_nonneg (by positivity)
          apply div_nonneg (E7.CollisionCons.g_nonneg_of_odd hqW.2.1.1)
          apply pow_nonneg; apply le_min (by positivity)
          exact Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hqW.1).1)
      _ = Cp * (L : ℝ) ^ (2 * k) * ∑ q ∈ W, E7.CollisionCons.g q / (min (L : ℝ) (Real.log q)) ^ k := by rw [mul_sum]
      _ ≤ Cp * (L : ℝ) ^ (2 * k) * (ε / (3 * Cp + 1)) :=
          mul_le_mul_of_nonneg_left (hz₀ z hz L hL1) (by positivity)
  have hfin : Cp * (ε / (3 * Cp + 1)) * 3 ≤ ε := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have hXr : (0:ℝ) ≤ X := Nat.cast_nonneg X
  have hQX : 2 * (Q : ℝ) ^ 2 ≤ X / 2 := by
    have : (4 * Q ^ 2 : ℝ) ≤ X := by exact_mod_cast hXQ
    linarith only [this]
  calc ∑ n ∈ Ioc X (2 * X), RS k L (SQ \ SZ) n ^ 2
      ≤ (X + 2 * (Q : ℝ) ^ 2) * ∑ r ∈ RsetT (SQ \ SZ), ‖yv r * Gs k L r.1 r.2.1‖ ^ 2 := hls
    _ ≤ (X + X / 2) * (2 * (Cp * (L : ℝ) ^ (2 * k) * (ε / (3 * Cp + 1)))) := by
        apply mul_le_mul (by linarith) (hy.trans ?_) (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (sum_le_sum hper).trans hsumW
    _ = (Cp * (ε / (3 * Cp + 1)) * 3) * X * (L : ℝ) ^ (2 * k) := by ring
    _ ≤ ε * X * ((L : ℝ) ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm k 2]
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfin hXr) (by positivity)

end E7.LS

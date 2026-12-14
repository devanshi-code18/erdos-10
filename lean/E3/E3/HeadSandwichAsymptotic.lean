import E3.HeadSandwichFinite
import E3.NCKAnalytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Size and degree estimates for the head sandwich -/

namespace E3.HeadSandwich

open Finset Real Filter
open scoped Topology

lemma pow_factorization_lcm_le (P : Finset ℕ) (Z ℓ : ℕ) (hZ : 1 ≤ Z)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ ord2 p ≤ Z) : ℓ ^ (lcmOrd P).factorization ℓ ≤ Z := by
  classical
  induction P using Finset.induction_on with
  | empty => simpa [lcmOrd] using hZ
  | @insert p P hp ih =>
    have hP' (q : ℕ) (hq : q ∈ P) := hP q (mem_insert_of_mem hq)
    have hpp := hP p (mem_insert_self _ _)
    have hq := ord2_pos' hpp.1 hpp.2.1
    have hM := lcmOrd_pos P (fun q hq => ⟨(hP' q hq).1, (hP' q hq).2.1⟩)
    have he : lcmOrd (insert p P) = (ord2 p).lcm (lcmOrd P) := by
      unfold lcmOrd
      rw [Finset.lcm_insert]
      rfl
    rw [he, Nat.factorization_lcm hq.ne' hM.ne']
    change ℓ ^ max ((ord2 p).factorization ℓ) ((lcmOrd P).factorization ℓ) ≤ Z
    rcases le_total ((ord2 p).factorization ℓ) ((lcmOrd P).factorization ℓ) with h | h
    · simpa [max_eq_right h] using ih hP'
    · rw [max_eq_left h]
      exact (Nat.le_of_dvd hq (Nat.ordProj_dvd _ _)).trans hpp.2.2

lemma card_headBlocks_le {K M Z : ℕ} (hM : 0 < M) (hD : ∀ p : M.primeFactors,
    p.val ^ M.factorization p.val ≤ Z) : Fintype.card (HeadBlock K M) ≤ K * (Z + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  apply Nat.mul_le_mul_left
  simpa only [Finset.card_range] using Finset.card_le_card (t := range (Z+1)) (s := M.primeFactors) (by
    intro p hp
    rw [mem_range]
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hf : 0 < M.factorization p := hpp.factorization_pos_of_dvd hM.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hn : p ≤ p ^ M.factorization p := by
      simpa using Nat.pow_le_pow_right hpp.pos (show 1 ≤ M.factorization p from hf)
    exact Nat.lt_succ_of_le (hn.trans (hD ⟨p,hp⟩)))

lemma clog_two_le_log (N : ℕ) (hN : 0 < N) :
    (Nat.clog 2 N : ℝ) ≤ Real.log N / Real.log 2 + 1 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let x : ℝ := Real.log N / Real.log 2
  have hx : 0 ≤ x := div_nonneg (Real.log_nonneg (by exact_mod_cast hN)) h2.le
  have he : (2 : ℝ) ^ x = N := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    have h : Real.log 2 * x = Real.log N := by dsimp [x]; field_simp
    rw [h, Real.exp_log hNR]
  have hpow : (N : ℝ) ≤ (2 : ℝ) ^ (⌈x⌉₊ : ℕ) := by
    rw [← he, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil x)
  have hpowN : N ≤ 2 ^ ⌈x⌉₊ := by exact_mod_cast hpow
  have hb : (Nat.clog 2 N : ℝ) ≤ ⌈x⌉₊ := by
    exact_mod_cast (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 hpowN
  exact hb.trans (Nat.ceil_lt_add_one hx).le

/-- For a fixed exponent budget, each block's binary width is logarithmic in the order cutoff. -/
lemma headWords_log_bound (K : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {M Z : ℕ}, 0 < M → 1 ≤ Real.log Z →
    (∀ p : M.primeFactors, p.val ^ M.factorization p.val ≤ Z) →
    ∀ i : HeadBlock K M, (headWords K M i : ℝ) + 1 ≤ C * Real.log Z := by
  let B : ℝ := 16 * ((K : ℝ) + 1)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith only [show (0 : ℝ) ≤ K by positivity]
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlam : 0 ≤ (Real.log B + 2) / Real.log 2 := div_nonneg (by linarith [Real.log_nonneg hB]) hl2.le
  refine ⟨(Real.log B + 2) / Real.log 2 + 2, by linarith, ?_⟩
  intro M Z hM hZ hD i
  have hZ1 : 1 ≤ (Z : ℝ) := by
    have hZ' : (1 : ℝ) ≤ Real.exp (Real.log Z) := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    have hz0 : (Z : ℝ) ≠ 0 := by intro e; rw [e, Real.log_zero] at hZ; linarith
    rwa [Real.exp_log (by positivity : (0 : ℝ) < Z)] at hZ'
  have hZp : (0 : ℝ) < Z := lt_of_lt_of_le zero_lt_one hZ1
  let N := 8 * (Fintype.card (HeadBlock K M) + 1) * blockD i
  have hN : 0 < N := by dsimp [N]; exact Nat.mul_pos (by positivity) (blockD_pos i)
  have hc : (Fintype.card (HeadBlock K M) : ℝ) ≤ (K : ℝ) * ((Z : ℝ) + 1) := by exact_mod_cast card_headBlocks_le hM hD
  have hd : (blockD i : ℝ) ≤ Z := by exact_mod_cast hD i.2
  have hNle : (N : ℝ) ≤ B * (Z : ℝ) ^ 2 := by
    have h₁ : 8 * ((Fintype.card (HeadBlock K M) : ℝ) + 1) ≤ B * Z := by
      dsimp [B]
      nlinarith [mul_nonneg (show 0 ≤ (K : ℝ) by positivity) (show 0 ≤ (Z : ℝ) - 1 by linarith)]
    have h := mul_le_mul h₁ hd (show 0 ≤ (blockD i : ℝ) by positivity) (mul_nonneg hBp.le hZp.le)
    dsimp only [N]
    push_cast
    simpa only [blockD, Nat.cast_pow, pow_two, mul_assoc] using h
  have hlog := Real.log_le_log (by exact_mod_cast hN) hNle
  rw [Real.log_mul (by positivity : B ≠ 0) (by positivity), Real.log_pow] at hlog
  have hquot := div_le_div_of_nonneg_right hlog hl2.le
  have h1 := clog_two_le_log N hN
  change (Nat.clog 2 N : ℝ) + 1 ≤ _
  have hlogB0 : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlogZ0 : 0 ≤ Real.log Z := by linarith
  have hc' : (Real.log B + 2 * Real.log Z) / Real.log 2 + 2 ≤
      ((Real.log B + 2) / Real.log 2 + 2) * Real.log Z := by
    have hA : 0 ≤ Real.log B / Real.log 2 + 2 := by positivity
    calc
      _ = (Real.log B / Real.log 2 + 2) + (2 / Real.log 2) * Real.log Z := by rw [add_div]; ring
      _ ≤ (Real.log B / Real.log 2 + 2) * Real.log Z + (2 / Real.log 2) * Real.log Z :=
        add_le_add_left (le_mul_of_one_le_right hA hZ) _
      _ = _ := by rw [add_div]; ring
  linarith

/-- A quantitative form of the Walsh sandwich at a supplied order cutoff. -/
def QuantHeadSandwich : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, 5 ≤ C ∧ ∃ Z₀ : ℕ, ∀ Z : ℕ, Z₀ ≤ Z →
    ∀ (P : Finset ℕ) (t : ℕ → ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ ord2 p ≤ Z) →
    ∃ D : ℕ, (D : ℝ) ≤ Real.exp (C * Real.log Z ^ 3) ∧
      Nonempty (HeadBracket K (lcmOrd P) P t D (Real.exp (C * Real.log Z ^ 3)) (4 / Z))

/-- The actual head CNF is polynomial size in the order cutoff. -/
lemma small_head_formula (K : ℕ) : ∃ Z₀ : ℕ, ∀ Z ≥ Z₀, ∀ (P : Finset ℕ) (t : ℕ → ℕ),
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ ord2 p ≤ Z) →
    ∀ hM : 0 < lcmOrd P,
    ∃ A : DNF (BitPositions (headWords K (lcmOrd P))),
      A.card ≤ Z ^ (17 * K + 4) ∧
      Fintype.card (BitPositions (headWords K (lcmOrd P))) + 1 ≤ Z ^ 4 ∧
      ∀ x, 1 - dnfValue A x = avoidI P t (decodeTuple K (lcmOrd P) hM x) := by
  classical
  obtain ⟨C, hC, hw⟩ := headWords_log_bound K
  let T : ℝ := Real.exp (C + 2) + 2 * K * C + 3
  refine ⟨⌈T⌉₊, ?_⟩
  intro Z hZ P t hP hM
  let M := lcmOrd P
  have hZbig : T ≤ (Z : ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast hZ)
  have hZbig' : Real.exp (C + 2) + 2 * K * C + 3 ≤ (Z : ℝ) := hZbig
  have hKC : 0 ≤ (2 : ℝ) * K * C := by positivity
  have hZ3 : (3 : ℝ) ≤ Z := by linarith [Real.exp_pos (C+2)]
  have hZ2 : (2 : ℝ) ≤ Z := by linarith
  have hZp : (0 : ℝ) < Z := by linarith
  have hZe : Real.exp (C + 2) ≤ Z := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hZe
  rw [Real.log_exp] at hlog
  have hlog1 : 1 ≤ Real.log Z := by linarith
  have hZ1N : 1 ≤ Z := by exact_mod_cast (show (1 : ℝ) ≤ Z by linarith)
  have hD (p : M.primeFactors) : p.val ^ M.factorization p.val ≤ Z := pow_factorization_lcm_le P Z p.val hZ1N hP
  have hW := hw hM hlog1 hD
  let B : ℕ := (⌈C * Real.log Z⌉₊ + 1) ^ 2
  have hB : ∀ i : HeadBlock K M, (headWords K M i + 1) ^ 2 ≤ B := by
    intro i
    have h₁ : (headWords K M i : ℝ) + 1 ≤ (⌈C * Real.log Z⌉₊ : ℕ) := (hW i).trans (Nat.le_ceil _)
    have h₂ : headWords K M i + 1 ≤ ⌈C * Real.log Z⌉₊ + 1 := by
      exact_mod_cast (show (headWords K M i : ℝ) + 1 ≤ (⌈C * Real.log Z⌉₊ : ℕ) + 1 from by linarith)
    exact Nat.pow_le_pow_left h₂ _
  have hB0 : 1 ≤ B := by dsimp [B]; exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨A, hA, hAcl⟩ := exists_head_formula hM P
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1,ord2_dvd_lcmOrd hp⟩) hB0 hB t
  have hBbase : (⌈C * Real.log Z⌉₊ : ℝ) + 1 ≤ (C + 1) * Real.log Z + 1 := by
    have hi := Nat.ceil_lt_add_one (show 0 ≤ C * Real.log Z by positivity)
    nlinarith
  have hpart (p : ℕ) (hp : p ∈ P) : ord2 p ^ K * B ^ (K * (ord2 p).primeFactors.card) ≤ Z ^ (17*K) := by
    have hd := (hP p hp).2.2
    have hdo := (ord2_pos' (hP p hp).1 (hP p hp).2.1).ne'
    have hpow := E3.primeFactors_log_pow_le_of_exp_le (B := 2*K) (Z := (Z : ℝ)) (C := C+1) hdo
      (by exact_mod_cast hd) (by linarith) (by rwa [show C+1+1 = C+2 by ring])
    have hBp : ((B : ℕ) : ℝ) ^ (K * (ord2 p).primeFactors.card) ≤ (Z : ℝ) ^ (16*K) := by
      dsimp [B]
      push_cast
      rw [← pow_mul, show (2 : ℕ) * (K * (ord2 p).primeFactors.card) = (2*K) * (ord2 p).primeFactors.card by ring]
      exact (pow_le_pow_left₀ (by positivity) hBbase _).trans (by convert hpow using 1 <;> ring)
    have hn : B ^ (K * (ord2 p).primeFactors.card) ≤ Z ^ (16*K) := by exact_mod_cast hBp
    calc _ ≤ Z ^ K * Z ^ (16*K) := Nat.mul_le_mul (Nat.pow_le_pow_left hd _) hn
         _ = _ := by rw [← pow_add]; congr 1; omega
  have hPcard : P.card ≤ (Z+1)^2 := by
    have hh := card_ord_le_le P (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) Z
    rwa [Finset.filter_true_of_mem (fun p hp => (hP p hp).2.2)] at hh
  have hPcard' : P.card ≤ Z^4 := by
    have hz : 2 ≤ Z := by exact_mod_cast hZ2
    refine hPcard.trans ?_
    have h : Z + 1 ≤ Z ^ 2 := by nlinarith
    calc _ ≤ (Z ^ 2) ^ 2 := Nat.pow_le_pow_left h _
         _ = _ := by rw [← pow_mul]
  refine ⟨A, hA.trans ?_, ?_, hAcl⟩
  · calc
      _ ≤ ∑ _p ∈ P, Z ^ (17*K) := sum_le_sum hpart
      _ = P.card * Z ^ (17*K) := by simp [nsmul_eq_mul]
      _ ≤ Z^4 * Z^(17*K) := Nat.mul_le_mul_right _ hPcard'
      _ = _ := by rw [← pow_add]; congr 1; omega
  · have hcards := card_headBlocks_le (K := K) hM hD
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hWord : ∀ i : HeadBlock K M, (headWords K M i : ℝ) ≤ C * Z := fun i => by
      have hw' := hW i
      have hl := Real.log_le_sub_one_of_pos hZp
      nlinarith [mul_le_mul_of_nonneg_left (show Real.log Z ≤ Z by linarith) hC.le]
    have hsum : (∑ i : HeadBlock K M, (headWords K M i : ℝ)) ≤
        (Fintype.card (HeadBlock K M) : ℝ) * (C * Z) := by
      simpa [nsmul_eq_mul] using (sum_le_sum (s := (univ : Finset (HeadBlock K M))) (g := fun _ => C * Z)
        (fun i _ => hWord i))
    have hc : (Fintype.card (HeadBlock K M) : ℝ) ≤ (K : ℝ)*(Z+1) := by exact_mod_cast hcards
    have ht : (2 : ℝ) * K * C + 1 ≤ Z := by dsimp [T] at hZbig; linarith [Real.exp_pos (C+2)]
    have hKZ : (K : ℝ) * (Z + 1) ≤ 2 * K * Z := by nlinarith [mul_nonneg (show (0 : ℝ) ≤ K by positivity) (show (0 : ℝ) ≤ Z-1 by linarith)]
    have hmul := mul_le_mul_of_nonneg_right (hc.trans hKZ) (show (0 : ℝ) ≤ C * Z by positivity)
    have hsum' : (∑ i : HeadBlock K M, (headWords K M i : ℝ)) + 1 ≤ (Z : ℝ)^4 := by
      calc
        _ ≤ (2 * K * C) * (Z : ℝ)^2 + 1 := by nlinarith
        _ ≤ ((2 : ℝ) * K * C + 1) * (Z : ℝ)^2 := by nlinarith
        _ ≤ (Z : ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_right ht (show (0 : ℝ) ≤ (Z : ℝ)^2 by positivity)]
        _ ≤ (Z : ℝ)^4 := pow_le_pow_right₀ (by linarith) (by decide)
    exact_mod_cast hsum'

/-- The mathematical head sandwich with no external input apart from the published fooling
bound. The loss in the complete model is `4/Z`, stronger than a fixed inverse log power. -/
theorem quantHeadSandwich_of_bazzi (hBaz : BazziRazborov) : QuantHeadSandwich := by
  classical
  obtain ⟨C, B, c, hC, hB, hc, hBaz⟩ := hBaz
  intro K
  obtain ⟨Z₀, hcode⟩ := small_head_formula K
  let w : ℝ := ((17 * (K : ℝ) + 4) * B + 3) / c
  have hw : 0 < w := by dsimp [w]; positivity
  let T : ℝ := 4 + C + Real.exp 1
  refine ⟨4*w^2+5, by nlinarith only [sq_nonneg w], max Z₀ ⌈T⌉₊, ?_⟩
  intro Z hZ P t hP
  have hM := lcmOrd_pos P (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩)
  obtain ⟨A, hAsize, hBits, hA⟩ := hcode Z ((le_max_left _ _).trans hZ) P t hP hM
  have hzT : T ≤ (Z : ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast (le_max_right Z₀ ⌈T⌉₊).trans hZ)
  have hZ2 : (2 : ℝ) ≤ Z := by dsimp [T] at hzT; linarith [Real.exp_pos 1]
  have hZp : (0 : ℝ) < Z := by linarith
  have hCZ : C ≤ Z := by dsimp [T] at hzT; linarith [Real.exp_pos 1]
  let l := Real.log Z
  have hl : 1 ≤ l := by
    have h := Real.log_le_log (Real.exp_pos _) (show Real.exp 1 ≤ (Z : ℝ) by dsimp [T] at hzT; linarith)
    simpa only [Real.log_exp] using h
  let k := ⌈(w*l)^2⌉₊
  have hks : w*l ≤ Real.sqrt k := by
    apply Real.le_sqrt_of_sq_le
    exact Nat.le_ceil _
  have hk : (k : ℝ) ≤ w^2 * l^2 + 1 := by
    exact (Nat.ceil_lt_add_one (show 0 ≤ (w*l)^2 by positivity)).le.trans_eq (by ring)
  have hCw : c*w = (17 * (K : ℝ) + 4) * B + 3 := by dsimp [w]; field_simp
  have hb : ∀ μ : Bits (BitPositions (headWords K (lcmOrd P))) → ℝ,
      μ ∈ stdSimplex ℝ _ → KWiseFair k μ →
      |expectation μ (dnfValue A) - expectation fair (dnfValue A)| ≤ Real.exp (-2*l) := by
    intro μ hμ hμ'
    by_cases hAZ : A.card = 0
    · rw [Finset.card_eq_zero.mp hAZ]
      simp [dnfValue, expectation, le_of_lt (Real.exp_pos _)]
    · refine (hBaz _ A (Nat.pos_of_ne_zero hAZ) k μ hμ hμ').trans ?_
      have hm : (A.card : ℝ) ≤ (Z : ℝ)^(17*K+4) := by exact_mod_cast hAsize
      have hmp : (0 : ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero hAZ
      have hlog : Real.log A.card ≤ ((17*K+4 : ℕ) : ℝ)*l := by
        simpa only [Real.log_pow, l] using Real.log_le_log hmp hm
      have hp : (A.card : ℝ)^B ≤ Real.exp (((17*(K:ℝ)+4)*B)*l) := by
        rw [Real.rpow_def_of_pos hmp]
        apply Real.exp_le_exp.mpr
        push_cast at hlog
        nlinarith [mul_le_mul_of_nonneg_right hlog hB.le]
      have hdec : Real.exp (-c * Real.sqrt k) ≤ Real.exp (-(((17*(K:ℝ)+4)*B)+3)*l) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hks hc.le, mul_le_mul_of_nonneg_right hCw.le (show 0 ≤ l by linarith),
          mul_le_mul_of_nonneg_right hCw.ge (show 0 ≤ l by linarith)]
      calc
        _ ≤ (Z : ℝ) * Real.exp (((17*(K:ℝ)+4)*B)*l) * Real.exp (-(((17*(K:ℝ)+4)*B)+3)*l) := by
          gcongr
        _ = _ := by
          nth_rw 1 [← Real.exp_log hZp]
          change Real.exp l * _ * _ = _
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  have hε : Real.exp (-2*l) < 1/(Z:ℝ) := by
    rw [one_div, ← Real.exp_log hZp, ← Real.exp_neg]
    exact Real.exp_lt_exp.mpr (by change -2*l < -l; linarith)
  have hZ1 : 1 ≤ Z := by exact_mod_cast (show (1:ℝ) ≤ Z by linarith)
  have hD (i : HeadBlock K (lcmOrd P)) : blockD i ≤ Z := pow_factorization_lcm_le P Z i.2.val hZ1 hP
  obtain ⟨F⟩ := finiteHeadBracket (k := k) hM P t (fun p hp => ord2_dvd_lcmOrd hp)
    hZ1 hD A hA _ _ hε (by positivity) hb
  have hAM : (1 + 1/(Z:ℝ)) * ((Fintype.card (BitPositions (headWords K (lcmOrd P))) : ℝ)+1)^k
      ≤ Real.exp ((4*w^2+5)*l^3) := by
    have hB' : (Fintype.card (BitPositions (headWords K (lcmOrd P))) : ℝ)+1 ≤ (Z:ℝ)^4 := by exact_mod_cast hBits
    have h1 : 1 + 1/(Z:ℝ) ≤ Z := by
      have h := (div_le_one hZp).2 (show (1:ℝ) ≤ Z by linarith)
      linarith
    calc
      _ ≤ (Z : ℝ) * ((Z : ℝ)^4)^k := by gcongr
      _ = (Z : ℝ)^(4*k+1) := by rw [pow_add, pow_mul, pow_one]; ac_rfl
      _ = Real.exp (((4*k+1 : ℕ) : ℝ)*l) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hZp]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        push_cast
        have he : 4*(k:ℝ)+1 ≤ (4*w^2+5)*l^2 := by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ l^2 by nlinarith) (show (0:ℝ) ≤ 5 by norm_num)]
        nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ l by linarith)]
  have hmod : ((Z^k:ℕ):ℝ) ≤ Real.exp ((4*w^2+5)*l^3) := by
    push_cast
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hZp]
    apply Real.exp_le_exp.mpr
    have he : (k:ℝ) ≤ (4*w^2+5)*l^2 := by nlinarith [mul_nonneg (sq_nonneg w) (sq_nonneg l)]
    nlinarith [mul_le_mul_of_nonneg_right he (show 0≤l by linarith)]
  refine ⟨Z^k, hmod, ⟨⟨F.lower,F.upper,F.sandwich,F.lower_mass.trans hAM,F.upper_mass.trans hAM,
    F.lower_mod,F.upper_mod,?_⟩⟩⟩
  simpa only [mul_one_div] using F.complete_gap

end E3.HeadSandwich

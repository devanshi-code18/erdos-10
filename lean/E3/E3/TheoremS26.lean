import E3.MainSGen
import E3.TheoremS
import E3.SprimeAux

/-!
# Theorem S in the v26 range (`thm:barriers-S`)

"For every `A ≥ 1` and `c ∈ (0,1)` there are `K` and `ε' > 0` such that for all large `H` the following
holds. Let `P` be a set of odd primes with `∏_{q∈P} q ≤ 2^{AH}` and arbitrary residues `r_q`, and suppose
every `q ∈ P` satisfies either (i) `ord_q(2) ∣ Q` for one integer `Q` with `log Q ≤ (log H)^c`, or
(ii) `ord_q(2) ≥ H^{1-ε'}`. Then at least `c_K H^K/(2 log 3Q)` tuples `(a_1,…,a_K) ∈ [0,H)^K` satisfy
`∑ 2^{a_i} ≢ r_q (mod q)` for every `q ∈ P`, where `c_K > 0` depends only on `K`."

`thmS26 : HeadDimOne → AtomLemma → BourgainChangCor45 → TheoremS26`: the proof of `thmS` with the head
proportion `0.6 (log 3Q)^{-C₀}` from (5) replaced by `c_K/log(3Q)` from Theorem 10.20 (dimension one)
and Mertens (`V(P_h) ≥ e^{-(B+|C|+3)}/(3 log max(4,Q))`), `c_K = c_{10.20}(K) e^{-(B+|C|+3)}/6`.
-/

namespace E3

open Finset Real

def TheoremS26 : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ c : ℝ, 0 < c → c < 1 → ∃ (K : ℕ) (ε' cK : ℝ), 0 < ε' ∧ 0 < cK ∧ ∃ H₀ : ℕ,
    ∀ H : ℕ, H₀ ≤ H → ∀ (P : Finset ℕ) (r : ℕ → ℕ) (Q : ℕ), (∀ q ∈ P, q.Prime ∧ q ≠ 2) →
      (∏ q ∈ P, (q : ℝ)) ≤ 2 ^ (A * H) → 0 < Q → Real.log Q ≤ Real.log H ^ c →
      (∀ q ∈ P, ord2 q ∣ Q ∨ (H : ℝ) ^ (1 - ε') ≤ ord2 q) →
      cK * (H : ℝ) ^ K / (2 * Real.log (3 * Q)) ≤ boxSurvivors K H P r

set_option maxHeartbeats 4000000 in
theorem thmS26 (hHD : HeadDimOne) (hAtom : AtomLemma) (hBC : BourgainChangCor45) : TheoremS26 := by
  intro A hA c hc0 hc1
  obtain ⟨ε, hε, hε2, hBCp⟩ := prog_sum_le_bc hBC
  obtain ⟨K_A, C_A, -, hAtK⟩ := card_box_hit_le_atom hAtom 4 (by norm_num)
  obtain ⟨Bm, Cm, hMert⟩ := mertens2
  obtain ⟨K_univ, hKH⟩ := hHD
  set K := 2 * (K_univ + K_A + 4 + ⌈10 / ε⌉₊) with hKdef
  have hKe : Even K := ⟨K_univ + K_A + 4 + ⌈10 / ε⌉₊, by omega⟩
  have hK4 : 4 ≤ K := by omega
  have hKuniv : K_univ ≤ K := by omega
  have hKA : K_A ≤ K := by omega
  have hKε : 10 / ε ≤ (K : ℝ) := by
    have h1 : 10 / ε ≤ (⌈10 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈10 / ε⌉₊ : ℝ) ≤ K := by exact_mod_cast (show ⌈10 / ε⌉₊ ≤ K by omega)
    linarith
  obtain ⟨ch, Ch, hch, hCh, hHd⟩ := hKH K hKuniv hKe
  have hAt := hAtK K hKA hKe
  set cP0 : ℝ := Real.exp (-(Bm + |Cm| + 3)) with hcP0
  set cK : ℝ := ch * cP0 / 6 with hcK
  have hcK0 : 0 < cK := by positivity
  refine ⟨K, 1 / 20, cK, by norm_num, hcK0, ?_⟩
  set Cp := max C_A 0 with hCp
  set E : ℝ := A * Real.log 2 * (1 + 2 ^ K + 2 ^ K * Cp) with hEdef
  have hE0 : 0 ≤ E := by positivity
  set Mc : ℝ := max 10 (10 * E / cK) with hMc
  have hMc10 : 10 ≤ Mc := le_max_left _ _
  have hMcE : 10 * E / cK ≤ Mc := le_max_right _ _
  set Λ : ℝ := max (max (max 100 (Real.log 1024)) (max (300 * |Cm|) ((10 / 9) * Real.log (100 * K))))
    (max ((1 / 3) * Real.log (100 * 3 ^ K)) (Mc ^ (1 / (1 - c)))) with hΛdef
  refine ⟨⌈Real.exp Λ⌉₊ + 1, fun H hH0 P r Q hP hprod hQ hlogQ hcase => ?_⟩
  have hHexp : Real.exp Λ ≤ H := by
    have := Nat.le_ceil (Real.exp Λ)
    have h2 : ((⌈Real.exp Λ⌉₊ + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast hH0
    push_cast at h2; linarith
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (Real.exp_pos _) hHexp
  set l := Real.log H with hldef
  have hlΛ : Λ ≤ l := by rw [hldef, ← Real.exp_le_exp, Real.exp_log hHpos]; exact hHexp
  have hl100 : 100 ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hlΛ
  have hl1024 : Real.log 1024 ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hlΛ
  have hlCm : 300 * |Cm| ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hlΛ
  have hlK : (10 / 9) * Real.log (100 * K) ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hlΛ
  have hl3K : (1 / 3) * Real.log (100 * 3 ^ K) ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlΛ
  have hlMc : Mc ^ (1 / (1 - c)) ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlΛ
  have hlpos : 0 < l := by linarith
  have hl1c : Mc ≤ l ^ (1 - c) := by
    have h1 := Real.rpow_le_rpow (by positivity) hlMc (show 0 ≤ 1 - c by linarith)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one] at h1
  have hlc_split : l ^ c * l ^ (1 - c) = l := by rw [← Real.rpow_add hlpos]; norm_num
  have hpowH : ∀ a : ℝ, (H : ℝ) ^ a = Real.exp (a * l) := fun a => rpow_eq_exp_log hHpos a
  have hexp_ge : ∀ (a b : ℝ), 0 < b → Real.log b ≤ a * l → b ≤ (H : ℝ) ^ a := by
    intro a b hb h
    rw [hpowH, ← Real.exp_log hb]; exact Real.exp_le_exp.2 h
  have hH1024 : (1024 : ℝ) ≤ H := by
    have := hexp_ge 1 1024 (by norm_num) (by linarith)
    rwa [Real.rpow_one] at this
  have hH1 : (1 : ℝ) ≤ H := by linarith
  have hH2 : 2 ≤ H := by exact_mod_cast (show (2 : ℝ) ≤ H by linarith)
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQle : (Q : ℝ) ≤ (H : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 : Real.log H ^ c ≤ l / 10 := by
      rw [← hldef]
      have h2 : l ^ c * 10 ≤ l ^ c * l ^ (1 - c) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    rw [rpow_eq_exp_log hHpos, ← Real.exp_log hQR]
    apply Real.exp_le_exp.2
    rw [← hldef] at h1 ⊢
    linarith
  have hH110 : (H : ℝ) ^ (1 / 10 : ℝ) ≤ H := by
    calc (H : ℝ) ^ (1 / 10 : ℝ) ≤ (H : ℝ) ^ (1 : ℝ) := rpow_mono_exp hH1 (by norm_num)
      _ = H := Real.rpow_one _
  have hQH : Q ≤ H := by exact_mod_cast (le_trans hQle hH110)
  have hHa_pos : ∀ a : ℝ, 0 < (H : ℝ) ^ a := fun a => Real.rpow_pos_of_pos hHpos a
  have hTlow : (H : ℝ) ^ (1 / 2 : ℝ) < (H : ℝ) ^ (1 - 1 / 20 : ℝ) / Q := by
    rw [lt_div_iff₀ hQR]
    have h1 : (H : ℝ) ^ (1 / 2 : ℝ) * Q ≤ (H : ℝ) ^ (1 / 2 : ℝ) * (H : ℝ) ^ (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hQle (hHa_pos _).le
    rw [← Real.rpow_add hHpos] at h1
    have h2 : (H : ℝ) ^ (1 / 2 + 1 / 10 : ℝ) < (H : ℝ) ^ (1 - 1 / 20 : ℝ) := by
      rw [hpowH, hpowH]; apply Real.exp_lt_exp.2; nlinarith
    linarith
  have hnfl : (H : ℝ) / Q - 1 ≤ ((H / Q : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := H) hQ
    have h2 : (H : ℝ) < ((H / Q : ℕ) : ℝ) * Q + Q := by exact_mod_cast this
    rw [div_sub_one hQR.ne', div_le_iff₀ hQR]; linarith
  have h3K : 100 * 3 ^ K ≤ (H : ℝ) ^ (3 : ℝ) := hexp_ge 3 _ (by positivity) (by linarith)
  obtain ⟨hnlow, hHβ⟩ := asymS_beta H Q ((H / Q : ℕ) : ℝ) ε K hH1024 hQR hQle hnfl hε hε2 hKε h3K
  have hHe : (2 : ℝ) ≤ (H : ℝ) ^ (1 - 1 / 20 : ℝ) := by
    refine hexp_ge _ 2 (by norm_num) ?_
    have : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    nlinarith
  -- Mertens on (H^{19/20}, H]
  set Msum := ∑ p ∈ (range (H + 1)).filter (fun p : ℕ => p.Prime ∧ (H : ℝ) ^ (1 - 1 / 20 : ℝ) < (p : ℝ)),
    (1 : ℝ) / p with hMsumdef
  have hyH : (H : ℝ) ^ (1 - 1 / 20 : ℝ) ≤ H := by
    calc (H : ℝ) ^ (1 - 1 / 20 : ℝ) ≤ (H : ℝ) ^ (1 : ℝ) := rpow_mono_exp hH1 (by norm_num)
      _ = H := Real.rpow_one _
  have hms := msum_le Bm Cm hMert H ((H : ℝ) ^ (1 - 1 / 20 : ℝ)) hHe hyH
  rw [← hMsumdef, Real.log_rpow hHpos, ← hldef] at hms
  have hMsum : Msum ≤ 6 / 100 := by
    have e1 : Real.log l - Real.log ((1 - 1 / 20) * l) = Real.log (1 / (1 - 1 / 20 : ℝ)) := by
      rw [Real.log_mul (by norm_num) hlpos.ne', Real.log_div one_ne_zero (by norm_num), Real.log_one]
      ring
    have e2 : Real.log (1 / (1 - 1 / 20 : ℝ)) ≤ 1 / 19 := log_inv_095
    have e3 : Cm / l ≤ |Cm| / l := div_le_div_of_nonneg_right (le_abs_self _) hlpos.le
    have e4 : Cm / ((1 - 1 / 20) * l) ≤ |Cm| / ((1 - 1 / 20) * l) :=
      div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    have e5 : |Cm| / l ≤ 1 / 300 := by rw [div_le_iff₀ hlpos]; linarith
    have e6 : |Cm| / ((1 - 1 / 20) * l) ≤ 1 / 285 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg Cm]
    linarith
  set β : ℝ := ((H : ℝ) ^ (1 - 1 / 20 : ℝ) / Q) ^ (-ε) + ((H / Q : ℕ) : ℝ) ^ (-ε)
      + (H : ℝ) ^ (1 / 2 : ℝ) / ((H / Q : ℕ) : ℝ) with hβdef
  have hX : 93 / 100 ≤ 1 - Msum - (H : ℝ) * β ^ K := by linarith
  -- (H − Q)^K
  have hKQ : (K : ℝ) * Q ≤ H / 100 := by
    have h1 : 100 * (K : ℝ) ≤ (H : ℝ) ^ (9 / 10 : ℝ) := hexp_ge _ _ (by positivity) (by linarith)
    have h2 : (K : ℝ) * Q ≤ K * (H : ℝ) ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left hQle (by positivity)
    have h3 : (H : ℝ) ^ (9 / 10 : ℝ) * (H : ℝ) ^ (1 / 10 : ℝ) = H := by
      rw [← Real.rpow_add hHpos]; norm_num
    have h4 : 100 * (K : ℝ) * (H : ℝ) ^ (1 / 10 : ℝ) ≤ H := by
      calc 100 * (K : ℝ) * (H : ℝ) ^ (1 / 10 : ℝ) ≤ (H : ℝ) ^ (9 / 10 : ℝ) * (H : ℝ) ^ (1 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (hHa_pos _).le
        _ = H := h3
    linarith
  have hHQK := asymS_HQK H Q K hHpos hQR.le (by exact_mod_cast hQH) hKQ
  -- tail term
  have hE2 := asymS_tail H A C_A Cp K hH1 (by linarith) (by linarith) (le_max_right _ _)
  rw [← hldef, ← hEdef] at hE2
  -- the head proportion from Theorem 10.20
  have hlog3Q : 0 < Real.log (3 * Q) := Real.log_pos (by linarith)
  set ρ : ℝ := cK / Real.log (3 * Q) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ : ∀ (Ph : Finset ℕ) (r : ℕ → ℕ), (∀ q ∈ Ph, q.Prime ∧ q ≠ 2 ∧ ord2 q ∣ Q) →
      ρ * (lcmOrd Ph : ℝ) ^ K ≤ completeAvoid K (lcmOrd Ph) Ph r := by
    intro Ph r' hPh
    have hordQ : ∀ q ∈ Ph, (ord2 q : ℝ) ≤ Q := fun q hq => by
      exact_mod_cast Nat.le_of_dvd hQ (hPh q hq).2.2
    have hZ4 : (4 : ℝ) ≤ max 4 (Q : ℝ) := le_max_left _ _
    have hV := heads_Vprod_ge Bm Cm hMert Ph (max 4 (Q : ℝ)) hZ4 (fun q hq =>
      ⟨(hPh q hq).1, (hPh q hq).2.1, le_trans (hordQ q hq) (le_max_right _ _)⟩)
    have hhead := (hHd (max 2 (Q : ℝ)) (le_max_left _ _) Ph r' (fun q hq =>
      ⟨(hPh q hq).1, (hPh q hq).2.1, le_trans (hordQ q hq) (le_max_right _ _)⟩)).1
    have hlogmax : Real.log (max 4 (Q : ℝ)) ≤ 2 * Real.log (3 * Q) := by
      rcases le_total (Q : ℝ) 4 with h | h
      · rw [max_eq_left h]
        have h1 : Real.log 4 ≤ 2 * Real.log 3 := by
          rw [show (2 : ℝ) * Real.log 3 = Real.log (3 ^ 2) by rw [Real.log_pow]; norm_num]
          exact Real.log_le_log (by norm_num) (by norm_num)
        have h2 : Real.log 3 ≤ Real.log (3 * Q) := Real.log_le_log (by norm_num) (by linarith)
        linarith
      · rw [max_eq_right h]
        have h1 : Real.log Q ≤ Real.log (3 * Q) := Real.log_le_log hQR (by linarith)
        have h2 : 0 ≤ Real.log (3 * Q) := hlog3Q.le
        linarith
    have hlogmax0 : 0 < Real.log (max 4 (Q : ℝ)) := Real.log_pos (by linarith)
    have hV' : cP0 / (6 * Real.log (3 * Q)) ≤ Vprod Ph := by
      refine le_trans ?_ hV
      have hcP0pos : 0 < cP0 := Real.exp_pos _
      apply div_le_div_of_nonneg_left hcP0pos.le (by positivity) (by linarith)
    have hL : (0 : ℝ) < (lcmOrd Ph : ℝ) ^ K := by
      have := lcmOrd_pos Ph (fun q hq => ⟨(hPh q hq).1, (hPh q hq).2.1⟩)
      positivity
    have hhp : ρ ≤ headProb K Ph r' := by
      calc ρ = ch * (cP0 / (6 * Real.log (3 * Q))) := by rw [hρdef, hcK]; field_simp
        _ ≤ ch * Vprod Ph := mul_le_mul_of_nonneg_left hV' hch.le
        _ ≤ _ := hhead
    unfold headProb at hhp
    rw [le_div_iff₀ hL] at hhp
    exact hhp
  -- assemble
  have hmain := thmS_main_gen (ε := ε) (C_A := C_A) (A := A) (ε' := 1 / 20) hK4 ρ hρ0 hε
    (by norm_num) (by norm_num) hBCp hAt H Q P r hH2 hQ hQH hP hprod hcase hρ
    hTlow hnlow hHe (by rw [← hMsumdef, ← hβdef]; linarith)
  rw [← hMsumdef, ← hβdef, ← hldef] at hmain
  have hHK : (0 : ℝ) ≤ (H : ℝ) ^ K := by positivity
  have h1 : ρ * ((99 / 100) * (H : ℝ) ^ K) * (93 / 100)
      ≤ ρ * ((H : ℝ) - Q) ^ K * (1 - Msum - (H : ℝ) * β ^ K) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hHQK hρ0) hX (by norm_num)
    exact mul_nonneg hρ0 (le_trans (by positivity) hHQK)
  -- E/l ≤ 0.4 ρ
  have hlc1 : 1 ≤ l ^ c := Real.one_le_rpow (by linarith) hc0.le
  have hlog3Q_le : Real.log (3 * Q) ≤ 3 * l ^ c := by
    rw [Real.log_mul (by norm_num) hQR.ne']
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    linarith
  have hEl : E / l ≤ 4 / 10 * ρ := by
    rw [hρdef, div_le_iff₀ hlpos]
    have h1' : 10 * E ≤ cK * l ^ (1 - c) := by
      have := hl1c; rw [div_le_iff₀ hcK0] at hMcE; nlinarith
    have h2 : 4 / 10 * (cK / Real.log (3 * Q)) * l ≥ 4 / 10 * (cK / (3 * l ^ c)) * l := by
      apply mul_le_mul_of_nonneg_right _ hlpos.le
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_left hcK0.le hlog3Q hlog3Q_le
    have hdiv : l / l ^ c = l ^ (1 - c) := by
      rw [div_eq_iff (ne_of_gt (by positivity))]; linarith [hlc_split, mul_comm (l ^ c) (l ^ (1 - c))]
    have h3 : 4 / 10 * (cK / (3 * l ^ c)) * l = 2 / 15 * cK * l ^ (1 - c) := by
      rw [← hdiv]; field_simp; ring
    nlinarith
  have h2 : (H : ℝ) ^ K * (E / l) ≤ (H : ℝ) ^ K * (4 / 10 * ρ) := mul_le_mul_of_nonneg_left hEl hHK
  have h3 : cK * (H : ℝ) ^ K / (2 * Real.log (3 * Q)) = ρ / 2 * (H : ℝ) ^ K := by
    rw [hρdef]; field_simp
  rw [h3]
  nlinarith

end E3

namespace E3

/-- **Theorem S (v26 range)** from published inputs: BGK, Bourgain (Kim 2.3), Bourgain–Chang (two-prime;
period-reduced Cor 4.5), PolyBSG, Brun–Titchmarsh. -/
theorem thmS26_lit (hBGK : Erdos10.E0.BGK) (hB : BourgainArbitrary) (hBC2 : Erdos10.E0.BourgainChangTwoPrime)
    (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh) (hBC : BourgainChangCor45) : TheoremS26 :=
  thmS26 (headDimOne_lit hBGK hB hBC2 hBSG hBT) (atomLemma_of_E0 hBGK hBSG) hBC

end E3

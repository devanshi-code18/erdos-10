import E5.Build

/-!
# The certified windows (paper Theorem 6.14, step (i): the transfer-operator certificates)

Exact checks by compiled evaluation (`native_decide`) of the verified checker `certOK`, `m = 14`
(`2^14` dyadic intervals), entry scale `S = 2^60`, `λ = lamN/10^8`:

| window | endpoint `q₁` | `λ` | target | check |
|---|---|---|---|---|
| `[0.46677, 0.53323]` | `0.53323` | `1.14861290` | `λ^5 < 2` (`r* < 1/5`) | `certA_ok` |
| `[0.47713, 0.52287]` | `0.52287` | `1.12237256` | `λ^6 < 2` (`r* < 1/6`) | `certB_ok` |
| `[0.44821, 0.55179]` | `0.55179` | `1.18912749` | `λ^4 < 2` (`r* < 1/4`) | `certC_ok` |
-/

namespace E5

open Real

def PA : Params where
  m := 14
  qn := 53323
  qd := 100000
  pa := 1
  pb := 1
  S := 2 ^ 60
  lamN := 114861290
  lamD := 10 ^ 8
def PB : Params where
  m := 14
  qn := 52287
  qd := 100000
  pa := 1
  pb := 1
  S := 2 ^ 60
  lamN := 112237256
  lamD := 10 ^ 8
def PC : Params where
  m := 14
  qn := 55179
  qd := 100000
  pa := 1
  pb := 1
  S := 2 ^ 60
  lamN := 118912749
  lamD := 10 ^ 8

def EA : Array ℕ := buildE PA
def HA : Array ℕ := buildH PA EA
def EB : Array ℕ := buildE PB
def HB : Array ℕ := buildH PB EB
def EC : Array ℕ := buildE PC
def HC : Array ℕ := buildH PC EC

theorem certA_ok : certOK PA (fun a => EA[a]!) (fun i => HA[i]!) (hMin HA) (hMax HA) = true := by
  native_decide
theorem certB_ok : certOK PB (fun a => EB[a]!) (fun i => HB[i]!) (hMin HB) (hMax HB) = true := by
  native_decide
theorem certC_ok : certOK PC (fun a => EC[a]!) (fun i => HC[i]!) (hMin HC) (hMax HC) = true := by
  native_decide


/-- generic: an accepted certificate gives `r* ≤ log₂ λ` uniformly on the window -/
theorem window_bound (P : Params) (E h : ℕ → ℕ) (hLo hHi : ℕ) (hc : certOK P E h hLo hHi = true)
    (hp : P.pa = 1 ∧ P.pb = 1) :
    ∃ C : ℝ, ∀ q : ℝ, 1 - (P.qn : ℝ) / P.qd ≤ q → q ≤ (P.qn : ℝ) / P.qd → ∀ b : ℕ, ∀ v : ℝ,
      0 ≤ v → v < 1 → Bsum q 1 b v ≤ C * ((P.lamN : ℝ) / P.lamD) ^ b := by
  refine ⟨(hHi : ℝ) / hLo, fun q h1 h2 b v hv0 hv1 => ?_⟩
  have := cert_sound P E h hLo hHi hc q h1 h2 b v hv0 hv1
  rwa [hp.1, hp.2, Nat.cast_one, div_one] at this

/-- turn `λ^K < 2` into `r* < 1/K` -/
theorem rate_of_pow_lt (lam : ℝ) (hlam : 0 < lam) (K : ℕ) (hK : 1 ≤ K) (h : lam ^ K < 2) :
    Real.logb 2 lam < 1 / K ∧ ∀ b : ℕ, lam ^ b = (2 : ℝ) ^ (Real.logb 2 lam * b) := by
  refine ⟨?_, fun b => ?_⟩
  · have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    rw [lt_div_iff₀ hK']
    have : Real.logb 2 (lam ^ (K : ℝ)) < Real.logb 2 2 := by
      apply Real.logb_lt_logb (by norm_num) (by positivity)
      rw [Real.rpow_natCast]; exact h
    rw [Real.logb_self_eq_one (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos hlam] at this
    linarith
  · rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hlam,
      Real.rpow_natCast]

/-- **Certified window for `r* < 1/5` (Theorem A′).** There are `r < 1/5` and `C` such that for every
`q ∈ [0.46677, 0.53323]`, every `b ≥ 0` and every `v ∈ [0,1)`:
`B_b(v) = Σ_{k<2^b} Π_{i=1}^{b} |g_q((k+v)/2^i)| ≤ C·2^{r b}`. Here `r = log₂ 1.1486129`. -/
theorem rstar_fifth : ∃ r : ℝ, r < 1 / 5 ∧ ∃ C : ℝ, ∀ q : ℝ, 46677 / 100000 ≤ q → q ≤ 53323 / 100000 →
    ∀ b : ℕ, ∀ v : ℝ, 0 ≤ v → v < 1 → Bsum q 1 b v ≤ C * (2 : ℝ) ^ (r * b) := by
  obtain ⟨C, hC⟩ := window_bound PA _ _ _ _ certA_ok ⟨rfl, rfl⟩
  have hlam : (0 : ℝ) < (PA.lamN : ℝ) / PA.lamD := by simp [PA]
  have hpow : ((PA.lamN : ℝ) / PA.lamD) ^ 5 < 2 := by simp [PA]; norm_num
  obtain ⟨hr, he⟩ := rate_of_pow_lt _ hlam 5 (by norm_num) hpow
  refine ⟨_, by exact_mod_cast hr, C, fun q h1 h2 b v hv0 hv1 => ?_⟩
  rw [← he]
  exact hC q (by simp [PA]; norm_num; linarith) (by simp [PA]; norm_num; try linarith) b v hv0 hv1

/-- **Certified window for `r* < 1/6` (Theorem A)**, `q ∈ [0.47713, 0.52287]`, `r = log₂ 1.12237256`. -/
theorem rstar_sixth : ∃ r : ℝ, r < 1 / 6 ∧ ∃ C : ℝ, ∀ q : ℝ, 47713 / 100000 ≤ q → q ≤ 52287 / 100000 →
    ∀ b : ℕ, ∀ v : ℝ, 0 ≤ v → v < 1 → Bsum q 1 b v ≤ C * (2 : ℝ) ^ (r * b) := by
  obtain ⟨C, hC⟩ := window_bound PB _ _ _ _ certB_ok ⟨rfl, rfl⟩
  have hlam : (0 : ℝ) < (PB.lamN : ℝ) / PB.lamD := by simp [PB]
  have hpow : ((PB.lamN : ℝ) / PB.lamD) ^ 6 < 2 := by simp [PB]; norm_num
  obtain ⟨hr, he⟩ := rate_of_pow_lt _ hlam 6 (by norm_num) hpow
  refine ⟨_, by exact_mod_cast hr, C, fun q h1 h2 b v hv0 hv1 => ?_⟩
  rw [← he]
  exact hC q (by simp [PB]; norm_num; linarith) (by simp [PB]; norm_num; try linarith) b v hv0 hv1

/-- **Certified window for `r* < 1/4`**, `q ∈ [0.44821, 0.55179]`, `r = log₂ 1.18912749`. -/
theorem rstar_quarter : ∃ r : ℝ, r < 1 / 4 ∧ ∃ C : ℝ, ∀ q : ℝ, 44821 / 100000 ≤ q → q ≤ 55179 / 100000 →
    ∀ b : ℕ, ∀ v : ℝ, 0 ≤ v → v < 1 → Bsum q 1 b v ≤ C * (2 : ℝ) ^ (r * b) := by
  obtain ⟨C, hC⟩ := window_bound PC _ _ _ _ certC_ok ⟨rfl, rfl⟩
  have hlam : (0 : ℝ) < (PC.lamN : ℝ) / PC.lamD := by simp [PC]
  have hpow : ((PC.lamN : ℝ) / PC.lamD) ^ 4 < 2 := by simp [PC]; norm_num
  obtain ⟨hr, he⟩ := rate_of_pow_lt _ hlam 4 (by norm_num) hpow
  refine ⟨_, by exact_mod_cast hr, C, fun q h1 h2 b v hv0 hv1 => ?_⟩
  rw [← he]
  exact hC q (by simp [PC]; norm_num; linarith) (by simp [PC]; norm_num; try linarith) b v hv0 hv1

/-! ## Endpoint slack (referee) and the `L^p` variant (Theorem A‴, `p = 3/2`) -/

def PSl : Params where
  m := 14
  qn := 53326
  qd := 100000
  pa := 1
  pb := 1
  S := 2 ^ 60
  lamN := 114868391
  lamD := 10 ^ 8
def PE : Params where
  m := 13
  qn := 584
  qd := 1000
  pa := 3
  pb := 2
  S := 2 ^ 60
  lamN := 109035185
  lamD := 10 ^ 8
def PF : Params where
  m := 15
  qn := 5841
  qd := 10000
  pa := 3
  pb := 2
  S := 2 ^ 60
  lamN := 109046127
  lamD := 10 ^ 8

def ESl : Array ℕ := buildE PSl
def HSl : Array ℕ := buildH PSl ESl
def EE : Array ℕ := buildE PE
def HE : Array ℕ := buildH PE EE
def EF : Array ℕ := buildE PF
def HF : Array ℕ := buildH PF EF

theorem certSl_ok : certOK PSl (fun a => ESl[a]!) (fun i => HSl[i]!) (hMin HSl) (hMax HSl) = true := by
  native_decide
theorem certE_ok : certOK PE (fun a => EE[a]!) (fun i => HE[i]!) (hMin HE) (hMax HE) = true := by
  native_decide
theorem certF_ok : certOK PF (fun a => EF[a]!) (fun i => HF[i]!) (hMin HF) (hMax HF) = true := by
  native_decide

/-- generic form for any rational weight exponent `p = pa/pb` -/
theorem window_bound_p (P : Params) (E h : ℕ → ℕ) (hLo hHi : ℕ) (hc : certOK P E h hLo hHi = true) :
    ∃ C : ℝ, ∀ q : ℝ, 1 - (P.qn : ℝ) / P.qd ≤ q → q ≤ (P.qn : ℝ) / P.qd → ∀ b : ℕ, ∀ v : ℝ,
      0 ≤ v → v < 1 → Bsum q ((P.pa : ℝ) / P.pb) b v ≤ C * ((P.lamN : ℝ) / P.lamD) ^ b :=
  ⟨(hHi : ℝ) / hLo, fun q h1 h2 b v hv0 hv1 => cert_sound P E h hLo hHi hc q h1 h2 b v hv0 hv1⟩

/-- **Endpoint slack for the LDP lower bound of Theorem A′** (referee item): `r* < 1/5` on
`[0.46674, 0.53326]`, `r = log₂ 1.14868391`. -/
theorem rstar_fifth_slack : ∃ r : ℝ, r < 1 / 5 ∧ ∃ C : ℝ, ∀ q : ℝ, 46674 / 100000 ≤ q →
    q ≤ 53326 / 100000 → ∀ b : ℕ, ∀ v : ℝ, 0 ≤ v → v < 1 → Bsum q 1 b v ≤ C * (2 : ℝ) ^ (r * b) := by
  obtain ⟨C, hC⟩ := window_bound PSl _ _ _ _ certSl_ok ⟨rfl, rfl⟩
  have hlam : (0 : ℝ) < (PSl.lamN : ℝ) / PSl.lamD := by simp [PSl]
  have hpow : ((PSl.lamN : ℝ) / PSl.lamD) ^ 5 < 2 := by simp [PSl]; norm_num
  obtain ⟨hr, he⟩ := rate_of_pow_lt _ hlam 5 (by norm_num) hpow
  refine ⟨_, by exact_mod_cast hr, C, fun q h1 h2 b v hv0 hv1 => ?_⟩
  rw [← he]
  exact hC q (by simp [PSl]; norm_num; linarith) (by simp [PSl]; norm_num; try linarith) b v hv0 hv1

/-- **Theorem A‴ certificate (`L^p`, `p = 3/2`).** There are `ρ < 1/8 = 1/2 − p/4` and `C` such that for
every `q ∈ [0.416, 0.584]`, `b ≥ 0`, `v ∈ [0,1)`: `Σ_{k<2^b} Π_{i=1}^{b} |g_q((k+v)/2^i)|^{3/2} ≤ C·2^{ρ b}`
(`m = 13`, `ρ = log₂ 1.09035185`). -/
theorem rho_three_halves : ∃ ρ : ℝ, ρ < 1 / 8 ∧ ∃ C : ℝ, ∀ q : ℝ, 416 / 1000 ≤ q → q ≤ 584 / 1000 →
    ∀ b : ℕ, ∀ v : ℝ, 0 ≤ v → v < 1 → Bsum q (3 / 2) b v ≤ C * (2 : ℝ) ^ (ρ * b) := by
  obtain ⟨C, hC⟩ := window_bound_p PE _ _ _ _ certE_ok
  have hlam : (0 : ℝ) < (PE.lamN : ℝ) / PE.lamD := by simp [PE]
  have hpow : ((PE.lamN : ℝ) / PE.lamD) ^ 8 < 2 := by simp [PE]; norm_num
  obtain ⟨hr, he⟩ := rate_of_pow_lt _ hlam 8 (by norm_num) hpow
  refine ⟨_, by exact_mod_cast hr, C, fun q h1 h2 b v hv0 hv1 => ?_⟩
  rw [← he]
  have := hC q (by simp [PE]; norm_num; linarith) (by simp [PE]; norm_num; try linarith) b v hv0 hv1
  simpa [PE] using this

/-- **Endpoint slack for Theorem A‴** (referee item): `ρ_{3/2} < 1/8` on `[0.4159, 0.5841]`
(`m = 15`, `ρ = log₂ 1.09046127`). -/
theorem rho_three_halves_slack : ∃ ρ : ℝ, ρ < 1 / 8 ∧ ∃ C : ℝ, ∀ q : ℝ, 4159 / 10000 ≤ q →
    q ≤ 5841 / 10000 → ∀ b : ℕ, ∀ v : ℝ, 0 ≤ v → v < 1 → Bsum q (3 / 2) b v ≤ C * (2 : ℝ) ^ (ρ * b) := by
  obtain ⟨C, hC⟩ := window_bound_p PF _ _ _ _ certF_ok
  have hlam : (0 : ℝ) < (PF.lamN : ℝ) / PF.lamD := by simp [PF]
  have hpow : ((PF.lamN : ℝ) / PF.lamD) ^ 8 < 2 := by simp [PF]; norm_num
  obtain ⟨hr, he⟩ := rate_of_pow_lt _ hlam 8 (by norm_num) hpow
  refine ⟨_, by exact_mod_cast hr, C, fun q h1 h2 b v hv0 hv1 => ?_⟩
  rw [← he]
  have := hC q (by simp [PF]; norm_num; linarith) (by simp [PF]; norm_num; try linarith) b v hv0 hv1
  simpa [PF] using this

/-! ## `r* < 1/2` on the Theorem A‴ window (used by its steps (iv)); direct certificate instead of convexity -/

def PG : Params where
  m := 12
  qn := 5841
  qd := 10000
  pa := 1
  pb := 1
  S := 2 ^ 60
  lamN := 125076884
  lamD := 10 ^ 8

def EG : Array ℕ := buildE PG
def HG : Array ℕ := buildH PG EG

theorem certG_ok : certOK PG (fun a => EG[a]!) (fun i => HG[i]!) (hMin HG) (hMax HG) = true := by
  native_decide

/-- **`r* < 1/2` on `[0.4159, 0.5841]`** (`m = 12`, `r = log₂ 1.25076884`). -/
theorem rstar_half : ∃ r : ℝ, r < 1 / 2 ∧ ∃ C : ℝ, ∀ q : ℝ, 4159 / 10000 ≤ q → q ≤ 5841 / 10000 →
    ∀ b : ℕ, ∀ v : ℝ, 0 ≤ v → v < 1 → Bsum q 1 b v ≤ C * (2 : ℝ) ^ (r * b) := by
  obtain ⟨C, hC⟩ := window_bound PG _ _ _ _ certG_ok ⟨rfl, rfl⟩
  have hlam : (0 : ℝ) < (PG.lamN : ℝ) / PG.lamD := by simp [PG]
  have hpow : ((PG.lamN : ℝ) / PG.lamD) ^ 2 < 2 := by simp [PG]; norm_num
  obtain ⟨hr, he⟩ := rate_of_pow_lt _ hlam 2 (by norm_num) hpow
  refine ⟨_, by exact_mod_cast hr, C, fun q h1 h2 b v hv0 hv1 => ?_⟩
  rw [← he]
  exact hC q (by simp [PG]; norm_num; linarith) (by simp [PG]; norm_num; try linarith) b v hv0 hv1

end E5

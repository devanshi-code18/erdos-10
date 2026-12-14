import E6.SignedCount

/-! # Exact constants for the signed density bounds -/

namespace Erdos10.Explicit.Signed

noncomputable section

def mCap : ℝ := 648820/1000000000

def localCap : ℝ := 166593/1000000000

/-- Literature-safe cap: `2 · 0.6601619 · 1.93656 < 2.5569`. -/
def a1cap : ℝ := 25569/10000

lemma a1cap_ge_literature_product : (2:ℝ)*(6601619/10000000)*(193656/100000) < a1cap := by
  norm_num [a1cap]

def delta9cap : ℝ := 181427049/10000000000000

def delta10cap : ℝ := 72522426/10000000000000

def pairFactor : Layout → ℝ
  | .window => 4
  | .prefix => 33907/10000

def seedCap : Layout → ℝ
  | .window => 814/100
  | .prefix => 657488/100000

def densityCap : Layout → ℝ
  | .window => 7/2500
  | .prefix => 459/200000

def secondCap (w : Layout) : ℝ := 2*(1+localCap)+seedCap w*mCap

theorem numeric_local :
    ((Real.sqrt delta10cap + correction*Real.sqrt delta9cap)/(1-correction))^2 < localCap := by
  have h9 : Real.sqrt delta9cap ≤ (425942542/100000000000:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num [delta9cap]
  have h10 : Real.sqrt delta10cap ≤ (269299882/100000000000:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num [delta10cap]
  have hc : 0<1-correction := by norm_num [correction]
  have hn : 0≤(Real.sqrt delta10cap + correction*Real.sqrt delta9cap)/(1-correction) := by
    unfold correction; positivity
  have hle : (Real.sqrt delta10cap + correction*Real.sqrt delta9cap)/(1-correction) ≤
      ((269299882/100000000000:ℝ)+correction*(425942542/100000000000))/(1-correction) := by
    exact div_le_div_of_nonneg_right (add_le_add h10 (mul_le_mul_of_nonneg_left h9 (by norm_num [correction]))) hc.le
  exact (pow_le_pow_left₀ hn hle _).trans_lt (by norm_num [correction,localCap])

theorem seed_numeric (w : Layout) : (pairFactor w-1)*a1cap+(2/3)*Real.log 2 ≤ seedCap w := by
  have hl := Real.log_two_lt_d9
  cases w
  · simpa [pairFactor,seedCap,a1cap] using
      (show (4-1:ℝ)*(25569/10000)+(2/3)*Real.log 2≤814/100 by linarith)
  · simpa [pairFactor,seedCap,a1cap] using
      (show (33907/10000-1:ℝ)*(25569/10000)+(2/3)*Real.log 2≤657488/100000 by linarith)

theorem secondCap_pos (w : Layout) : 0<secondCap w := by
  cases w <;> norm_num [secondCap,localCap,seedCap,mCap]

theorem final_numeric (w : Layout) : 1-2/secondCap w < densityCap w := by
  cases w <;> norm_num [secondCap,localCap,seedCap,mCap,densityCap]

end
end Erdos10.Explicit.Signed

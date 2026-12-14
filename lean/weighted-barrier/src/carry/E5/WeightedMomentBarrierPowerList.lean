import E5.WeightedMomentBarrierConsequences

/-! # Binary weight counts powers of two, including repetitions -/

namespace Erdos10.WeightedBarrier
open Filter
open scoped Classical Topology

private lemma wt_add_one_le (m : ℕ) : E4.wt (m+1)≤E4.wt m+1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · change E4.wt 1≤E4.wt 0+1
      rw [E4.wt_def 1]
      norm_num [E4.wt_zero]
    let d := m/2
    have hd : d < m := Nat.div_lt_self hm (by decide)
    have hr := Nat.mod_add_div m 2
    have hb := Nat.mod_lt m (by decide : 0<2)
    by_cases h : m%2=0
    · have h₀ : 2*d=m := by dsimp [d]; omega
      have h₁ : 2*d+1=m+1 := by omega
      rw [← h₁,← h₀,E4.wt_two_mul_add d 1 (by decide),show 2*d=2*d+0 by simp,
        E4.wt_two_mul_add d 0 (by decide)]
      omega
    · have h₀ : 2*d+1=m := by dsimp [d]; omega
      have h₁ : 2*(d+1)+0=m+1 := by omega
      calc
        E4.wt (m+1) = E4.wt (d+1) := by rw [← h₁,E4.wt_two_mul_add _ _ (by decide),zero_add]
        _ ≤ E4.wt d+1 := ih d hd
        _ ≤ _ := by
          rw [← h₀,E4.wt_two_mul_add d 1 (by decide : 1<2)]
          omega

lemma wt_add_two_pow_le (j m : ℕ) : E4.wt (m+2^j)≤E4.wt m+1 := by
  induction j generalizing m with
  | zero => simpa using wt_add_one_le m
  | succ j ih =>
    let d := m/2
    let r := m%2
    have hr : r<2 := Nat.mod_lt m (by decide)
    have hm : r+2*d=m := Nat.mod_add_div m 2
    have h₁ : m+2^(j+1)=2*(d+2^j)+r := by rw [pow_succ']; omega
    rw [h₁,E4.wt_two_mul_add _ _ hr]
    have h₂ : 2*d+r=m := by omega
    have hm' : E4.wt m=E4.wt d+r := by
      calc
        E4.wt m = E4.wt (2*d+r) := congrArg E4.wt h₂.symm
        _ = E4.wt d+r := by rw [E4.wt_two_mul_add _ _ hr]; omega
    rw [hm']
    have h := ih d
    omega

lemma wt_powlist_le_length (l : List ℕ) : E4.wt ((l.map (fun j=> (2:ℕ)^j)).sum)≤l.length := by
  induction l with
  | nil => simp [E4.wt_zero]
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [add_comm]
    exact (wt_add_two_pow_le j _).trans (Nat.add_le_add_right ih 1)

/-- Every list representation (not only lists of distinct powers) is excluded. -/
theorem no_short_mersenne_powerlist {w : Weights} {c : ℝ} (hw : MersenneExcluded w c) :
    ∀ᶠ L : ℕ in atTop, ∀ (p : ℕ) (l : List ℕ), p.Prime → 0<w p →
      2^L-1=p+(l.map (fun j=> (2:ℕ)^j)).sum → c*(L:ℝ)<(l.length:ℝ) := by
  filter_upwards [hw] with L hL p l hp hpos he
  have hs : 2^L-1-p=(l.map (fun j=> (2:ℕ)^j)).sum := by omega
  have h := hL p hp (by omega) hpos
  have hw' : (E4.wt ((l.map (fun j=> (2:ℕ)^j)).sum):ℝ)≤l.length := by exact_mod_cast wt_powlist_le_length l
  rw [hs] at h
  exact h.trans_le hw'

end Erdos10.WeightedBarrier

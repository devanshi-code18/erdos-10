module
public import E1.FixedLocalInterface
@[expose] public section

open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace Erdos10.E1

/-- Prefix count of failures among odd positive integers, with the same
normalization as the dyadic densities. -/
def prefixOddFailureCount (k X : ℕ) : ℝ := 2*((((Finset.Ioc 0 X).filter (fun n => Odd n ∧ ¬oddPrimeRepresented k n)).card:ℕ):ℝ)

def oddFailureDensity (k X : ℕ) : ℝ := prefixOddFailureCount k X/(X:ℝ)

private lemma prefix_split (k a b : ℕ) (hab : a≤b) : prefixOddFailureCount k b = prefixOddFailureCount k a +
    2*(((Finset.Ioc a b).filter (fun n => Odd n ∧ ¬oddPrimeRepresented k n)).card:ℝ) := by
  let P (n : ℕ) : Prop := Odd n ∧ ¬oddPrimeRepresented k n
  have hs : ((Finset.Ioc 0 a).filter P)∪((Finset.Ioc a b).filter P) = ((Finset.Ioc 0 b).filter P) := by
    ext n
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h0,hn⟩,hp⟩|⟨⟨ha,hn⟩,hp⟩)
      · exact ⟨⟨h0,hn.trans hab⟩,hp⟩
      · exact ⟨⟨by omega,hn⟩,hp⟩
    · rintro ⟨⟨h0,hn⟩,hp⟩
      by_cases ha : n≤a
      · exact Or.inl ⟨⟨h0,ha⟩,hp⟩
      · exact Or.inr ⟨⟨by omega,hn⟩,hp⟩
  have hd : Disjoint ((Finset.Ioc 0 a).filter P) ((Finset.Ioc a b).filter P) := by
    apply Finset.disjoint_left.mpr
    intro n h1 h2
    have h₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have h₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have h := Finset.card_union_of_disjoint hd
  rw [hs] at h
  unfold prefixOddFailureCount
  change 2*((((Finset.Ioc 0 b).filter P).card):ℝ) = 2*((((Finset.Ioc 0 a).filter P).card):ℝ)+2*((((Finset.Ioc a b).filter P).card):ℝ)
  rw [h,Nat.cast_add]
  ring

private lemma prefix_near_double (k n : ℕ) : |prefixOddFailureCount k n-prefixOddFailureCount k (2*(n/2))|≤2 := by
  have ha : 2*(n/2)≤n := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  rw [prefix_split k _ _ ha]
  let s := (Finset.Ioc (2*(n/2)) n).filter (fun q => Odd q ∧ ¬oddPrimeRepresented k q)
  change |prefixOddFailureCount k (2*(n/2))+2*(s.card:ℝ)-prefixOddFailureCount k (2*(n/2))|≤2
  have hC : s.card≤1 := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
  have hC' : (s.card:ℝ)≤1 := by exact_mod_cast hC
  rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
  linarith only [hC']

/-- Convergence for the moving interval `(X,2X]` implies convergence for
prefixes, accounting for the single unpaired integer in an odd endpoint. -/
theorem prefix_density_of_dyadic (k : ℕ) (p : ℝ) (h : Tendsto (dyadicOddFailureDensity k) atTop (𝓝 p)) :
    Tendsto (oddFailureDensity k) atTop (𝓝 p) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  let a := ε/2
  have ha : 0<a := by unfold a; positivity
  let F := prefixOddFailureCount k
  let E (n : ℕ) := |F n-p*n|
  have hD := h (a/2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hD
  obtain ⟨A,hA⟩ := exists_nat_gt ((2+|p|)/(a/2))
  let N₁ := max 1 (max N A)
  let B := ∑ n∈Finset.range (2*N₁+2),E n
  have hB : 0≤B := Finset.sum_nonneg (fun n _ => abs_nonneg _)
  have hLin (n : ℕ) : E n≤a*n+B := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n<2*N₁+2
      · have hb : E n≤B := Finset.single_le_sum (f:=E) (fun x _ => abs_nonneg _) (Finset.mem_range.mpr hn)
        exact hb.trans (by have hh : 0≤a*n := by positivity
                           linarith only [hh])
      push Not at hn
      let y := n/2
      have hy : N₁≤y := by change N₁≤n/2; omega
      have hy₀ : 0<y := by have h := le_max_left 1 (max N A); omega
      have hyN : N≤y := (le_max_left N A).trans ((le_max_right 1 _).trans hy)
      have hyA : A≤y := (le_max_right N A).trans ((le_max_right 1 _).trans hy)
      have hyR : 0<(y:ℝ) := by exact_mod_cast hy₀
      have hSmall : 2+|p|≤(a/2)*(y:ℝ) := by
        have ha2 : 0<a/2 := by positivity
        have hh := (div_lt_iff₀ ha2).mp hA
        have hyy : (A:ℝ)≤y := by exact_mod_cast hyA
        have hc := mul_le_mul_of_nonneg_left hyy ha2.le
        linarith only [hh,hc]
      have hPair := hN y hyN
      rw [Real.dist_eq] at hPair
      have hPair' : |F (2*y)-F y-p*y|≤(a/2)*(y:ℝ) := by
        have he : F (2*y)-F y-p*y = (dyadicOddFailureDensity k y-p)*(y:ℝ) := by
          unfold dyadicOddFailureDensity oddFailures F
          rw [prefix_split k y (2*y) (by omega)]
          field_simp
          ring
        rw [he,abs_mul,abs_of_pos hyR]
        exact mul_le_mul_of_nonneg_right hPair.le hyR.le
      have hRest : |F n-F (2*y)-p*((n:ℝ)-2*(y:ℝ))|≤2+|p| := by
        have h₂ : (2:ℝ)*(y:ℝ)≤n := by exact_mod_cast (show 2*y≤n by dsimp [y]; omega)
        have h₃ : (n:ℝ)≤2*(y:ℝ)+1 := by exact_mod_cast (show n≤2*y+1 by dsimp [y]; omega)
        have h₀ : 0≤(n:ℝ)-2*(y:ℝ) := by linarith only [h₂]
        have h₁ : (n:ℝ)-2*(y:ℝ)≤1 := by linarith only [h₃]
        have hh := abs_sub (F n-F (2*y)) (p*((n:ℝ)-2*y))
        rw [abs_mul,abs_of_nonneg h₀] at hh
        have hMul := mul_le_mul_of_nonneg_left h₁ (abs_nonneg p)
        have hRest := prefix_near_double k n
        change |F n-F (2*y)|≤2 at hRest
        linarith only [hh,hRest,hMul]
      have hSum : E n≤E y+|F (2*y)-F y-p*y|+|F n-F (2*y)-p*((n:ℝ)-2*(y:ℝ))| := by
        unfold E
        rw [show F n-p*n = ((F y-p*y)+(F (2*y)-F y-p*y))+(F n-F (2*y)-p*((n:ℝ)-2*(y:ℝ))) by ring]
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      have hyr : (2:ℝ)*(y:ℝ)≤n := by exact_mod_cast (show 2*y≤n by dsimp [y]; omega)
      have hm := mul_le_mul_of_nonneg_left hyr ha.le
      have hRec := ih y (by dsimp [y]; omega)
      linarith only [hSum,hPair',hRest,hSmall,hRec,hm]
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (1+4*B/ε)
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hnR : (n₀:ℝ)≤n := by exact_mod_cast hn
  have hpos : (0:ℝ)<n := by
    have hnonneg : 0≤4*B/ε := by positivity
    linarith only [hnR,hn₀,hnonneg]
  rw [Real.dist_eq,oddFailureDensity]
  have he : prefixOddFailureCount k n/(n:ℝ)-p=(F n-p*n)/(n:ℝ) := by unfold F; field_simp
  rw [he,abs_div,abs_of_pos hpos]
  apply (div_lt_iff₀ hpos).mpr
  have hB' := (div_lt_iff₀ hε).mp (show 4*B/ε < (n:ℝ) by linarith only [hnR,hn₀])
  have hh := hLin n
  change |F n-p*n|≤(ε/2)*(n:ℝ)+B at hh
  linarith only [hh,hB',show 0<ε*(n:ℝ) by positivity]

/-- Theorem 8.17's natural density conclusion, normalized among odd
integers, under the exact Hypothesis 8.2 and named Theorem 8.3 interface. -/
theorem fixed_density (hm : MertensReciprocal) (hl : MertensLogPrime)
    (hLocal : FixedLocal83Interface) (hHL : AveragedHardyLittlewood) (k : ℕ) (hk : 2≤k) :
    Tendsto (oddFailureDensity k) atTop (𝓝 (piCov k)) :=
  prefix_density_of_dyadic k (piCov k) (fixed_density_dyadic hm hl hLocal hHL k hk)

end Erdos10.E1

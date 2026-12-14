import E8.HighMeasure

/-! # High-digit estimate on rational grids -/
namespace E8
open Set Finset

private lemma fract_scale_grid (d m a : ℕ) (β : ℝ) (hd : d ≠ 0) :
    (d:ℝ) * Int.fract ((m:ℝ)*(a:ℝ)/d+β) =
      (m:ℝ)*(a:ℝ) + d*β - d*(⌊(m:ℝ)*(a:ℝ)/d+β⌋:ℤ) := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  unfold Int.fract
  field_simp

lemma grid_same_cell_modEq (d m a b : ℕ) (β : ℝ) (hd : 0 < d)
    (hm : Nat.Coprime m d)
    (hdist : |Int.fract ((m:ℝ)*(a:ℝ)/d+β) - Int.fract (m*(b:ℝ)/d+β)| < 1/(d:ℝ)) :
    a ≡ b [MOD d] := by
  let f (c : ℕ) : ℤ := ⌊(m:ℝ)*(c:ℝ)/d+β⌋
  let k : ℤ := ((m:ℤ)*a-(m:ℤ)*b) - (d:ℤ)*(f a-f b)
  have heq : (k:ℝ) = d*(Int.fract ((m:ℝ)*(a:ℝ)/d+β)-Int.fract (m*(b:ℝ)/d+β)) := by
    rw [mul_sub,fract_scale_grid d m a β hd.ne',fract_scale_grid d m b β hd.ne']
    unfold k f
    push_cast
    ring
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hR : |(k:ℝ)| < 1 := by
    rw [heq,abs_mul,abs_of_pos hdR,mul_comm (d:ℝ)]
    exact (lt_div_iff₀ hdR).mp hdist
  have hZ : |k| < 1 := by exact_mod_cast hR
  have hk : k = 0 := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hZ
    omega
  have hh : ((m:ℤ)*a) ≡ ((m:ℤ)*b) [ZMOD d] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨f b - f a, ?_⟩
    dsimp [k] at hk
    linear_combination -hk
  have hnat : m*a ≡ m*b [MOD d] := by exact_mod_cast hh
  exact Nat.ModEq.cancel_left_of_coprime hm.symm hnat

noncomputable def gridPoint (d m : ℕ) (β : ℝ) (a : ℕ) : ℝ :=
  Int.fract ((m:ℝ)*(a:ℝ)/d+β)

noncomputable def leadingCell (B : ℕ) (y : ℝ) : ℕ := ⌊(2:ℝ)^(B+1)*y⌋₊

lemma leadingCell_le {B : ℕ} {y : ℝ} (hy : 0 ≤ y) (h₁ : y < 1) :
    leadingCell B y < 2^(B+1) := by
  unfold leadingCell
  apply (Nat.floor_lt (by positivity)).2
  push_cast
  simpa using mul_lt_mul_of_pos_left h₁ (by positivity : 0 < (2:ℝ)^(B+1))

lemma leadingCell_dist {B : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (heq : leadingCell B x = leadingCell B y) : |x-y| < 1 / (2:ℝ)^(B+1) := by
  let P := (2:ℝ)^(B+1)
  have hp : 0 < P := by dsimp [P]; positivity
  have ha : (leadingCell B x:ℝ) ≤ P*x := Nat.floor_le (show 0 ≤ P*x by positivity)
  have hb : (leadingCell B y:ℝ) ≤ P*y := Nat.floor_le (show 0 ≤ P*y by positivity)
  have hc : P*x < (leadingCell B x:ℝ)+1 := Nat.lt_floor_add_one _
  have hd : P*y < (leadingCell B y:ℝ)+1 := Nat.lt_floor_add_one _
  rw [heq] at ha hc
  have hsub : P*x-P*y < 1 := by linarith
  have hsub' : P*y-P*x < 1 := by linarith
  apply abs_lt.mpr
  constructor
  · have h' := (lt_div_iff₀ hp).2 (show (y-x)*P < 1 by linear_combination hsub')
    linarith
  · exact (lt_div_iff₀ hp).2 (show (x-y)*P<1 by linear_combination hsub)

private lemma count_grid_in_good_cells (B d m copies : ℕ) (β a₀ : ℝ)
    (hd : 0<d) (hm : Nat.Coprime m d) (hB : d ≤ 2^(B+1)) :
    (((range (d*copies)).filter (fun a => leadingCell B (gridPoint d m β a) ∈ goodWords B a₀)).card : ℝ) ≤
      (2*binomialBall B a₀) * copies := by
  classical
  let src := (range (d*copies)).filter (fun a => leadingCell B (gridPoint d m β a) ∈ goodWords B a₀)
  let f (a : ℕ) := (leadingCell B (gridPoint d m β a), a/d)
  have hmap : Set.MapsTo f (src : Set ℕ)
      (↑(Finset.product (goodWords B a₀) (range copies)) : Set (ℕ×ℕ)) := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (show a ∈ src from ha)
    refine mem_product.mpr ⟨h₂,mem_range.mpr ?_⟩
    exact (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [mul_comm] using mem_range.mp h₁)
  have hinj : Set.InjOn f (src : Set ℕ) := by
    intro a _ b _ heq
    have he₁ : leadingCell B (gridPoint d m β a) = leadingCell B (gridPoint d m β b) := congrArg Prod.fst heq
    have he₂ : a/d=b/d := congrArg Prod.snd heq
    have hdist := leadingCell_dist (Int.fract_nonneg _) (Int.fract_nonneg _) he₁
    have hd' : (d:ℝ) ≤ (2:ℝ)^(B+1) := by exact_mod_cast hB
    have hle : 1/(2:ℝ)^(B+1) ≤ 1/(d:ℝ) := one_div_le_one_div_of_le (by exact_mod_cast hd) hd'
    have hr := grid_same_cell_modEq d m a b β hd hm (hdist.trans_le hle)
    exact (Nat.mod_add_div a d).symm.trans (by rw [show a%d=b%d from hr,he₂,Nat.mod_add_div])
  have hc := card_le_card_of_injOn f hmap hinj
  change src.card ≤ (goodWords B a₀ ×ˢ range copies).card at hc
  rw [card_product,card_range] at hc
  have hcR : (src.card:ℝ) ≤ (goodWords B a₀).card * (copies : ℝ) := by exact_mod_cast hc
  exact hcR.trans (mul_le_mul_of_nonneg_right (card_goodWords B a₀) (by positivity))

/-- Finite grid cylinder estimate, before dyadic blocks are pooled. -/
theorem count_grid_short_block (B d m copies : ℕ) (β : ℝ)
    (hd : 0<d) (hm : Nat.Coprime m d) (hB : d ≤ 2^(B+1)) :
    (((range (d*copies)).filter (fun a =>
      (transitionCount ((gridPoint d m β a)/2) B : ℝ) ≤ (4/175:ℝ)*B)).card : ℝ) ≤
      2*(2:ℝ)^(binaryEntropy (4/175)*B)*copies := by
  classical
  have h₁ (a : ℕ) :
      (transitionCount ((gridPoint d m β a)/2) B : ℝ) ≤ (4/175:ℝ)*B ↔
      leadingCell B (gridPoint d m β a) ∈ goodWords B (4/175) := by
    let y := gridPoint d m β a
    have hfr : Int.fract (2*(y/2)) = y := by
      rw [show 2*(y/2)=y by ring]
      exact Int.fract_fract _
    have hword := word_of_point_count (y/2) B
    rw [hfr] at hword
    have hh : leadingCell B y ∈ range (2^(B+1)) := mem_range.mpr
      (leadingCell_le (Int.fract_nonneg _) (Int.fract_lt_one _))
    change _ ↔ leadingCell B y ∈ goodWords B (4/175)
    change _ ↔ leadingCell B y ∈ (range (2^(B+1))).filter
      (fun i => ((bitChanges B (word B i)).card:ℝ) ≤ (4/175:ℝ)*B)
    rw [mem_filter]
    simp only [hh,true_and]
    change (transitionCount (y/2) B : ℝ) ≤ (4/175:ℝ)*B ↔
      ((bitChanges B (word B ⌊(2:ℝ)^(B+1)*y⌋₊)).card:ℝ) ≤ (4/175:ℝ)*B
    rw [hword]
  simp_rw [h₁]
  have h := binomialBall_entropy B (a := 4/175) (by norm_num) (by norm_num)
  exact (count_grid_in_good_cells B d m copies β (4/175) hd hm hB).trans (by gcongr)

lemma transitionCount_congr_fract {α β : ℝ} (he : Int.fract (2*α) = Int.fract (2*β)) (B : ℕ) :
    transitionCount α B = transitionCount β B := by
  rw [← word_of_point_count α B,← word_of_point_count β B,he]

lemma transitionCount_split (α : ℝ) (A B : ℕ) :
    transitionCount α (A+B) = transitionCount α A + transitionCount ((2:ℝ)^A*α) B := by
  classical
  unfold transitionCount
  simp_rw [Finset.card_filter]
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  unfold isTransition
  rw [show A+j+1 = (j+1)+A by omega,pow_add,mul_assoc]

lemma transitionCount_mono (α : ℝ) {A B : ℕ} (hab : A ≤ B) :
    transitionCount α A ≤ transitionCount α B := by
  classical
  unfold transitionCount
  exact card_le_card (filter_subset_filter _ (range_mono hab))

lemma transitionCount_blocks (α : ℝ) (A B J : ℕ) :
    (∑ j ∈ range J, transitionCount ((2:ℝ)^(A+j*B)*α) B) ≤ transitionCount α (A+J*B) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ,Nat.succ_mul,← Nat.add_assoc,transitionCount_split]
    exact Nat.add_le_add_right ih _

lemma adapted_grid (β : ℝ) (q d v A B : ℕ) (hq : 0<q) (he : q=d*2^v)
    (hd : 0<d) (hOdd : Odd d) (hA : v ≤ A+1) (hBd : d ≤ 2^(B+1)) :
    (((range q).filter (fun a : ℕ =>
      (transitionCount ((2:ℝ)^A*((a:ℝ)/q+β)) B : ℝ) ≤ (4/175:ℝ)*B)).card : ℝ) ≤
      2*(2:ℝ)^(binaryEntropy (4/175)*B)*(2:ℕ)^v := by
  classical
  have hcop : Nat.Coprime (2^(A+1-v)) d := by
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr hOdd
  let W := (2:ℝ)^(A+1)*β
  have hcount := count_grid_short_block B d (2^(A+1-v)) (2^v) W hd hcop hBd
  rw [← he] at hcount
  have hfun (a : ℕ) : transitionCount ((2:ℝ)^A*((a:ℝ)/q+β)) B =
      transitionCount (gridPoint d (2^(A+1-v)) W a / 2) B := by
    apply transitionCount_congr_fract
    have he₁ : 2*((2:ℝ)^A*((a:ℝ)/q+β)) = (2:ℝ)^(A+1)*((a:ℝ)/q+β) := by
      rw [pow_succ]; ring
    rw [he₁,show 2*(gridPoint d (2^(A+1-v)) W a/2)=gridPoint d (2^(A+1-v)) W a by ring]
    unfold gridPoint
    rw [Int.fract_fract]
    congr 1
    dsimp [W]
    push_cast
    rw [mul_add]
    congr 1
    have hp : (2:ℝ)^(A+1) = 2^(A+1-v)*2^v := by
      rw [← pow_add,show A+1-v+v=A+1 by omega]
    rw [hp,he]
    push_cast
    have h₁ : (2:ℝ)^v ≠ 0 := by positivity
    have h₂ : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp <;> ring
  simp_rw [hfun]
  norm_cast at hcount ⊢ <;> exact hcount

lemma many_good_blocks (α : ℝ) (L A B J : ℕ) (hL : 1400 ≤ L)
    (hB : 0<B) (h₁ : A+J*B ≤ L) (h₂ : L ≤ 2*J*B)
    (hH : 1-digitEta ≤ ‖lacunary α L‖) :
    (J:ℝ) ≤ 2*(((range J).filter (fun j =>
      (transitionCount ((2:ℝ)^(A+j*B)*α) B : ℝ) ≤ (4/175:ℝ)*B)).card : ℝ) := by
  classical
  let r (j : ℕ) := (transitionCount ((2:ℝ)^(A+j*B)*α) B : ℝ)
  let good := (range J).filter (fun j => r j ≤ (4/175:ℝ)*B)
  let bad := (range J).filter (fun j => ¬r j ≤ (4/175:ℝ)*B)
  have htotal : (∑ j ∈ range J,r j) ≤ (L:ℝ)/175 := by
    have hpart := (transitionCount_blocks α A B J).trans (transitionCount_mono α h₁)
    have hpart' : (∑ j ∈ range J,r j) ≤ (transitionCount α L:ℝ) := by
      dsimp [r]
      exact_mod_cast hpart
    have hall := transitionCount_le α L hL hH
    norm_num [digitEta] at hall
    linarith
  have hbad : (bad.card:ℝ)*((4/175:ℝ)*B) ≤ (L:ℝ)/175 := by
    calc
      _ = ∑ j ∈ bad, (4/175:ℝ)*B := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ j ∈ bad, r j := sum_le_sum (fun j hj => le_of_lt (not_le.mp (mem_filter.mp hj).2))
      _ ≤ ∑ j ∈ range J,r j := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by dsimp [r]; positivity)
      _ ≤ _ := htotal
  have hpart : good.card + bad.card = J := by
    have hs := Finset.card_filter_add_card_filter_not (s := range J) (p := fun j => r j ≤ (4/175:ℝ)*B)
    simpa [good,bad] using hs
  have hh₂ : (L:ℝ) ≤ 2*(J:ℝ)*B := by exact_mod_cast h₂
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hc : (bad.card:ℝ) ≤ (J:ℝ)/2 := by
    apply le_of_mul_le_mul_right (a := (B:ℝ)) _ hB'
    nlinarith only [hbad,hh₂]
  have he : (good.card:ℝ)+(bad.card:ℝ) = J := by exact_mod_cast hpart
  change (J:ℝ) ≤ 2*good.card
  linarith

/-- **Lemma 6.3(ii), finite scale:** a uniform grid bound at the paper's
entropy exponent, retaining the explicit block admissibility conditions. -/
theorem highGrid_card (β : ℝ) (L q d v A B J : ℕ)
    (hL : 1400 ≤ L) (hq : 0<q) (he : q=d*2^v) (hd : 1<d) (ho : Odd d)
    (hv : v ≤ A+1) (hB : 0<B) (hBd : 2^B ≤ d) (hdB : d ≤ 2^(B+1))
    (hJ : 0<J) (h₁ : A+J*B ≤ L) (h₂ : L ≤ 2*J*B) :
    (((range q).filter (fun a : ℕ => 1-digitEta ≤ ‖lacunary ((a:ℝ)/q+β) L‖)).card:ℝ) / q ≤
      4*(d:ℝ)^(-1+binaryEntropy (4/175)) := by
  classical
  let big := (range q).filter (fun a : ℕ => 1-digitEta ≤ ‖lacunary ((a:ℝ)/q+β) L‖)
  let good (j a : ℕ) := (transitionCount ((2:ℝ)^(A+j*B)*((a:ℝ)/q+β)) B : ℝ) ≤ (4/175:ℝ)*B
  have hterm (a : ℕ) (ha : a ∈ big) : (J:ℝ) ≤ 2*∑ j ∈ range J, (if good j a then (1:ℝ) else 0) := by
    have hh := many_good_blocks ((a:ℝ)/q+β) L A B J hL hB h₁ h₂ (mem_filter.mp ha).2
    change _ ≤ 2 * (((range J).filter (fun j => good j a)).card:ℝ) at hh
    rw [Finset.card_filter] at hh
    push_cast at hh
    simpa using hh
  have hsum := sum_le_sum hterm
  simp only [sum_const,nsmul_eq_mul,← mul_sum] at hsum
  rw [sum_comm] at hsum
  have hbound (j : ℕ) : (∑ a ∈ big,(if good j a then (1:ℝ) else 0)) ≤
      2*(2:ℝ)^(binaryEntropy (4/175)*B)*((2:ℕ)^v:ℝ) := by
    have hm : big ⊆ range q := filter_subset _ _
    refine (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => by split_ifs <;> norm_num)).trans ?_
    have hj := adapted_grid β q d v (A+j*B) B hq he (by omega) ho (by omega) hdB
    change (((range q).filter (good j)).card:ℝ) ≤ _ at hj
    rw [Finset.card_filter] at hj
    push_cast at hj
    simpa using hj
  have hcomb : (big.card:ℝ)*J ≤ 2*((J:ℝ)*(2*(2:ℝ)^(binaryEntropy (4/175)*B)*((2:ℕ)^v:ℝ))) := by
    refine hsum.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (fun j (_ : j∈range J) => hbound j)
  have hJ' : (0:ℝ)<J := by exact_mod_cast hJ
  have hc : (big.card:ℝ) ≤ 4*(2:ℝ)^(binaryEntropy (4/175)*B)*((2:ℕ)^v:ℝ) :=
    le_of_mul_le_mul_right (by nlinarith [hcomb]) hJ'
  have hp : (2:ℝ)^(binaryEntropy (4/175)*B) ≤ (d:ℝ)^binaryEntropy (4/175) := by
    rw [mul_comm,Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hBd)
      (binaryEntropy_nonneg (by norm_num) (by norm_num))
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hd' : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hh : (q:ℝ) = (d:ℝ)*((2:ℕ)^v:ℝ) := by exact_mod_cast he
  change (big.card:ℝ)/q ≤ _
  apply (div_le_iff₀ hq').2
  calc
    _ ≤ 4*(d:ℝ)^binaryEntropy (4/175)*((2:ℕ)^v:ℝ) := hc.trans (by gcongr)
    _ = _ := by
      rw [hh,Real.rpow_add hd',Real.rpow_neg_one]
      field_simp

end E8

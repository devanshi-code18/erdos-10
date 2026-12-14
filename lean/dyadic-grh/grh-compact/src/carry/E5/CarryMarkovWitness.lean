import E5.CarryMarkovInterface

/-!
# Order-four arithmetic certificate for the dyadic carry construction

The stationary input and pair-with-carry laws have a common integer denominator each.
When the two histories share a bit, the most recent shared bit fixes the carry.
Only complementary histories need stored carry-one numerators. All stationarity
and budget checks below are exact; the logarithms use rational series bounds.
-/

namespace E5.Carry.Markov

open Finset Real

private def piDen : ℕ := 383507827932750332965974707628532549335971837
private def carryScale : ℕ := 2918134023439309887381816484108428046922811507864996343260908179675453
private def jointDen : ℕ := 429194057355521293069170776175714903601639241286193357764017868640531917746233863872944748257258800207805031503849336379716829621484467125011779179768676094757
private def sourceOnesNum : ℕ := 35516559110182562685265650126817062360262205
private def carryOnesNum : ℕ := 4622999186010391940524844998229867282853662155236769471110624675039204874145811889396907127828395262262016825016939546250223797372746393096385939871362949925
private def weightedEntropyNum : ℕ := 1705311554421531282356667282053372137130188596425667720274114

private def alphaNum (i : ℕ) : ℕ :=
  match i with
  | 0 => 90148
  | 1 => 110968
  | 2 => 92164
  | 3 => 134919
  | 4 => 90404
  | 5 => 113411
  | 6 => 93762
  | 7 => 161459
  | 8 => 90189
  | 9 => 111313
  | 10 => 92356
  | 11 => 137859
  | 12 => 90590
  | 13 => 115498
  | 14 => 95455
  | _ => 195904

private def piNum (i : ℕ) : ℕ :=
  match i with
  | 0 => 262033376847099170444554768974112659501621568
  | 1 => 25963397734268211768417532117635759546490624
  | 2 => 25376107176106962106802724193130401650918240
  | 3 => 3168419528895631127646097658151115141692320
  | 4 => 25374749848405672459295902482985807111046400
  | 5 => 2576602924077657924170959370274640899329280
  | 6 => 3025614384418505250748468970442868111472000
  | 7 => 473000379295959199072603734982235013139200
  | 8 => 25963397734268211768417532117635759546490624
  | 9 => 2581128970734381466031289733645757246119936
  | 10 => 2575245596376368276664137660130046359457440
  | 11 => 330195234818833322174975047273987982918880
  | 12 => 3169776856596920775152919368295709681564160
  | 13 => 328837907117543674668153337129393443047040
  | 14 => 473000379295959199072603734982235013139200
  | _ => 94976430974344203084039127724173087524925

private def carryMixedNum (i : ℕ) : ℕ :=
  match min i (15-i) with
  | 0 => 1646521693851386335200678296224728561030848624811350543530380756740342699544999107149218891912885194486460768648880491423589724509753673522129975576968000
  | 1 => 677486552911266558513146980207417665613552698058286501795042391839724707598977162589214089882890978148877619633369928887413065102057868369986815321702400
  | 2 => 384688335197785962159665186469272336423550513632424012864226841187416522522573477989602314096426249002179728876469329638199427850515776367005679290265600
  | 3 => 456955582370198217727171591033753576646003010219929581579336141626298070474019725645544576009697140439736672078084559009412517664050379594741731385753600
  | 4 => 325542002518127250180256326527676486804862135456387331921895972417176684220903084682691448535145294904569984131790018565408381024686754814257208934400000
  | 5 => 254028877290275997782438636449741249923781006200010931799762355837268403338107140288766301040010044801671986393415203670778392084113993881277334799974400
  | 6 => 299724756694523533734120271298280291425912805962069935512406461773724466624808563551387162977750897300754528401128634771774676162952885505999772057600000
  | _ => 479801127329568769837335306123008330555256378882011386668128624892712689037221808394885943794754673389981680374147928031941168945879835827813253277286400

private def logShift (i : ℕ) : ℕ :=
  match i with
  | 0 => 3
  | 1 => 3
  | 2 => 3
  | 3 => 2
  | 4 => 3
  | 5 => 3
  | 6 => 3
  | 7 => 2
  | 8 => 3
  | 9 => 3
  | 10 => 3
  | 11 => 2
  | 12 => 3
  | 13 => 3
  | 14 => 3
  | _ => 2

private def logInputNum (i : ℕ) : ℕ :=
  match i with
  | 0 => 32686097314588194
  | 1 => 11907186584131214
  | 2 => 30474413851881554
  | 3 => 61678631949584939
  | 4 => 32402522309546416
  | 5 => 9729534894934785
  | 6 => 28755408064308194
  | 7 => 43720967739901104
  | 8 => 32640626888988992
  | 9 => 11596768440400261
  | 10 => 30266306254554402
  | 11 => 59522949416672301
  | 12 => 32196990562110469
  | 13 => 7906052350769286
  | 14 => 26965880505567854
  | _ => 24383617453929912

private def logComplNum (i : ℕ) : ℕ :=
  match i with
  | 0 => 9447333006076869
  | 1 => 11762204861549252
  | 2 => 9669153343409958
  | 3 => 14493213481586329
  | 4 => 9475473409285903
  | 5 => 12037376369604153
  | 6 => 9845331428023070
  | 7 => 17609180207469048
  | 8 => 9451839334996778
  | 9 => 11801018645317240
  | 10 => 9690304774515320
  | 11 => 14833644860921561
  | 12 => 9495924139041413
  | 13 => 12273050422035379
  | 14 => 10032322414055821
  | _ => 21803661394606508

private def entropyNum (i : ℕ) : ℕ :=
  match i with
  | 0 => 4369636289428222
  | 1 => 5028288518016889
  | 2 => 4436520159082041
  | 3 => 5707758605423938
  | 4 => 4378168807806747
  | 5 => 5101195997061072
  | 6 => 4489037637223995
  | 7 => 6377885487489246
  | 8 => 4371003600055737
  | 9 => 5038637039098169
  | 10 => 4442853283290650
  | 11 => 5786041443353608
  | 12 => 4384361002209494
  | 13 => 5162800311469953
  | 14 => 4544204365419320
  | _ => 7136600644984842

private def bitDen : ℕ := 1000000
private def entropyDen : ℕ := 10^16
private def logDen : ℕ := 10^17

private def bitNum (s b : ℕ) : ℕ := if b = 0 then bitDen - alphaNum s else alphaNum s
private def pairNum (i j : ℕ) : ℕ := piNum i * piNum j * carryScale

-- The smaller index of a shared bit is the most recent one.
private def carryOneNum (i j : ℕ) : ℕ :=
  if i % 2 = j % 2 then i % 2 * pairNum i j else
  if (i / 2) % 2 = (j / 2) % 2 then (i / 2) % 2 * pairNum i j else
  if (i / 4) % 2 = (j / 4) % 2 then (i / 4) % 2 * pairNum i j else
  if (i / 8) % 2 = (j / 8) % 2 then (i / 8) % 2 * pairNum i j else
  carryMixedNum i

private def jointNum (i j c : ℕ) : ℕ :=
  if c = 0 then pairNum i j - carryOneNum i j else carryOneNum i j

-- Computations have integer operands and use only kernel reduction.
private theorem alpha_num_bounds : ∀ s : Fin 16, 0 < alphaNum s ∧ alphaNum s < bitDen := by decide
private theorem pi_num_pos : ∀ s : Fin 16, 0 < piNum s := by decide
private theorem pi_sum_num : ∑ s ∈ range 16, piNum s = piDen := by decide
private theorem pair_den_eq : jointDen = piDen * piDen * carryScale := by decide

private theorem pi_step_num : ∀ t : Fin 16,
    (∑ k ∈ range 2, piNum (predecessor 4 t k) * bitNum (predecessor 4 t k) (t.val % 2)) =
      piNum t * bitDen := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem carry_one_le_pair : ∀ i j : Fin 16, carryOneNum i j ≤ pairNum i j := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem joint_step_num : ∀ (i j : Fin 16) (c : Fin 2),
    (∑ k ∈ range 2, ∑ l ∈ range 2, ∑ b ∈ range 2,
      if incomingCarry i j b = c.val then
        jointNum (predecessor 4 i k) (predecessor 4 j l) b *
          bitNum (predecessor 4 i k) (i.val % 2) * bitNum (predecessor 4 j l) (j.val % 2)
      else 0) = jointNum i j c * bitDen * bitDen := by decide

private theorem input_num_sum : ∑ s ∈ range 16, piNum s * (s % 2) = sourceOnesNum := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem carry_num_sum : ∑ i ∈ range 16, ∑ j ∈ range 16, jointNum i j 1 =
    carryOnesNum := by decide

private theorem entropy_num_sum : ∑ s ∈ range 16, piNum s * entropyNum s =
    weightedEntropyNum := by decide

private noncomputable def prob (s : ℕ) : ℝ := alphaNum s / (bitDen : ℝ)
private noncomputable def mass (s : ℕ) : ℝ := piNum s / (piDen : ℝ)
private noncomputable def joint (i j c : ℕ) : ℝ := jointNum i j c / (jointDen : ℝ)

private theorem bit_den_pos : (0 : ℝ) < bitDen := by norm_num [bitDen]
private theorem pi_den_pos : (0 : ℝ) < piDen := by norm_num [piDen]
private theorem joint_den_pos : (0 : ℝ) < jointDen := by norm_num [jointDen]

private theorem prob_bounds {s : ℕ} (hs : s < 16) : 0 < prob s ∧ prob s < 1 := by
  have h := alpha_num_bounds ⟨s, hs⟩
  exact ⟨div_pos (by exact_mod_cast h.1) bit_den_pos,
    (div_lt_one bit_den_pos).mpr (by exact_mod_cast h.2)⟩

private theorem mass_pos {s : ℕ} (hs : s < 16) : 0 < mass s :=
  div_pos (by exact_mod_cast pi_num_pos ⟨s, hs⟩) pi_den_pos

private theorem predecessor_lt {s k : ℕ} (hs : s < 16) (hk : k < 2) :
    predecessor 4 s k < 16 := by
  simp only [predecessor, Nat.reduceSubDiff, Nat.reducePow]
  omega

private theorem emit_prob {s : ℕ} (b : ℕ) (hs : s < 16) :
    emit prob s b = bitNum s b / (bitDen : ℝ) := by
  have h := (alpha_num_bounds ⟨s, hs⟩).2.le
  unfold emit bitNum prob
  split
  · push_cast [Nat.cast_sub h]
    rw [sub_div, div_self bit_den_pos.ne']
  · rfl

private theorem state_total : ∑ s ∈ range 16, mass s = 1 := by
  simp only [mass, ← sum_div, ← Nat.cast_sum, pi_sum_num, div_self pi_den_pos.ne']

private theorem state_step {t : ℕ} (ht : t < 16) :
    (∑ k ∈ range 2, mass (predecessor 4 t k) * emit prob (predecessor 4 t k) (t%2)) = mass t := by
  calc
    _ = (↑(∑ k ∈ range 2, piNum (predecessor 4 t k) *
        bitNum (predecessor 4 t k) (t%2)) : ℝ) / ((piDen : ℝ) * bitDen) := by
      push_cast
      rw [sum_div]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [mass, emit_prob _ (predecessor_lt ht (mem_range.mp hk)), div_mul_div_comm]
    _ = _ := by
      rw [pi_step_num ⟨t, ht⟩]
      push_cast
      rw [mul_div_mul_right _ _ bit_den_pos.ne']
      rfl

private theorem joint_marginal {i j : ℕ} (hi : i < 16) (hj : j < 16) :
    joint i j 0 + joint i j 1 = mass i * mass j := by
  have h := Nat.sub_add_cancel (carry_one_le_pair ⟨i, hi⟩ ⟨j, hj⟩)
  unfold joint mass
  rw [← add_div, ← Nat.cast_add]
  change (↑(pairNum i j - carryOneNum i j + carryOneNum i j) : ℝ) / jointDen = _
  rw [h, pair_den_eq]
  simp only [pairNum, Nat.cast_mul, div_mul_div_comm]
  rw [mul_div_mul_right _ _ (by norm_num [carryScale])]

private theorem joint_step {i j c : ℕ} (hi : i < 16) (hj : j < 16) (hc : c < 2) :
    (∑ k ∈ range 2, ∑ l ∈ range 2, ∑ b ∈ range 2,
      if incomingCarry i j b=c then
        joint (predecessor 4 i k) (predecessor 4 j l) b *
          emit prob (predecessor 4 i k) (i%2) * emit prob (predecessor 4 j l) (j%2)
      else 0) = joint i j c := by
  calc
    _ = (↑(∑ k ∈ range 2, ∑ l ∈ range 2, ∑ b ∈ range 2,
      if incomingCarry i j b = c then jointNum (predecessor 4 i k) (predecessor 4 j l) b *
        bitNum (predecessor 4 i k) (i%2) * bitNum (predecessor 4 j l) (j%2) else 0) : ℝ) /
          ((jointDen : ℝ) * bitDen * bitDen) := by
      push_cast
      simp only [sum_div]
      refine sum_congr rfl fun k hk ↦ sum_congr rfl fun l hl ↦ sum_congr rfl fun b _ ↦ ?_
      split <;> simp_all [joint, emit_prob _ (predecessor_lt hi (mem_range.mp hk)),
        emit_prob _ (predecessor_lt hj (mem_range.mp hl)), div_mul_div_comm]
    _ = _ := by
      rw [joint_step_num ⟨i, hi⟩ ⟨j, hj⟩ ⟨c, hc⟩]
      push_cast
      rw [mul_div_mul_right _ _ bit_den_pos.ne', mul_div_mul_right _ _ bit_den_pos.ne']
      rfl

/-- The checked 16-state source with its stationary input and joint laws. -/
noncomputable def source4 : BinarySource 4 where
  probOne := prob
  stateMass := mass
  jointMass := joint
  depth_pos := by decide
  prob_open := fun _ hs ↦ prob_bounds (mem_range.mp hs)
  state_nonneg := fun _ hs ↦ (mass_pos (mem_range.mp hs)).le
  state_total := state_total
  state_step := fun _ ht ↦ state_step (mem_range.mp ht)
  joint_nonneg := fun _ _ _ _ _ _ ↦ by unfold joint; positivity
  joint_marginal := fun _ hi _ hj ↦ joint_marginal (mem_range.mp hi) (mem_range.mp hj)
  joint_step := fun _ hi _ hj _ hc ↦ joint_step (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hc)

/-- Exact upper bound for the stationary output bit density. -/
theorem source4_output_upper : source4.outputRate < (174448124667 / 10^12 : ℝ) := by
  have hu : source4.inputRate = sourceOnesNum / (piDen : ℝ) := by
    change (∑ s ∈ range 16, piNum s / (piDen : ℝ) * (s%2 : ℕ)) = _
    simp only [div_mul_eq_mul_div, ← sum_div, ← Nat.cast_mul, ← Nat.cast_sum, input_num_sum]
  have hv : source4.carryRate = carryOnesNum / (jointDen : ℝ) := by
    change (∑ i ∈ range 16, ∑ j ∈ range 16, jointNum i j 1 / (jointDen : ℝ)) = _
    simp only [← sum_div, ← Nat.cast_sum, carry_num_sum]
  rw [BinarySource.outputRate, hu, hv]
  norm_num [sourceOnesNum, carryOnesNum, piDen, jointDen]

-- The logarithm tables are lower bounds scaled by `logDen`. Range reduction
-- puts every logarithm argument in [1, 2], so eighteen terms suffice.
private noncomputable def logPartial (z : ℝ) : ℝ :=
  2 * ∑ i ∈ range 18, z^(2*i+1) / (2*i+1)

private theorem log_lower_of_partial {x lo : ℝ} (hx : 1 ≤ x)
    (hlo : lo ≤ logPartial ((x-1)/(x+1))) : lo ≤ log x := by
  let z : ℝ := (x-1)/(x+1)
  have hx₁ : 0 < x+1 := by linarith
  have hz₀ : 0 ≤ z := div_nonneg (sub_nonneg.mpr hx) hx₁.le
  have hz₁ : z < 1 := (div_lt_one hx₁).mpr (by linarith)
  have harg : (1+z)/(1-z) = x := by
    apply (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hz₁))).2
    dsimp [z]
    field_simp
    ring
  have h := sum_range_le_log_div hz₀ hz₁ 18
  rw [harg] at h
  unfold logPartial at hlo
  linarith only [h, hlo]

private theorem log_two_upper : Real.log 2 ≤ (69314718055994532 : ℝ) / logDen := by
  have h := log_div_le_sum_range_add (x := (1/3 : ℝ)) (by norm_num) (by norm_num) 18
  rw [show (1+1/3)/(1-1/3) = (2:ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  norm_num [logDen]
  linarith only [h]

private noncomputable def inputRatio (s : ℕ) : ℝ := (prob s)⁻¹ / (2 : ℝ)^logShift s
private noncomputable def complementRatio (s : ℕ) : ℝ := (1-prob s)⁻¹

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem log_input_lower (s : Fin 16) :
    (logInputNum s : ℝ) / logDen ≤ Real.log (inputRatio s) := by
  apply log_lower_of_partial
  · fin_cases s <;> norm_num [inputRatio, prob, alphaNum, bitDen, logShift]
  · fin_cases s <;> norm_num [logPartial, Finset.sum_range_succ, inputRatio, prob,
      alphaNum, bitDen, logShift, logInputNum, logDen]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem log_complement_lower (s : Fin 16) :
    (logComplNum s : ℝ) / logDen ≤ Real.log (complementRatio s) := by
  apply log_lower_of_partial
  · fin_cases s <;> norm_num [complementRatio, prob, alphaNum, bitDen]
  · fin_cases s <;> norm_num [logPartial, Finset.sum_range_succ, complementRatio, prob,
      alphaNum, bitDen, logComplNum, logDen]

set_option maxHeartbeats 4000000 in
private theorem entropy_lower_by_state (s : Fin 16) :
    ((entropyNum s : ℝ) / entropyDen) * Real.log 2 < Real.binEntropy (prob s) := by
  have h₁ := log_input_lower s
  have h₂ := log_complement_lower s
  have hpos : prob s ≠ 0 := (prob_bounds s.isLt).1.ne'
  have h₁' : -Real.log (prob s) = Real.log (inputRatio s) + logShift s * Real.log 2 := by
    rw [inputRatio, log_div (inv_ne_zero hpos) (pow_ne_zero _ (by norm_num)), log_inv, log_pow]
    ring
  rw [complementRatio, log_inv] at h₂
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  have h₂' := log_two_upper
  fin_cases s <;>
    norm_num [prob, bitDen, alphaNum, logShift, entropyNum, entropyDen, logInputNum,
      logComplNum, logDen] at h₁ h₂ h₁' h₂' ⊢ <;>
    linarith only [h₁, h₂, h₁', h₂']

/-- The exact lower bound for stationary Shannon entropy, in nats. -/
theorem source4_entropy_lower :
    (444661472391 / 10^12 : ℝ) * Real.log 2 < source4.entropy := by
  have hlo : (444661472391 / 10^12 : ℝ) <
      (weightedEntropyNum : ℝ) / ((piDen : ℝ) * entropyDen) := by
    norm_num [weightedEntropyNum, piDen, entropyDen]
  calc
    _ < ((weightedEntropyNum : ℝ) / ((piDen : ℝ) * entropyDen)) * Real.log 2 :=
      mul_lt_mul_of_pos_right hlo (log_pos (by norm_num))
    _ = ∑ s ∈ range 16, mass s * (((entropyNum s : ℝ) / entropyDen) * Real.log 2) := by
      rw [← entropy_num_sum]
      push_cast
      rw [sum_div, sum_mul]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [← div_mul_div_comm, mass, ← mul_assoc]
    _ < _ := by
      change _ < ∑ s ∈ range 16, mass s * Real.binEntropy (prob s)
      apply sum_lt_sum_of_nonempty (by simp)
      intro s hs
      exact mul_lt_mul_of_pos_left (entropy_lower_by_state ⟨s, mem_range.mp hs⟩)
        (mass_pos (mem_range.mp hs))

end E5.Carry.Markov

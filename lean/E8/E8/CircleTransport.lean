import E8.ParityArc
import E8.EnergyBands
import E8.CircleReduction

/-! # Transport between one real period and circle L² -/
namespace E8.Assembly
open Set MeasureTheory Filter Finset ShiftKernel

noncomputable abbrev PeriodL2 (a : ℝ) (f : ℝ → ℂ) :=
  MemLp f 2 (volume.restrict (Set.Ioc a (a+1)))

noncomputable def periodToCircle {a : ℝ} {f : ℝ → ℂ} (h : PeriodL2 a f) : CircleL2 :=
  h.memLp_liftIoc.haarAddCircle.toLp _

lemma periodLift_norm_sq {a : ℝ} {f : ℝ → ℂ} (h : PeriodL2 a f) :
    ‖periodToCircle h‖^2 = ∫ x in Set.Ioc a (a+1), ‖f x‖^2 := by
  rw [circle_norm_sq_eq_integral]
  have hcoe := (h.memLp_liftIoc.haarAddCircle).coeFn_toLp
  trans ∫ t : UnitAddCircle, ‖AddCircle.liftIoc 1 a f t‖ ^ 2 ∂AddCircle.haarAddCircle
  · apply integral_congr_ae
    filter_upwards [hcoe] with x hx
    simp [periodToCircle,hx]
  rw [AddCircle.integral_haarAddCircle,inv_one,one_smul]
  have he (x : UnitAddCircle) : ‖AddCircle.liftIoc 1 a f x‖^2 =
      AddCircle.liftIoc 1 a (fun y => ‖f y‖^2) x := rfl
  simp_rw [he]
  rw [AddCircle.integral_liftIoc_eq_intervalIntegral,intervalIntegral.integral_of_le (by linarith)]

lemma fourier_on_real (n : ℤ) (x : ℝ) :
    fourier (T:=1) n (x:UnitAddCircle) = Romanoff.phase n x := by
  rw [fourier_coe_apply,Romanoff.phase_eq_circleExp,circleExp]
  push_cast
  ring_nf

lemma periodLift_coeff {a : ℝ} {f : ℝ → ℂ} (h : PeriodL2 a f) (n : ℤ) :
    fourierCoeff (⇑(periodToCircle h)) n = ∫ x in Set.Ioc a (a+1), Romanoff.phase (-n) x * f x := by
  unfold periodToCircle
  rw [fourierCoeff_congr_ae (h.memLp_liftIoc.haarAddCircle.coeFn_toLp),
    fourierCoeff_eq_intervalIntegral _ _ a]
  simp only [div_one,one_smul,smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by linarith)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Set.Ioc a (a+1)))] with x hx
  rw [AddCircle.liftIoc_coe_apply hx,fourier_on_real]

lemma periodLift_full {a : ℝ} {f : ℝ → ℂ} (h : PeriodL2 a f) (p : CirclePoly)
    (heq : ∀ x ∈ Set.Ioc a (a+1), p (x:UnitAddCircle) = f x) :
    periodToCircle h = ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ p := by
  apply Lp.ext
  filter_upwards [(h.memLp_liftIoc.haarAddCircle).coeFn_toLp,
    ContinuousMap.coeFn_toLp (𝕜:=ℂ) (p:=2) AddCircle.haarAddCircle p] with t h₁ h₂
  rw [show periodToCircle h t = AddCircle.liftIoc 1 a f t from h₁,h₂]
  let x := AddCircle.equivIoc 1 a t
  have hx := x.property
  have he : ((x:ℝ):UnitAddCircle)=t := (AddCircle.equivIoc 1 a).symm_apply_apply t
  rw [← he,AddCircle.liftIoc_coe_apply hx]
  exact (heq _ hx).symm

/-- Piece decomposition can be verified on any real fundamental period. -/
lemma periodLift_decompose {a : ℝ} {f z a₀ a₁ a₂ a₃ : ℝ → ℂ}
    (hf : PeriodL2 a f) (hz : PeriodL2 a z)
    (h₀ : PeriodL2 a a₀) (h₁ : PeriodL2 a a₁) (h₂ : PeriodL2 a a₂) (h₃ : PeriodL2 a a₃)
    (H : ∀ x ∈ Set.Ioc a (a+1), f x-z x = a₀ x+a₁ x+a₂ x+a₃ x) :
    periodToCircle hf - periodToCircle hz = periodToCircle h₀ + periodToCircle h₁ +
      periodToCircle h₂ + periodToCircle h₃ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (periodToCircle hf) (periodToCircle hz),
    Lp.coeFn_add (periodToCircle h₀) (periodToCircle h₁),
    Lp.coeFn_add (periodToCircle h₀ + periodToCircle h₁) (periodToCircle h₂),
    Lp.coeFn_add (periodToCircle h₀ + periodToCircle h₁ + periodToCircle h₂) (periodToCircle h₃),
    (hf.memLp_liftIoc.haarAddCircle).coeFn_toLp,(hz.memLp_liftIoc.haarAddCircle).coeFn_toLp,
    (h₀.memLp_liftIoc.haarAddCircle).coeFn_toLp,(h₁.memLp_liftIoc.haarAddCircle).coeFn_toLp,
    (h₂.memLp_liftIoc.haarAddCircle).coeFn_toLp,(h₃.memLp_liftIoc.haarAddCircle).coeFn_toLp]
    with t hfz h01 h012 h0123 sf sz s0 s1 s2 s3
  dsimp only [Pi.add_apply,Pi.sub_apply] at hfz h01 h012 h0123
  rw [hfz,h0123,h012,h01]
  change (hf.memLp_liftIoc.haarAddCircle.toLp _) t - (hz.memLp_liftIoc.haarAddCircle.toLp _) t = _
  dsimp only [periodToCircle]
  rw [sf,sz,s0,s1,s2,s3]
  let x := AddCircle.equivIoc 1 a t
  have hx := x.property
  have he : ((x:ℝ):UnitAddCircle)=t := (AddCircle.equivIoc 1 a).symm_apply_apply t
  simp_rw [← he,AddCircle.liftIoc_coe_apply hx]
  exact H _ hx

lemma poly_apply_real (s : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) :
    poly s (fun m => (c m:ℂ)) (x:UnitAddCircle) = Romanoff.polynomial s c x := by
  simp only [poly,Romanoff.polynomial,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,fourier_on_real]

lemma primePoly_apply_real (Y : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    primePoly Y w (x:UnitAddCircle) = Romanoff.primeSum w Y x := by
  rw [primePoly,poly_apply_real]
  unfold Romanoff.primeSum Romanoff.primes
  have hs : (Finset.range (⌊3*Y⌋₊+1)).filter Nat.Prime = (Finset.Ioc 0 ⌊3*Y⌋₊).filter Nat.Prime := by
    ext p
    simp only [mem_filter,Finset.mem_range,Finset.mem_Ioc]
    exact ⟨fun ⟨h,hp⟩ => ⟨⟨hp.pos,by omega⟩,hp⟩,fun ⟨⟨_,h⟩,hp⟩ => ⟨by omega,hp⟩⟩
  rw [hs]

lemma oddPoly_apply_real (Y : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    oddPoly Y w (x:UnitAddCircle) = Romanoff.modelSum w Y x := by
  rw [oddPoly]
  simp_rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul]
  rw [poly_apply_real]
  unfold Romanoff.modelSum
  congr 1
  ext p
  simp only [mem_filter,Finset.mem_range,Finset.mem_Ioc]
  exact ⟨fun ⟨h,hp⟩ => ⟨⟨by obtain ⟨k,hk⟩ := hp; omega,by omega⟩,hp⟩,
    fun ⟨⟨_,h⟩,hp⟩ => ⟨by omega,hp⟩⟩

lemma sum_shiftSum_map (N : ℕ) (m : ℕ → ℕ) (x : UnitAddCircle) :
    shiftSum ((List.range N).map m) x = ∑ j ∈ range N, fourier (m j : ℤ) x := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hh : (List.range (N+1)).map m = (List.range N).map m ++ [m N] := by simp [List.range_succ]
    rw [hh,sum_range_succ,← ih]
    simp [shiftSum,List.map_append,List.sum_append]

lemma longAtoms_apply_real (L : ℕ) (x : ℝ) :
    shiftAverage (longAtoms L) (x:UnitAddCircle) = lacunary x L := by
  rw [shiftAverage,ContinuousMap.smul_apply,smul_eq_mul,longAtoms,sum_shiftSum_map,← div_eq_inv_mul]
  simp only [List.length_map,List.length_range,lacunary,fourier_on_real,Romanoff.phase_eq_circleExp,circleExp_eq,phase]
  apply congrArg (fun z : ℂ => z/(L:ℂ))
  apply sum_congr rfl
  intro j _
  push_cast
  rfl

lemma binaryAtoms_apply_real (d b : ℕ) (x : ℝ) :
    shiftAverage (binaryAtoms d b) (x:UnitAddCircle) = ParityArc.W (2^d) (2^b) x := by
  rw [shiftAverage,ContinuousMap.smul_apply,smul_eq_mul,← div_eq_inv_mul,binaryAtoms,sum_shiftSum_map,
    ParityArc.W_eq_sum]
  simp only [List.length_map,List.length_range,fourier_on_real,Romanoff.phase_eq_circleExp]
  congr 1
  apply sum_congr rfl
  intro n _
  push_cast
  rfl

lemma W_two_eq_Q₀ (H : ℕ) (x : ℝ) : ParityArc.W 2 H x = LowBlock.Q₀ H x := by
  rw [ParityArc.W_eq_sum,LowBlock.Q₀,E5.VN]
  simp only [circleExp_eq,Nat.cast_ofNat]
  congr 1
  apply sum_congr rfl
  intro n _
  congr 1
  ring

/-- The same polynomial is used for the prime-counting coefficient and the real arc estimates. -/
theorem paperPolynomial_apply_real (Y : ℝ) (w : ℝ → ℝ) (L h b₀ b₁ d : ℕ) (x : ℝ) :
    ((primePoly Y w - oddPoly Y w) * paperKernel L h b₀ b₁ d) (x:UnitAddCircle) =
      (Romanoff.primeSum w Y x-Romanoff.modelSum w Y x)*(lacunary x L)^h*
        LowBlock.Q₀ (2^b₀) x*ParityArc.W (2^d) (2^b₁) x := by
  simp [paperKernel,primePoly_apply_real,oddPoly_apply_real,longAtoms_apply_real,
    binaryAtoms_apply_real, W_two_eq_Q₀,ContinuousMap.mul_apply,ContinuousMap.sub_apply,mul_assoc]

end E8.Assembly

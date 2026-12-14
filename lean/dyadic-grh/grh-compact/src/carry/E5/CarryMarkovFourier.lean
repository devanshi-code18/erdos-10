import E5.CarryMarkovInterface
import E5.CarryFourier

/-! # Exact character norm for the self-convolution of a weighted word law -/

namespace E5.Carry.Markov

open Finset DirichletCharacter
open scoped ComplexConjugate

noncomputable section

def oneCoeff (n r : ℕ) (μ : WordLaw r) (χ : DirichletCharacter ℂ (modulus r)) : ℂ :=
  ∑ s ∈ range (base r), (μ.mass s:ℂ)*χ (residue n r s)

def oneCoeffInv (n r : ℕ) (μ : WordLaw r) (χ : DirichletCharacter ℂ (modulus r)) : ℂ :=
  ∑ s ∈ range (base r), (μ.mass s:ℂ)*χ ((residue n r s)⁻¹)

def pairedCoeff (n r : ℕ) (μ : WordLaw r) (χ : DirichletCharacter ℂ (modulus r)) : ℂ :=
  ∑ s ∈ range (base r), ∑ t ∈ range (base r),
    (μ.mass s:ℂ)*(μ.mass t:ℂ)*χ (residue n r ((s+t)%base r))

def pairedCoeffInv (n r : ℕ) (μ : WordLaw r) (χ : DirichletCharacter ℂ (modulus r)) : ℂ :=
  ∑ s ∈ range (base r), ∑ t ∈ range (base r),
    (μ.mass s:ℂ)*(μ.mass t:ℂ)*χ ((residue n r ((s+t)%base r))⁻¹)

lemma conj_chi_residue_inv (n r t : ℕ) (hn : Odd n) (χ : DirichletCharacter ℂ (modulus r)) :
    conj (χ ((residue n r t)⁻¹)) = χ (residue n r t) :=
  E5.Cyl.conj_chi_inv χ (residue_isUnit n r t hn).unit

lemma conj_oneCoeffInv (n r : ℕ) (hn : Odd n) (μ : WordLaw r)
    (χ : DirichletCharacter ℂ (modulus r)) : conj (oneCoeffInv n r μ χ) = oneCoeff n r μ χ := by
  simp only [oneCoeffInv,oneCoeff,map_sum,map_mul,Complex.conj_ofReal,conj_chi_residue_inv n r _ hn χ]

lemma conj_pairedCoeffInv (n r : ℕ) (hn : Odd n) (μ : WordLaw r)
    (χ : DirichletCharacter ℂ (modulus r)) : conj (pairedCoeffInv n r μ χ) = pairedCoeff n r μ χ := by
  simp only [pairedCoeffInv,pairedCoeff,map_sum,map_mul,Complex.conj_ofReal,conj_chi_residue_inv n r _ hn χ]

lemma pairedCoeff_mul (n r : ℕ) (μ : WordLaw r) (χ : DirichletCharacter ℂ (modulus r)) :
    χ (n:ZMod (modulus r))*pairedCoeff n r μ χ = oneCoeff n r μ χ ^ 2 := by
  unfold pairedCoeff oneCoeff
  rw [pow_two,Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  have h := congrArg (fun x : ZMod (modulus r) => χ x) (residue_mul n r s t)
  simp only [map_mul] at h
  calc
    _ = (μ.mass s:ℂ)*(μ.mass t:ℂ)*(χ (n:ZMod (modulus r))*χ (residue n r ((s+t)%base r))) := by ring
    _ = _ := by rw [← h]; ring

lemma pairedCoeffInv_norm (n r : ℕ) (hn : Odd n) (μ : WordLaw r)
    (χ : DirichletCharacter ℂ (modulus r)) :
    ‖pairedCoeffInv n r μ χ‖ = ‖oneCoeffInv n r μ χ‖^2 := by
  have hn' : ‖χ (n:ZMod (modulus r))‖=1 := χ.unit_norm_eq_one (nat_isUnit n r hn).unit
  have h := congrArg (fun x : ℂ => ‖x‖) (pairedCoeff_mul n r μ χ)
  simp only [norm_mul,hn',one_mul,norm_pow] at h
  rw [← conj_pairedCoeffInv n r hn μ χ,← conj_oneCoeffInv n r hn μ χ,Complex.norm_conj,Complex.norm_conj] at h
  exact h

/-- Weighted Parseval on the translated square-zero dyadic coset. -/
theorem sum_pairedCoeffInv_norm (n r : ℕ) (hn : Odd n) (μ : WordLaw r) :
    (∑ χ : DirichletCharacter ℂ (modulus r), ‖pairedCoeffInv n r μ χ‖) =
      ((modulus r).totient:ℝ)*collision μ := by
  classical
  let S := range (base r)
  let q := modulus r
  let f (s t : ℕ) (χ : DirichletCharacter ℂ q) :=
    χ ((residue n r s)⁻¹)*χ (residue n r t)
  let g (s t : ℕ) : ℂ := (μ.mass s:ℂ)*(μ.mass t:ℂ)
  have key (χ : DirichletCharacter ℂ q) : (((‖oneCoeffInv n r μ χ‖:ℝ):ℂ))^2 =
      ∑ s ∈ S, ∑ t ∈ S, g s t*f s t χ := by
    rw [← Complex.mul_conj',conj_oneCoeffInv n r hn μ χ]
    unfold oneCoeffInv oneCoeff
    rw [Finset.sum_mul_sum]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by dsimp only [f,g]; ring
  have hDiag (s : ℕ) (hs : s∈S) : (∑ t ∈ S, if residue n r s=residue n r t then
      g s t*(q.totient:ℂ) else 0) = g s s*(q.totient:ℂ) := by
    rw [sum_eq_single s]
    · simp
    · intro t ht hts
      have hne : residue n r s ≠ residue n r t := fun he => hts (residue_inj n r (mem_range.mp hs) (mem_range.mp ht) he).symm
      rw [ite_eq_right hne]
    · exact fun h => (h hs).elim
  have hC : ((∑ χ : DirichletCharacter ℂ q, ‖oneCoeffInv n r μ χ‖^2:ℝ):ℂ) =
      ((q.totient:ℝ)*collision μ:ℝ) := by
    calc
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ s ∈ S, ∑ t ∈ S, g s t*f s t χ := by
        simp only [Complex.ofReal_sum,Complex.ofReal_pow,key]
      _ = ∑ s ∈ S, ∑ t ∈ S, g s t*(∑ χ : DirichletCharacter ℂ q, f s t χ) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (univ : Finset (DirichletCharacter ℂ q))),← Finset.mul_sum]
      _ = ∑ s ∈ S, ∑ t ∈ S, if residue n r s=residue n r t then g s t*(q.totient:ℂ) else 0 := by
        refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
        dsimp only [f]
        rw [sum_char_inv_mul_char_eq ℂ (residue_isUnit n r s hn)]
        split_ifs <;> simp [q]
      _ = ∑ s ∈ S, g s s*(q.totient:ℂ) := sum_congr rfl hDiag
      _ = _ := by
        unfold collision
        simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,
          Finset.mul_sum,pow_two,g]
        exact sum_congr rfl fun s _ => by ring
  simp_rw [pairedCoeffInv_norm n r hn μ]
  exact_mod_cast hC

lemma pairAvg_nonneg_mono {r : ℕ} (μ : WordLaw r) {f g : ℕ→ℝ}
    (hle : ∀ t<base r, f t≤g t) : pairAvg μ f≤pairAvg μ g := by
  unfold pairAvg
  refine sum_le_sum fun s hs => sum_le_sum fun t ht => ?_
  exact mul_le_mul_of_nonneg_left (hle _ (Nat.mod_lt _ (base_pos r)))
    (mul_nonneg (μ.nonneg s hs) (μ.nonneg t ht))

lemma pairAvg_const_linear {r : ℕ} (μ : WordLaw r) (a b : ℝ) (f : ℕ→ℝ) :
    pairAvg μ (fun t => a*f t+b)=a*pairAvg μ f+b := by
  unfold pairAvg
  have htotal : (∑ s ∈ range (base r), μ.mass s)=1 := μ.total
  have hsum : (∑ s ∈ range (base r), ∑ t ∈ range (base r), μ.mass s*μ.mass t*b)=b := by
    have hinner (s : ℕ) : (∑ t ∈ range (base r), μ.mass s*μ.mass t*b)=μ.mass s*b := by
      calc
        _ = (μ.mass s*b)*(∑ t ∈ range (base r), μ.mass t) := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun t _ => by ring
        _ = _ := by rw [htotal,mul_one]
    rw [sum_congr rfl (fun s _ => hinner s),← Finset.sum_mul,htotal,one_mul]
  calc
    _ = (∑ s ∈ range (base r), ∑ t ∈ range (base r), a*(μ.mass s*μ.mass t*f ((s+t)%base r))) +
        (∑ s ∈ range (base r), ∑ t ∈ range (base r), μ.mass s*μ.mass t*b) := by
      simp only [← Finset.sum_add_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hsum]; simp only [Finset.mul_sum]

end
end E5.Carry.Markov

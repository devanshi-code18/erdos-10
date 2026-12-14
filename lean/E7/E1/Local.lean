module
public import E1.Explicit
@[expose] public section

open Filter Topology Finset MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Erdos10.E1

/-- The residue at each odd prime, with the product of independent uniform
laws. Only the odd-prime coordinates of profinite Haar measure are used. -/
def OddPrime := {q : ℕ // q.Prime ∧ 2<q}

instance (q : OddPrime) : NeZero q.val := ⟨q.prop.1.ne_zero⟩
instance : DecidableEq OddPrime := inferInstanceAs (DecidableEq {q : ℕ // q.Prime ∧ 2<q})

abbrev Residues := ∀ q : OddPrime, Fin q.val

/-- A nonzero budget compares `k` independently chosen exponents. Repetitions are allowed. -/
def avoids {k : ℕ} (Q : Finset OddPrime) (r : Residues) (a : Fin k → ℕ) : Prop :=
  ∀ q∈Q, (r q).val % q.val ≠ (∑ i, 2^(a i)) % q.val

instance {k : ℕ} (Q : Finset OddPrime) (r : Residues) (a : Fin k → ℕ) : Decidable (avoids Q r a) := by
  unfold avoids
  infer_instance

/-- A genuine finite covering: these residues block every tuple of nonnegative exponents. -/
def covered (k : ℕ) (Q : Finset OddPrime) : Set Residues := {r | ∀ a : Fin k → ℕ, ¬avoids Q r a}

/-- A common exponent period, the least common multiple of the orders. -/
def period (Q : Finset OddPrime) : ℕ := Q.lcm (fun q => ordTwo q.val)

lemma period_pos (Q : Finset OddPrime) : 0<period Q := by
  apply Nat.pos_of_ne_zero
  simpa [period,Finset.lcm_eq_zero_iff] using fun (q : OddPrime) (_ : q∈Q) => (ordTwo_pos q.prop.1 q.prop.2).ne'

private lemma tuple_mod_eq {k : ℕ} (Q : Finset OddPrime) (a : Fin k → ℕ) {q : OddPrime} (hq : q∈Q) :
    (∑ i, 2^(a i % period Q)) % q.val = (∑ i, 2^(a i)) % q.val := by
  have hd : ordTwo q.val ∣ period Q := Finset.dvd_lcm hq
  have hh (i : Fin k) : (2:ZMod q.val)^(a i % period Q) = (2:ZMod q.val)^(a i) := by
    calc
      _ = (2:ZMod q.val)^((a i % period Q)%ordTwo q.val) := (pow_mod_orderOf (2:ZMod q.val) _).symm
      _ = _ := by rw [Nat.mod_mod_of_dvd _ hd]; exact pow_mod_orderOf _ _
  have hs : (∑ i,(2:ZMod q.val)^(a i % period Q)) = ∑ i,(2:ZMod q.val)^(a i) := Finset.sum_congr rfl (fun i _ => hh i)
  have hsum : ((↑(∑ i, (2:ℕ)^(a i % period Q)):ZMod q.val)) = (↑(∑ i, (2:ℕ)^(a i)):ZMod q.val) := by
    push_cast
    exact hs
  have h := congrArg ZMod.val hsum
  simpa only [ZMod.val_natCast] using h

/-- Covering is decidable by a single common exponent period. -/
theorem covered_iff_period_cover {k : ℕ} {Q : Finset OddPrime} (r : Residues) :
    r∈covered k Q ↔ ∀ a : Fin k → Fin (period Q), ¬avoids Q r (fun i => (a i).val) := by
  constructor
  · exact fun h _ => h _
  · intro h a ha
    let b (i : Fin k) : Fin (period Q) := ⟨a i % period Q,Nat.mod_lt _ (period_pos Q)⟩
    apply h b
    intro q hq
    change (r q).val % q.val ≠ (∑ i,2^(a i % period Q)) % q.val
    rw [tuple_mod_eq Q a hq]
    exact ha q hq

/-- The finite model, with full-period Haar exponent law and the local
normalization used in the paper. -/
def finiteDensity (k : ℕ) (Q : Finset OddPrime) (r : Residues) : ℝ :=
  ((Finset.univ.filter (fun a : Fin k → Fin (period Q) => avoids Q r (fun i => (a i).val))).card:ℝ) /
    ((period Q:ℝ)^k * ∏ q∈Q, (1-(1:ℝ)/q.val))

private lemma finiteDensity_denom_pos (k : ℕ) (Q : Finset OddPrime) :
    0 < (period Q:ℝ)^k * ∏ q∈Q, (1-(1:ℝ)/q.val) := by
  have h : 0 < (period Q:ℝ) := by exact_mod_cast period_pos Q
  refine mul_pos (pow_pos h k) (Finset.prod_pos fun q _ => sub_pos.mpr ?_)
  have hq0 : (0:ℝ)<q.val := by exact_mod_cast q.prop.1.pos
  exact (div_lt_one hq0).mpr (by exact_mod_cast (show 1<q.val by have := q.prop.2; omega))

theorem finiteDensity_eq_zero_iff_covered {k : ℕ} {Q : Finset OddPrime} (r : Residues) :
    finiteDensity k Q r=0 ↔ r∈covered k Q := by
  rw [finiteDensity,div_eq_zero_iff,or_iff_left (finiteDensity_denom_pos k Q).ne',Nat.cast_eq_zero,
    Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem,covered_iff_period_cover]
  simp

theorem covered_mono {k : ℕ} {P Q : Finset OddPrime} (h : P⊆Q) : covered k P ⊆ covered k Q := by
  intro r hr a ha
  exact hr a (fun q hq => ha q (h hq))

/-- A finite covering forces any existing pointwise limit of growing prime
cutoff densities to be zero. This implication does not require moment bounds. -/
theorem tendsto_finiteDensity_of_cover {k : ℕ} {Q : Finset OddPrime} (r : Residues) (hr : r∈covered k Q)
    (A : ℕ → Finset OddPrime) (hA : ∀ᶠ z in atTop, Q ⊆ A z) :
    Tendsto (fun z => finiteDensity k (A z) r) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hA] with z hz
  exact (finiteDensity_eq_zero_iff_covered r).mpr (covered_mono hz hr) |>.symm

/-- Count of all box tuples in any fixed head exponent class: a product of
arithmetic progressions embeds into the box. -/
theorem box_head_class_card {k H M : ℕ} (hM : 0<M) (b : Fin k → Fin M) :
    (H/M)^k ≤ (Finset.univ.filter (fun a : Fin k → Fin H => ∀ i, (a i).val % M = (b i).val)).card := by
  classical
  let f (a : Fin k → Fin (H/M)) (i : Fin k) : Fin H :=
    ⟨(b i).val+M*(a i).val,by
      have h := Nat.div_mul_le_self H M
      have hp := Nat.mul_le_mul_left M (Nat.succ_le_of_lt (a i).isLt)
      have hb := (b i).isLt
      rw [Nat.mul_succ] at hp
      rw [Nat.mul_comm] at h
      omega⟩
  have hF : Function.Injective f := by
    intro a a' h
    funext i
    apply Fin.ext
    have hc := congrArg (fun x : Fin k → Fin H => (x i).val) h
    change (b i).val+M*(a i).val=(b i).val+M*(a' i).val at hc
    exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel hc)
  have hm (a : Fin k → Fin (H/M)) : f a ∈ Finset.univ.filter (fun a : Fin k → Fin H => ∀ i, (a i).val % M = (b i).val) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro i
    change ((b i).val+M*(a i).val)%M=(b i).val
    simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (b i).isLt]
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin k → Fin (H/M)))) f (fun a _ => hm a) hF.injOn
  simpa [Fintype.card_fun] using h

/-- Corrected paper threshold: when `H ≥ 2 M`, every fixed head exponent
class contributes at least `(1/(2M))^k` of the entire box. -/
theorem box_head_class_fraction {k H M : ℕ} (hM : 0<M) (hH : 2*M≤H) (b : Fin k → Fin M) :
    ((1:ℝ)/(2*(M:ℝ)))^k ≤
      ((Finset.univ.filter (fun a : Fin k → Fin H => ∀ i, (a i).val % M = (b i).val)).card:ℝ)/(H:ℝ)^k := by
  have hH0 : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have h1 : 1≤H/M := (Nat.le_div_iff_mul_le hM).mpr (by omega)
  have hh : H ≤ 2*M*(H/M) := by
    have hi := Nat.mod_add_div H M
    have hr := Nat.mod_lt H hM
    have hq := Nat.mul_le_mul_left M h1
    rw [Nat.mul_one] at hq
    have hp : 2*M*(H/M)=2*(M*(H/M)) := by ring
    omega
  have hCast : (H:ℝ) ≤ 2*(M:ℝ)*((H/M:ℕ):ℝ) := by exact_mod_cast hh
  have hf : (1:ℝ)/(2*(M:ℝ)) ≤ ((H/M:ℕ):ℝ)/(H:ℝ) :=
    (div_le_div_iff₀ (by positivity) hH0).mpr (by linarith only [hCast])
  refine (pow_le_pow_left₀ (by positivity) hf k).trans ?_
  rw [div_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast box_head_class_card hM b) (by positivity)

end Erdos10.E1

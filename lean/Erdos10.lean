import Std

/-!
# Erdős Problem 10

Elementary consequences for representations by a base value and a list of powers of two.
A list permits repeated powers, and exponent zero is permitted unless explicitly excluded.
-/

namespace Erdos10

/-- The sum of the powers of two indexed by the entries of the list. -/
def shift : List Nat → Nat
  | [] => 0
  | e :: es => 2 ^ e + shift es

/-- An elementary definition of primality, requiring only Lean's standard library. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A base value followed by at most the indicated number of powers of two. -/
def Represents (base : Nat → Prop) (budget n : Nat) : Prop :=
  ∃ p : Nat, ∃ es : List Nat, base p ∧ es.length ≤ budget ∧ n = p + shift es

abbrev PrimeRepresents := Represents IsPrime

def EventuallyRepresentable (base : Nat → Prop) : Prop :=
  ∃ budget N : Nat, ∀ n : Nat, N ≤ n → Represents base budget n

@[simp] theorem shift_nil : shift [] = 0 := rfl

@[simp] theorem shift_cons (e : Nat) (es : List Nat) :
    shift (e :: es) = 2 ^ e + shift es := rfl

theorem shift_append (es fs : List Nat) : shift (es ++ fs) = shift es + shift fs := by
  induction es with
  | nil => simp
  | cons e es ih => simp [ih, Nat.add_assoc]

theorem append_shift {base : Nat → Prop} {h n : Nat}
    (hn : Represents base h n) (es : List Nat) :
    Represents base (h + es.length) (n + shift es) := by
  obtain ⟨p, fs, hp, hfs, hsum⟩ := hn
  refine ⟨p, fs ++ es, hp, ?_, ?_⟩
  · simpa using Nat.add_le_add_right hfs es.length
  · simp [shift_append, hsum, Nat.add_assoc]

/-- A failed input forces failure at every allowed smaller shift. -/
theorem exceptional_after_subtraction {base : Nat → Prop} {h d n : Nat}
    (hex : ¬ Represents base (h + d) n) (es : List Nat)
    (hes : es.length = d) (hs : shift es ≤ n) :
    ¬ Represents base h (n - shift es) := by
  intro hn
  have hrep := append_shift hn es
  rw [hes, Nat.sub_add_cancel hs] at hrep
  exact hex hrep

/-- The conclusion records a genuine injection of indices into the exceptional inputs. -/
def HasAtLeastExceptions (base : Nat → Prop) (budget upper count : Nat) : Prop :=
  ∃ f : Fin count → Nat,
    (∀ i j, f i = f j → i = j) ∧
    (∀ i, f i ≤ upper ∧ ¬ Represents base budget (f i))

theorem exception_amplification {base : Nat → Prop} {h d n count : Nat}
    (hex : ¬ Represents base (h + d) n) (es : Fin count → List Nat)
    (hlen : ∀ i, (es i).length = d)
    (hbound : ∀ i, shift (es i) ≤ n)
    (hinj : ∀ i j, shift (es i) = shift (es j) → i = j) :
    HasAtLeastExceptions base h n count := by
  refine ⟨fun i => n - shift (es i), ?_, ?_⟩
  · intro i j hij
    apply hinj
    have hi := hbound i
    have hj := hbound j
    change n - shift (es i) = n - shift (es j) at hij
    omega
  · intro i
    exact ⟨Nat.sub_le _ _, exceptional_after_subtraction hex (es i) (hlen i) (hbound i)⟩

theorem shift_translate (es : List Nat) (t : Nat) :
    shift (es.map (fun e => t + e)) = 2 ^ t * shift es := by
  induction es with
  | nil => simp
  | cons e es ih => simp [ih, Nat.pow_add, Nat.mul_add]

/-- Choose one power in each of a sequence of disjoint blocks of exponents. -/
def blockExponents (width : Nat) : {blocks : Nat} →
    (Fin blocks → Fin width) → List Nat
  | 0, _ => []
  | blocks + 1, f =>
    (f 0).val :: (blockExponents width (fun j : Fin blocks => f j.succ)).map
      (fun e => width + e)

theorem blockExponents_length (width : Nat) :
    ∀ {blocks : Nat} (f : Fin blocks → Fin width),
      (blockExponents width f).length = blocks := by
  intro blocks
  induction blocks with
  | zero =>
    intro f
    rfl
  | succ blocks ih =>
    intro f
    simp [blockExponents, ih]

theorem block_shift_succ (width : Nat) {blocks : Nat}
    (f : Fin (blocks + 1) → Fin width) :
    shift (blockExponents width f) =
      2 ^ (f 0).val + 2 ^ width *
        shift (blockExponents width (fun j : Fin blocks => f j.succ)) := by
  simp [blockExponents, shift_translate]

theorem block_shift_lt (width : Nat) :
    ∀ {blocks : Nat} (f : Fin blocks → Fin width),
      shift (blockExponents width f) < 2 ^ (width * blocks) := by
  intro blocks
  induction blocks with
  | zero =>
    intro _f
    simp [blockExponents]
  | succ blocks ih =>
    intro f
    have hfirst : 2 ^ (f 0).val < 2 ^ width :=
      Nat.pow_lt_pow_of_lt (by decide) (f 0).isLt
    let tail := shift (blockExponents width (fun j : Fin blocks => f j.succ))
    have htail : tail < 2 ^ (width * blocks) := ih _
    rw [block_shift_succ, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (width * blocks))]
    change 2 ^ (f 0).val + 2 ^ width * tail < 2 ^ width * 2 ^ (width * blocks)
    have hstep : 2 ^ width * (tail + 1) ≤ 2 ^ width * 2 ^ (width * blocks) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hstep
    omega

theorem block_shift_injective (width : Nat) :
    ∀ {blocks : Nat} (f g : Fin blocks → Fin width),
      shift (blockExponents width f) = shift (blockExponents width g) → f = g := by
  intro blocks
  induction blocks with
  | zero =>
    intro f g _heq
    funext i
    exact Fin.elim0 i
  | succ blocks ih =>
    intro f g heq
    have hf : 2 ^ (f 0).val < 2 ^ width :=
      Nat.pow_lt_pow_of_lt (by decide) (f 0).isLt
    have hg : 2 ^ (g 0).val < 2 ^ width :=
      Nat.pow_lt_pow_of_lt (by decide) (g 0).isLt
    rw [block_shift_succ, block_shift_succ] at heq
    have hmod := congrArg (fun x : Nat => x % (2 ^ width)) heq
    simp [Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hg] at hmod
    have hhead : f 0 = g 0 := by
      apply Fin.ext
      by_cases h : (f 0).val = (g 0).val
      · exact h
      · rcases Nat.lt_or_gt_of_ne h with hlt | hgt
        · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_of_lt (by decide) hlt)) hmod)
        · exact False.elim ((Nat.ne_of_gt (Nat.pow_lt_pow_of_lt (by decide) hgt)) hmod)
    have htailMul :
        2 ^ width * shift (blockExponents width (fun j : Fin blocks => f j.succ)) =
        2 ^ width * shift (blockExponents width (fun j : Fin blocks => g j.succ)) :=
      by
        rw [hmod] at heq
        exact Nat.add_left_cancel heq
    have hpos : 0 < 2 ^ width := Nat.pow_pos (by decide)
    have htail := ih _ _ (Nat.eq_of_mul_eq_mul_left hpos htailMul)
    funext i
    exact Fin.cases hhead (fun j => congrFun htail j) i


/-- The base-width digits of an integer below width^blocks, read least significant first. -/
def blockDigits {width : Nat} (hw : 0 < width) :
    {blocks : Nat} → Fin (width ^ blocks) → Fin blocks → Fin width
  | 0, _ => Fin.elim0
  | blocks + 1, x =>
    Fin.cases ⟨x.val % width, Nat.mod_lt _ hw⟩
      (blockDigits hw ⟨x.val / width, by
        apply (Nat.div_lt_iff_lt_mul hw).2
        exact x.isLt⟩)

theorem blockDigits_injective {width : Nat} (hw : 0 < width) :
    ∀ {blocks : Nat} (x y : Fin (width ^ blocks)),
      blockDigits hw x = blockDigits hw y → x = y := by
  intro blocks
  induction blocks with
  | zero =>
    intro x y _
    apply Fin.ext
    have hx : x.val < 1 := x.isLt
    have hy : y.val < 1 := y.isLt
    omega
  | succ blocks ih =>
    intro x y heq
    have hlow : x.val % width = y.val % width := by
      have h := congrArg Fin.val (congrFun heq 0)
      simpa [blockDigits] using h
    have hhigh : x.val / width = y.val / width := by
      let xq : Fin (width ^ blocks) := ⟨x.val / width,
        (Nat.div_lt_iff_lt_mul hw).2 x.isLt⟩
      let yq : Fin (width ^ blocks) := ⟨y.val / width,
        (Nat.div_lt_iff_lt_mul hw).2 y.isLt⟩
      have hq : blockDigits hw xq = blockDigits hw yq := by
        funext j
        simpa [xq, yq, blockDigits] using congrFun heq j.succ
      exact congrArg Fin.val (ih xq yq hq)
    apply Fin.ext
    calc
      x.val = x.val % width + width * (x.val / width) := (Nat.mod_add_div _ _).symm
      _ = y.val % width + width * (y.val / width) := by rw [hlow, hhigh]
      _ = y.val := Nat.mod_add_div _ _

/-- Every width^blocks choices of disjoint exponent blocks force distinct exceptions. -/
theorem block_exception_lower_bound
    {base : Nat → Prop} {h blocks n width : Nat}
    (hw : 0 < width) (hscale : 2 ^ (width * blocks) ≤ n)
    (hex : ¬ Represents base (h + blocks) n) :
    HasAtLeastExceptions base h n (width ^ blocks) := by
  let es : Fin (width ^ blocks) → List Nat :=
    fun x => blockExponents width (blockDigits hw x)
  apply exception_amplification hex es
  · intro i
    exact blockExponents_length width _
  · intro i
    exact Nat.le_trans (Nat.le_of_lt (block_shift_lt width _)) hscale
  · intro i j hij
    exact blockDigits_injective hw i j (block_shift_injective width _ _ hij)

theorem shift_bound (es : List Nat) (T : Nat) (hes : ∀ e ∈ es, e ≤ T) :
    shift es ≤ es.length * 2 ^ T := by
  induction es with
  | nil => simp
  | cons e fs ih =>
    have hhead : 2 ^ e ≤ 2 ^ T :=
      Nat.pow_le_pow_of_le (by decide) (hes e (by simp))
    have htail : shift fs ≤ fs.length * 2 ^ T := ih (by
      intro f hf
      exact hes f (by simp [hf]))
    simp only [shift_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Positive representative in the range 1 through the period, including for residue zero. -/
def positiveRep (T e : Nat) : Nat :=
  if e % T = 0 then T else e % T

theorem positiveRep_bounds {T : Nat} (hT : 0 < T) (e : Nat) :
    0 < positiveRep T e ∧ positiveRep T e ≤ T := by
  unfold positiveRep
  split
  · exact ⟨hT, Nat.le_refl _⟩
  · have hlt := Nat.mod_lt e hT
    omega

theorem power_mod_period {T M : Nat} (hper : (2 ^ T) % M = 1 % M) (e : Nat) :
    (2 ^ e) % M = (2 ^ positiveRep T e) % M := by
  have hm : 1 % M * ((2 ^ (e % T)) % M) % M = (2 ^ (e % T)) % M := by
    rw [← Nat.mul_mod]
    simp
  have hpow : ∀ q : Nat, (2 ^ (T * q)) % M = 1 % M := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hper, ← Nat.mul_mod]
  calc
    (2 ^ e) % M = (2 ^ (T * (e / T) + e % T)) % M := by
      congr 2
      exact (Nat.div_add_mod _ _).symm
    _ = (2 ^ (e % T)) % M := by
      rw [Nat.pow_add, Nat.mul_mod, hpow]
      exact hm
    _ = (2 ^ positiveRep T e) % M := by
      simp only [positiveRep]
      split
      · rename_i he
        rw [he, Nat.pow_zero, hper]
      · rfl

theorem reduce_shift_mod_period {T M : Nat} (hper : (2 ^ T) % M = 1 % M)
    (es : List Nat) :
    shift (es.map (positiveRep T)) % M = shift es % M := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, shift_cons]
    calc
      ((2 ^ positiveRep T e) + shift (es.map (positiveRep T))) % M =
          (((2 ^ positiveRep T e) % M) + shift (es.map (positiveRep T)) % M) % M :=
        Nat.add_mod _ _ _
      _ = (((2 ^ e) % M) + shift es % M) % M := by
        rw [← power_mod_period hper e, ih]
      _ = ((2 ^ e) + shift es) % M := (Nat.add_mod _ _ _).symm

/-- Reduce all exponents to [1,T] while retaining the congruence and the same budget. -/
theorem bounded_period_shift {T M k : Nat} (hT : 0 < T)
    (hper : (2 ^ T) % M = 1 % M) (es : List Nat) (hes : es.length ≤ k) :
    ∃ fs : List Nat, fs.length = es.length ∧
      (∀ e ∈ fs, 0 < e ∧ e ≤ T) ∧
      shift fs % M = shift es % M ∧ shift fs ≤ k * 2 ^ T := by
  let fs := es.map (positiveRep T)
  have hlen : fs.length = es.length := by simp [fs]
  have hrange : ∀ e ∈ fs, 0 < e ∧ e ≤ T := by
    intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    exact positiveRep_bounds hT i
  exact ⟨fs, hlen, hrange, reduce_shift_mod_period hper es,
    Nat.le_trans (shift_bound fs T (fun e he => (hrange e he).2))
      (Nat.mul_le_mul_right _ (hlen.symm ▸ hes))⟩

theorem prime_two_or_odd {p : Nat} (hp : IsPrime p) : p = 2 ∨ p % 2 = 1 := by
  by_cases h : p % 2 = 0
  · have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.2 2 hd with he | he
    · contradiction
    · exact Or.inl he.symm
  · exact Or.inr (by omega)

theorem remove_unit_power {es : List Nat} (hodd : shift es % 2 = 1) :
    ∃ fs : List Nat, fs.length + 1 = es.length ∧ shift es = shift fs + 1 := by
  induction es with
  | nil => simp at hodd
  | cons e es ih =>
    cases e with
    | zero => exact ⟨es, by simp, by simp [Nat.add_comm]⟩
    | succ e =>
      simp only [shift_cons, Nat.pow_succ] at hodd
      have htail : shift es % 2 = 1 := by omega
      obtain ⟨fs, hlen, hsum⟩ := ih htail
      refine ⟨(e + 1) :: fs, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp only [shift_cons]
        omega

/-- An odd-prime representation of the even successor spends one power on exponent zero. -/
theorem odd_prime_rep_from_successor {n k : Nat} (hn : n % 2 = 1)
    (hrep : Represents (fun p => IsPrime p ∧ p % 2 = 1) (k + 1) (n + 1)) :
    PrimeRepresents k n := by
  obtain ⟨p, es, ⟨hp, hpo⟩, hlength, hsum⟩ := hrep
  have hodd : shift es % 2 = 1 := by omega
  obtain ⟨fs, hlen, hshift⟩ := remove_unit_power hodd
  exact ⟨p, fs, hp, by omega, by omega⟩


theorem fin_card_le : ∀ {a b : Nat} (f : Fin a → Fin b),
    (∀ i j, f i = f j → i = j) → a ≤ b := by
  intro a b
  induction b generalizing a with
  | zero =>
    intro f _
    cases a with
    | zero => exact Nat.le_refl 0
    | succ a =>
      exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ a⟩)
  | succ b ih =>
    intro f h
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      let last : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
      let marker := (f last).val
      let up : Fin a → Fin (a + 1) := fun i => ⟨i.val, Nat.lt.step i.isLt⟩
      have hne : ∀ i, (f (up i)).val ≠ marker := by
        intro i heq
        have hua : up i = last := h _ _ (Fin.ext heq)
        have hval : i.val = a := congrArg Fin.val hua
        exact Nat.ne_of_lt i.isLt hval
      let skip := fun x : Nat => if x < marker then x else x - 1
      have hskip : ∀ i, skip (f (up i)).val < b := by
        intro i
        have hmarker : marker < b + 1 := (f last).isLt
        have hi := (f (up i)).isLt
        have hdiff := hne i
        dsimp [skip]
        split <;> omega
      let g : Fin a → Fin b := fun i => ⟨skip (f (up i)).val, hskip i⟩
      apply Nat.succ_le_succ
      apply ih g
      intro i j hij
      have heq : skip (f (up i)).val = skip (f (up j)).val :=
        congrArg Fin.val hij
      have hi := hne i
      have hj := hne j
      have hvals : (f (up i)).val = (f (up j)).val := by
        dsimp [skip] at heq
        split at heq <;> split at heq <;> omega
      have hup : (up i).val = (up j).val := congrArg Fin.val (h _ _ (Fin.ext hvals))
      exact Fin.ext hup

theorem exception_family_mono {base : Nat → Prop} {h upper upper' count count' : Nat}
    (hex : HasAtLeastExceptions base h upper count) (hu : upper ≤ upper')
    (hc : count' ≤ count) : HasAtLeastExceptions base h upper' count' := by
  obtain ⟨f, hf, hex⟩ := hex
  let up := fun i : Fin count' => (⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩ : Fin count)
  refine ⟨fun i => f (up i), ?_, ?_⟩
  · intro i j hij
    have hup : (up i).val = (up j).val := congrArg Fin.val (hf _ _ hij)
    exact Fin.ext hup
  · intro i
    exact ⟨Nat.le_trans (hex (up i)).1 hu, (hex (up i)).2⟩

/-- Cardinal formulation of an O((log X)^degree) bound at dyadic cutoffs. -/
def PolylogExceptionBound (base : Nat → Prop) : Prop :=
  ∃ h C degree : Nat, ∀ m : Nat,
    ¬ HasAtLeastExceptions base h (2 ^ m) (C * (m + 1) ^ degree + 1)

/-- The fixed-budget problem is exactly a polylogarithmic exceptional-set problem. -/
theorem eventual_iff_polylog (base : Nat → Prop) :
    EventuallyRepresentable base ↔ PolylogExceptionBound base := by
  constructor
  · rintro ⟨h, N, hrep⟩
    refine ⟨h, N, 0, ?_⟩
    intro m hex
    simp only [Nat.pow_zero, Nat.mul_one] at hex
    obtain ⟨f, hf, hbad⟩ := hex
    have hfsmall : ∀ i, f i < N := by
      intro i
      by_cases hi : f i < N
      · exact hi
      · exact False.elim ((hbad i).2 (hrep _ (by omega)))
    let g : Fin (N + 1) → Fin N := fun i => ⟨f i, hfsmall i⟩
    have hle : N + 1 ≤ N := fin_card_le g (by
      intro i j hij
      exact hf _ _ (congrArg Fin.val hij))
    omega
  · rintro ⟨h, C, degree, hpoly⟩
    let d := degree + 1
    let C₀ := C * (3 * d) ^ degree
    let W := C₀ + 1
    refine ⟨h + d, 2 ^ (W * d), ?_⟩
    intro n hn
    rcases Classical.em (Represents base (h + d) n) with hrep | hrep
    · exact hrep
    · apply False.elim
      have hn0 : n ≠ 0 := Nat.ne_of_gt
        (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn)
      let m := n.log2
      let w := m / d
      have hd : 0 < d := Nat.zero_lt_succ degree
      have hWm : W * d ≤ m := (Nat.le_log2 hn0).2 hn
      have hWw : W ≤ w := (Nat.le_div_iff_mul_le hd).2 hWm
      have hwp : 0 < w := Nat.lt_of_lt_of_le (Nat.zero_lt_succ C₀) hWw
      have hscale : 2 ^ (w * d) ≤ n :=
        (Nat.le_log2 hn0).1 (Nat.div_mul_le_self m d)
      have hx := block_exception_lower_bound hwp hscale hrep
      have hupper : n ≤ 2 ^ (m + 1) := Nat.le_of_lt Nat.lt_log2_self
      have hm_lt : m < (w + 1) * d :=
        (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self w)
      have hwd_d : d ≤ w * d := by simpa using Nat.mul_le_mul_right d hwp
      have hwd_one : 1 ≤ w * d := Nat.le_trans hd hwd_d
      have hm2 : m + 2 ≤ (3 * d) * w := by
        calc
          m + 2 ≤ (w + 1) * d + 1 := by omega
          _ = w * d + d + 1 := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ 3 * (w * d) := by omega
          _ = (3 * d) * w := by rw [Nat.mul_comm w d, Nat.mul_assoc]
      have hc_lt : C * ((m + 1) + 1) ^ degree < w ^ d := by
        calc
          C * ((m + 1) + 1) ^ degree ≤ C * ((3 * d) * w) ^ degree :=
            Nat.mul_le_mul_left C (Nat.pow_le_pow_of_le_left (by omega) degree)
          _ = C₀ * w ^ degree := by rw [Nat.mul_pow, ← Nat.mul_assoc]
          _ < w * w ^ degree :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le (Nat.lt_succ_self C₀) hWw)
              (Nat.pow_pos hwp)
          _ = w ^ d := (Nat.pow_succ' (m := w) (n := degree)).symm
      exact (hpoly (m + 1)) (exception_family_mono hx hupper hc_lt)

end Erdos10

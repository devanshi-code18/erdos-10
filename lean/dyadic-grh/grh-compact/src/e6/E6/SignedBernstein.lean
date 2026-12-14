import Mathlib

/-!
# Kernel-checkable Bernstein certificates for univariate integer polynomials

`nonneg_of_cover`: if on every piece `[a_i/D, a_{i+1}/D]` of a breakpoint list all coefficients of the
homogeneous Bernstein form `Σ_j p_j (a u + b v)^j (D (u + v))^{n−j}` are `≥ 0`, then `p ≥ 0` on
`[a_0/D, a_K/D]`. The check `coverOK` is a Boolean function on integer lists, evaluated by `decide`.
-/

namespace Erdos10.Explicit.Signed.Bern

noncomputable section

/-- `Σ_j p_j x^j`, Horner -/
def evalZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => c + x * evalZ p x

/-- homogeneous evaluation `Σ_i c_i u^{n−i} v^i`, `n = length − 1` -/
def evalH : List ℤ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: cs, u, v => c * u ^ cs.length + v * evalH cs u v

end

/-- add `x` to the leading (`u`-highest) coefficient -/
def addFirst (x : ℤ) : List ℤ → List ℤ
  | [] => [x]
  | y :: ys => (x + y) :: ys

/-- multiply a form by `α u + β v` -/
def mulLin (α β : ℤ) : List ℤ → List ℤ
  | [] => [0]
  | c :: cs => (α * c) :: addFirst (β * c) (mulLin α β cs)

/-- `(α u + β v)^n` -/
def linPow (α β : ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mulLin α β (linPow α β n)

/-- `Σ_j p_j (a u + b v)^j (D (u + v))^{n−j}` -/
def homog (a b D : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: p => List.zipWith (· + ·) ((linPow D D p.length).map (c * ·)) (mulLin a b (homog a b D p))

/-- the certificate check over a breakpoint list -/
def coverOK (p : List ℤ) (D : ℤ) : List ℤ → Bool
  | a :: b :: rest => decide (a < b) && (homog a b D p).all (fun c => decide (0 ≤ c)) &&
      coverOK p D (b :: rest)
  | _ => true

lemma length_addFirst (x : ℤ) (L : List ℤ) (h : L ≠ []) : (addFirst x L).length = L.length := by
  cases L with
  | nil => exact absurd rfl h
  | cons y ys => rfl

lemma length_mulLin (α β : ℤ) (c : List ℤ) : (mulLin α β c).length = c.length + 1 := by
  induction c with
  | nil => rfl
  | cons c cs ih =>
    simp only [mulLin, List.length_cons]
    rw [length_addFirst _ _ (by intro h; rw [h] at ih; simp at ih), ih]

lemma length_linPow (α β : ℤ) (n : ℕ) : (linPow α β n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [linPow, length_mulLin, ih]

lemma length_homog (a b D : ℤ) (p : List ℤ) : (homog a b D p).length = p.length := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [homog, List.length_zipWith, List.length_map, length_linPow, length_mulLin, ih,
      List.length_cons, min_self]

lemma evalH_addFirst (x : ℤ) (L : List ℤ) (h : L ≠ []) (u v : ℝ) :
    evalH (addFirst x L) u v = x * u ^ (L.length - 1) + evalH L u v := by
  cases L with
  | nil => exact absurd rfl h
  | cons y ys => simp only [addFirst, evalH, List.length_cons, Nat.add_sub_cancel]; push_cast; ring

lemma evalH_mulLin (α β : ℤ) (c : List ℤ) (u v : ℝ) :
    evalH (mulLin α β c) u v = (α * u + β * v) * evalH c u v := by
  induction c with
  | nil => simp [mulLin, evalH]
  | cons c cs ih =>
    have hne : mulLin α β cs ≠ [] := by
      intro h; have := length_mulLin α β cs; rw [h] at this; simp at this
    simp only [mulLin, evalH]
    rw [length_addFirst _ _ hne, evalH_addFirst _ _ hne, ih, length_mulLin]
    simp only [Nat.add_sub_cancel]
    push_cast; ring

lemma evalH_linPow (α β : ℤ) (n : ℕ) (u v : ℝ) :
    evalH (linPow α β n) u v = (α * u + β * v) ^ n := by
  induction n with
  | zero => simp [linPow, evalH]
  | succ n ih => rw [linPow, evalH_mulLin, ih]; ring

lemma evalH_map_mul (k : ℤ) (c : List ℤ) (u v : ℝ) :
    evalH (c.map (k * ·)) u v = k * evalH c u v := by
  induction c with
  | nil => simp [evalH]
  | cons c cs ih => simp only [List.map_cons, evalH, List.length_map, ih]; push_cast; ring

lemma evalH_zipWith_add (c d : List ℤ) (h : c.length = d.length) (u v : ℝ) :
    evalH (List.zipWith (· + ·) c d) u v = evalH c u v + evalH d u v := by
  induction c generalizing d with
  | nil => cases d with
    | nil => simp [evalH]
    | cons _ _ => simp at h
  | cons c cs ih => cases d with
    | nil => simp at h
    | cons e es =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zipWith_cons_cons, evalH, List.length_zipWith, ← h, min_self, ih es h]
      push_cast; ring

/-- **The Bernstein identity.** If `a u + b v = D x (u + v)`, then
`evalH (homog p) = (D (u + v))^{n} p(x)`. -/
lemma evalH_homog (a b D : ℤ) (p : List ℤ) (u v x : ℝ)
    (hx : (a : ℝ) * u + b * v = D * x * (u + v)) :
    evalH (homog a b D p) u v = ((D : ℝ) * (u + v)) ^ (p.length - 1) * evalZ p x := by
  induction p with
  | nil => simp [homog, evalH, evalZ]
  | cons c p ih =>
    simp only [homog]
    rw [evalH_zipWith_add _ _ (by simp [length_linPow, length_mulLin, length_homog]),
      evalH_map_mul, evalH_linPow, evalH_mulLin, ih, hx]
    simp only [List.length_cons, Nat.add_sub_cancel, evalZ]
    rcases Nat.eq_zero_or_pos p.length with h0 | hpos
    · rw [List.length_eq_zero_iff.1 h0]; simp [evalZ]
    · obtain ⟨k, hk⟩ : ∃ k, p.length = k + 1 := ⟨p.length - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel]; ring

lemma evalH_nonneg (c : List ℤ) (hc : c.all (fun t => decide (0 ≤ t)) = true) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ evalH c u v := by
  induction c with
  | nil => simp [evalH]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [evalH]
    have h1 : (0 : ℝ) ≤ c := by exact_mod_cast hc.1
    have := ih hc.2
    positivity

/-- **One piece.** -/
theorem nonneg_of_piece (p : List ℤ) (a b D : ℤ) (hD : 0 < D) (hab : a < b)
    (hc : (homog a b D p).all (fun t => decide (0 ≤ t)) = true) (x : ℝ)
    (hxa : (a : ℝ) / D ≤ x) (hxb : x ≤ (b : ℝ) / D) : 0 ≤ evalZ p x := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  rw [div_le_iff₀ hD'] at hxa
  rw [le_div_iff₀ hD'] at hxb
  set u : ℝ := b - D * x
  set v : ℝ := D * x - a
  have hu : 0 ≤ u := by simp only [u]; linarith
  have hv : 0 ≤ v := by simp only [v]; linarith
  have hx : (a : ℝ) * u + b * v = D * x * (u + v) := by simp only [u, v]; ring
  have hS : (0 : ℝ) < D * (u + v) := by
    apply mul_pos hD'; simp only [u, v]; linarith
  have h := evalH_nonneg _ hc u v hu hv
  rw [evalH_homog a b D p u v x hx] at h
  exact nonneg_of_mul_nonneg_right (by linarith [h]) (pow_pos hS _) |> fun h' => by
    rcases le_or_gt 0 (evalZ p x) with h1 | h1
    · exact h1
    · have : ((D : ℝ) * (u + v)) ^ (p.length - 1) * evalZ p x < 0 :=
        mul_neg_of_pos_of_neg (pow_pos hS _) h1
      linarith

/-- **A cover of pieces.** -/
theorem nonneg_of_cover (p : List ℤ) (D : ℤ) (hD : 0 < D) :
    ∀ (rest : List ℤ) (a b : ℤ), coverOK p D (a :: b :: rest) = true →
      ∀ x : ℝ, (a : ℝ) / D ≤ x → x ≤ (((b :: rest).getLast (List.cons_ne_nil _ _)) : ℝ) / D →
        0 ≤ evalZ p x := by
  intro rest
  induction rest with
  | nil =>
    intro a b h x hxa hxb
    rw [coverOK] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact nonneg_of_piece p a b D hD h.1.1 h.1.2 x hxa (by simpa using hxb)
  | cons c rest ih =>
    intro a b h x hxa hxb
    rw [coverOK] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hab, hc⟩, hrest⟩ := h
    rcases le_or_gt x ((b : ℝ) / D) with hx | hx
    · exact nonneg_of_piece p a b D hD hab hc x hxa hx
    · exact ih b c hrest x hx.le (by simpa using hxb)

end Erdos10.Explicit.Signed.Bern

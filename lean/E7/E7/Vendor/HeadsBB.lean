import Mathlib
import HeadsCore

/-!
# Head minima (paper Corollary 10.7): soundness of the branch and bound

`check_sound`: if `HeadsCore.check target tabs alive = true`, then for every residue choice `r`
at least `target` indices of `alive` avoid `r q` modulo every prime `q` of `tabs`
(with `tabs` any list of pairs `(q, T)`, `q > 0`, all entries of `T` below `q`).
`count_eq`: the survivor count of the paper equals the count over the residue tables.
-/

namespace Erdos10.E6.Heads

open HeadsCore

/-- Index `i` survives the residue choice `r` at the primes of `tabs`. -/
def good (tabs : List (ℕ × ℕ × Array ℕ)) (r : ℕ → ℕ) (i : ℕ) : Bool :=
  tabs.all fun qt => qt.2.2[i]! != r qt.1 % qt.1

/-- Well-formed tables: positive moduli and histogram sizes. -/
abbrev WF (tabs : List (ℕ × ℕ × Array ℕ)) : Prop := ∀ qt ∈ tabs, 0 < qt.1 ∧ 0 < qt.2.1

/-! ## Histograms -/

lemma getElem!_lt_size {a : Array ℕ} {v : ℕ} (hv : v < a.size) : a[v]! = a[v] := getElem!_pos a v hv

lemma hist_aux (m : ℕ) (T : Array ℕ) (l : List ℕ) :
    ∀ h : Array ℕ, h.size = m →
      (l.foldl (fun h i => h.modify (T[i]! % m) (· + 1)) h).size = m ∧
      ∀ v < m, (l.foldl (fun h i => h.modify (T[i]! % m) (· + 1)) h)[v]! = h[v]! + l.countP (fun i => T[i]! % m == v) := by
  induction l with
  | nil => intro h hh; simp [hh]
  | cons a l ih =>
    intro h hh
    simp only [List.foldl_cons]
    have hs : (h.modify (T[a]! % m) (· + 1)).size = m := by rw [Array.size_modify, hh]
    obtain ⟨ih1, ih2⟩ := ih _ hs
    refine ⟨ih1, fun v hv => ?_⟩
    rw [ih2 v hv, List.countP_cons]
    have hv1 : v < (h.modify (T[a]! % m) (· + 1)).size := by rw [hs]; exact hv
    have hv2 : v < h.size := by rw [hh]; exact hv
    rw [getElem!_lt_size hv1, getElem!_lt_size hv2, Array.getElem_modify]
    by_cases hav : T[a]! % m = v
    · simp [hav]; omega
    · simp [hav]

lemma hist_size (m : ℕ) (T alive : Array ℕ) : (hist m T alive).size = m := by
  unfold hist
  rw [← Array.foldl_toList]
  exact (hist_aux m T alive.toList _ Array.size_replicate).1

lemma hist_get (m : ℕ) (T alive : Array ℕ) (v : ℕ) (hv : v < m) :
    (hist m T alive)[v]! = alive.toList.countP (fun i => T[i]! % m == v) := by
  unfold hist
  rw [← Array.foldl_toList]
  rw [(hist_aux m T alive.toList _ Array.size_replicate).2 v hv]
  have : v < (Array.replicate m 0).size := by rw [Array.size_replicate]; exact hv
  rw [getElem!_lt_size this, Array.getElem_replicate, zero_add]

lemma le_foldl_max (l : List ℕ) : ∀ init : ℕ, init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
  induction l with
  | nil => intro init; simp
  | cons a l ih =>
    intro init
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max init a)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    rintro x (rfl | hx)
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx

lemma get_le_mk (m : ℕ) (T alive : Array ℕ) (v : ℕ) (hv : v < m) : (hist m T alive)[v]! ≤ mk m T alive := by
  unfold mk
  rw [← Array.foldl_toList]
  have hv' : v < (hist m T alive).size := by rw [hist_size]; exact hv
  rw [getElem!_lt_size hv']
  exact (le_foldl_max _ 0).2 _ (Array.getElem_mem_toList hv')

lemma countP_le_mk (m : ℕ) (T alive : Array ℕ) (hm : 0 < m) (c : ℕ) :
    alive.toList.countP (fun i => T[i]! == c) ≤ mk m T alive := by
  have hc : c % m < m := Nat.mod_lt _ hm
  calc alive.toList.countP (fun i => T[i]! == c) ≤ alive.toList.countP (fun i => T[i]! % m == c % m) := by
        apply List.countP_mono_left
        intro i _ h
        simp only [beq_iff_eq] at h ⊢; rw [h]
    _ = (hist m T alive)[c % m]! := (hist_get m T alive _ hc).symm
    _ ≤ mk m T alive := get_le_mk m T alive _ hc

lemma hist_zero (q : ℕ) (T alive : Array ℕ) (v : ℕ) (hv : v < q) (h0 : (hist q T alive)[v]! = 0) :
    ∀ i ∈ alive.toList, T[i]! ≠ v := by
  rw [hist_get q T alive v hv, List.countP_eq_zero] at h0
  intro i hi hTv
  apply h0 i hi
  simp only [beq_iff_eq]; rw [hTv, Nat.mod_eq_of_lt hv]

/-! ## Union bound -/

lemma foldl_add_eq (f : ℕ × ℕ × Array ℕ → ℕ) (l : List (ℕ × ℕ × Array ℕ)) :
    ∀ a : ℕ, l.foldl (fun acc qt => acc + f qt) a = a + (l.map f).sum := by
  induction l with
  | nil => intro a; simp
  | cons x l ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; ring

lemma bnd_eq (tabs : List (ℕ × ℕ × Array ℕ)) (alive : Array ℕ) :
    bnd tabs alive = (tabs.map fun qt => mk qt.2.1 qt.2.2 alive).sum := by
  unfold bnd; rw [foldl_add_eq]; simp

lemma union_bound (tabs : List (ℕ × ℕ × Array ℕ)) (r : ℕ → ℕ) (l : List ℕ) :
    l.length ≤ (l.filter (good tabs r)).length +
      (tabs.map fun qt => l.countP (fun i => qt.2.2[i]! == r qt.1 % qt.1)).sum := by
  induction tabs with
  | nil =>
    have : l.filter (good [] r) = l := List.filter_eq_self.2 (fun i _ => rfl)
    simp [this]
  | cons qt rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hgood : ∀ i, good (qt :: rest) r i = ((qt.2.2[i]! != r qt.1 % qt.1) && good rest r i) := by
      intro i; simp [good, List.all_cons]
    have hf : l.filter (good (qt :: rest) r) = (l.filter (good rest r)).filter (fun i => qt.2.2[i]! != r qt.1 % qt.1) := by
      rw [List.filter_filter]; exact List.filter_congr (fun i _ => by rw [hgood])
    have h1 := List.length_eq_length_filter_add (l := l.filter (good rest r)) (fun i => qt.2.2[i]! != r qt.1 % qt.1)
    have h2 : (List.filter (fun x => !(qt.2.2[x]! != r qt.1 % qt.1)) (l.filter (good rest r))).length
        ≤ l.countP (fun i => qt.2.2[i]! == r qt.1 % qt.1) := by
      rw [← List.countP_eq_length_filter]
      have : (fun x : ℕ => !(qt.2.2[x]! != r qt.1 % qt.1)) = (fun i : ℕ => qt.2.2[i]! == r qt.1 % qt.1) := by
        funext x; simp only [bne, Bool.not_not]
      rw [this]
      exact (List.filter_sublist).countP_le
    rw [hf]
    omega

/-! ## Soundness -/

theorem check_sound (target : ℕ) : ∀ (tabs : List (ℕ × ℕ × Array ℕ)) (alive : Array ℕ), WF tabs →
    check target tabs alive = true → ∀ r : ℕ → ℕ, target ≤ (alive.toList.filter (good tabs r)).length := by
  intro tabs
  induction tabs with
  | nil =>
    intro alive _ hc r
    simp only [check, decide_eq_true_eq] at hc
    have : alive.toList.filter (good [] r) = alive.toList := List.filter_eq_self.2 (fun i _ => by simp [good])
    rw [this, Array.length_toList]; exact hc
  | cons qt rest ih =>
    intro alive hwf hc r
    obtain ⟨q, m, T⟩ := qt
    have hwf' : WF rest := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have hqT := hwf (q, m, T) (List.mem_cons_self)
    simp only at hqT
    have hgood : ∀ i, good ((q, m, T) :: rest) r i = ((T[i]! != r q % q) && good rest r i) := by
      intro i; simp [good, List.all_cons]
    unfold check at hc
    split_ifs at hc with hb hmq
    · -- closed by the union bound
      have hu := union_bound ((q, m, T) :: rest) r alive.toList
      have hle : ((((q, m, T) :: rest).map fun qt => alive.toList.countP (fun i => qt.2.2[i]! == r qt.1 % qt.1)).sum)
          ≤ bnd ((q, m, T) :: rest) alive := by
        rw [bnd_eq]
        apply List.sum_le_sum
        intro x hx
        exact countP_le_mk x.2.1 x.2.2 alive (hwf x hx).2 _
      rw [Array.length_toList] at hu
      omega
    · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hc
      obtain ⟨hc1, hc2⟩ := hc
      set v := r q % q with hv
      have hvq : v < q := Nat.mod_lt _ hqT.1
      by_cases h0 : (hist q T alive)[v]! = 0
      · have hcnt := hist_zero q T alive v hvq h0
        have hrest : check target rest alive = true := by
          rcases hc2 with hall | hrest
          · exact absurd h0 (by simpa using hall v hvq)
          · exact hrest
        have := ih alive hwf' hrest r
        have hf : alive.toList.filter (good ((q, m, T) :: rest) r) = alive.toList.filter (good rest r) := by
          apply List.filter_congr
          intro i hi
          rw [hgood]
          have : (T[i]! != v) = true := by simpa using hcnt i hi
          rw [this, Bool.true_and]
        rw [hf]; exact this
      · have hsub := hc1 v hvq
        simp only [beq_iff_eq, h0, ite_false] at hsub
        have := ih (alive.filter (fun i => T[i]! != v)) hwf' hsub r
        rw [Array.toList_filter, List.filter_filter] at this
        have hf : alive.toList.filter (good ((q, m, T) :: rest) r)
            = alive.toList.filter (fun a => good rest r a && (T[a]! != v)) := by
          apply List.filter_congr
          intro i _
          rw [hgood, Bool.and_comm]
        rw [hf]; exact this

end Erdos10.E6.Heads

namespace Erdos10.E6.Heads

open HeadsCore

/-! ## Tables and counts -/

lemma powTab_get (Λ q x : ℕ) (hx : x < Λ) : (powTab Λ q)[x]! = 2 ^ x % q := by
  unfold powTab
  rw [getElem!_pos _ _ (by simp [Array.size_ofFn]; exact hx), Array.getElem_ofFn]

lemma tab_get (Λ q i : ℕ) (hi : i < Λ * Λ * Λ) :
    (tab Λ q)[i]! = (2 ^ (i / (Λ * Λ)) + 2 ^ (i / Λ % Λ) + 2 ^ (i % Λ)) % q := by
  have hΛ : 0 < Λ := by
    rcases Nat.eq_zero_or_pos Λ with h | h
    · subst h; simp at hi
    · exact h
  have h1 : i / (Λ * Λ) < Λ := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hΛ hΛ)]; linarith [hi, show Λ * Λ * Λ = Λ * (Λ * Λ) by ring]
  have h2 : i / Λ % Λ < Λ := Nat.mod_lt _ hΛ
  have h3 : i % Λ < Λ := Nat.mod_lt _ hΛ
  unfold tab
  simp only
  rw [getElem!_pos _ _ (by simp [Array.size_ofFn]; exact hi), Array.getElem_ofFn]
  simp only
  rw [powTab_get Λ q _ h1, powTab_get Λ q _ h2, powTab_get Λ q _ h3]
  exact Nat.ModEq.add (Nat.ModEq.add (Nat.mod_modEq _ _) (Nat.mod_modEq _ _)) (Nat.mod_modEq _ _)

lemma tab_size (Λ q : ℕ) : (tab Λ q).size = Λ * Λ * Λ := by
  unfold tab; simp [Array.size_ofFn]

lemma tab_lt (Λ q j : ℕ) (hq : 0 < q) : (tab Λ q)[j]! < q := by
  by_cases hj : j < Λ * Λ * Λ
  · rw [tab_get Λ q j hj]; exact Nat.mod_lt _ hq
  · rw [getElem!_neg _ _ (by rw [tab_size]; exact hj)]; exact hq

lemma tabs_WF (Λ M : ℕ) (hM : 0 < M) (ps : List ℕ) (hps : ∀ q ∈ ps, 0 < q) : WF (tabs Λ M ps) := by
  intro qt hqt
  unfold tabs at hqt
  rw [List.mem_map] at hqt
  obtain ⟨q, hq, rfl⟩ := hqt
  exact ⟨hps q hq, lt_min (hps q hq) hM⟩

/-- The survivor count of the paper. -/
def specCount (Λ : ℕ) (S : Finset ℕ) (r : ℕ → ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin Λ × Fin Λ × Fin Λ)).filter fun t =>
    ∀ q ∈ S, (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q).card

lemma length_filter_range (N : ℕ) (p : ℕ → Bool) :
    ((List.range N).filter p).length = ((Finset.range N).filter (fun i => p i = true)).card := by
  rw [Finset.card_def, Finset.filter_val]
  simp [Finset.range_val, Multiset.range]

lemma enc_lt {Λ : ℕ} (x y z : Fin Λ) : (x.val * Λ + y.val) * Λ + z.val < Λ * Λ * Λ := by
  have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
  have h1 : x.val * Λ + y.val < Λ * Λ := by nlinarith
  nlinarith

lemma enc_dec {Λ : ℕ} (x y z : Fin Λ) :
    ((x.val * Λ + y.val) * Λ + z.val) / (Λ * Λ) = x.val ∧
    ((x.val * Λ + y.val) * Λ + z.val) / Λ % Λ = y.val ∧
    ((x.val * Λ + y.val) * Λ + z.val) % Λ = z.val := by
  have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
  have hΛ : 0 < Λ := by omega
  have e1 : ((x.val * Λ + y.val) * Λ + z.val) / Λ = x.val * Λ + y.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hΛ, Nat.div_eq_of_lt hz, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.div_div_eq_div_mul, e1, Nat.add_comm, Nat.add_mul_div_right _ _ hΛ, Nat.div_eq_of_lt hy, zero_add]
  · rw [e1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz]

lemma dec_enc {Λ : ℕ} (i : ℕ) (hΛ : 0 < Λ) : (i / (Λ * Λ) * Λ + i / Λ % Λ) * Λ + i % Λ = i := by
  have h1 : i / (Λ * Λ) * Λ + i / Λ % Λ = i / Λ := by
    rw [← Nat.div_div_eq_div_mul]
    have := Nat.div_add_mod (i / Λ) Λ
    linarith [mul_comm (i / Λ / Λ) Λ]
  rw [h1]
  have := Nat.div_add_mod i Λ
  linarith [mul_comm (i / Λ) Λ]

/-- **The count over the tables is the survivor count of the paper.** -/
theorem count_eq (Λ M : ℕ) (hΛ : 0 < Λ) (ps : List ℕ) (r : ℕ → ℕ) :
    ((Array.range (Λ * Λ * Λ)).toList.filter (good (tabs Λ M ps) r)).length = specCount Λ ps.toFinset r := by
  classical
  rw [Array.toList_range, length_filter_range]
  unfold specCount
  symm
  apply Finset.card_bij (fun t _ => (t.1.val * Λ + t.2.1.val) * Λ + t.2.2.val)
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_range.2 (enc_lt _ _ _), ?_⟩
    obtain ⟨d1, d2, d3⟩ := enc_dec t.1 t.2.1 t.2.2
    unfold good tabs
    rw [List.all_map, List.all_eq_true]
    intro q hq
    simp only [Function.comp, bne_iff_ne, ne_eq]
    rw [tab_get Λ q _ (enc_lt _ _ _), d1, d2, d3]
    exact ht.2 q (List.mem_toFinset.2 hq)
  · intro t₁ _ t₂ _ h
    obtain ⟨a1, a2, a3⟩ := enc_dec t₁.1 t₁.2.1 t₁.2.2
    obtain ⟨b1, b2, b3⟩ := enc_dec t₂.1 t₂.2.1 t₂.2.2
    rw [h] at a1 a2 a3
    ext
    · exact a1.symm.trans b1
    · exact a2.symm.trans b2
    · exact a3.symm.trans b3
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have h1 : i / (Λ * Λ) < Λ := by
      rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hΛ hΛ)]; linarith [hi.1, show Λ * Λ * Λ = Λ * (Λ * Λ) by ring]
    refine ⟨(⟨i / (Λ * Λ), h1⟩, ⟨i / Λ % Λ, Nat.mod_lt _ hΛ⟩, ⟨i % Λ, Nat.mod_lt _ hΛ⟩), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun q hq => ?_⟩
      have h2 := hi.2
      unfold good tabs at h2
      rw [List.all_map, List.all_eq_true] at h2
      have h3 := h2 q (List.mem_toFinset.1 hq)
      simp only [Function.comp, bne_iff_ne, ne_eq] at h3
      rw [tab_get Λ q _ hi.1] at h3
      exact h3
    · exact dec_enc i hΛ

end Erdos10.E6.Heads

namespace Erdos10.E6.Heads

open HeadsCore

/-! ## Compression of very large primes -/

lemma strictMono_arr (D : Array ℕ) (hinc : ∀ j < D.size - 1, D[j]! < D[j + 1]!) :
    ∀ k j, j < k → k < D.size → D[j]! < D[k]! := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj hk
    have h1 : D[k]! < D[k + 1]! := hinc k (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact lt_trans (ih j h (by omega)) h1
    · subst h; exact h1

lemma inj_arr (D : Array ℕ) (hinc : ∀ j < D.size - 1, D[j]! < D[j + 1]!) (a b : ℕ) (ha : a < D.size)
    (hb : b < D.size) (h : D[a]! = D[b]!) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (ne_of_lt (strictMono_arr D hinc b a hab hb))
  · exact hab
  · exact absurd h.symm (ne_of_lt (strictMono_arr D hinc a b hab ha))

lemma verifyComp_spec (T D T' : Array ℕ) (hv : verifyComp T D T' = true) :
    0 < D.size ∧ (∀ i < T.size, T'[i]! < D.size ∧ D[T'[i]!]! = T[i]!) ∧
      (∀ j < D.size - 1, D[j]! < D[j + 1]!) := by
  unfold verifyComp at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hv
  obtain ⟨⟨⟨hpos, _⟩, hall⟩, hinc⟩ := hv
  exact ⟨hpos, fun i hi => hall i hi, hinc⟩

lemma relabel (T D T' : Array ℕ) (hv : verifyComp T D T' = true) (c : ℕ) :
    ∃ c' : ℕ, c' ≤ D.size ∧ ∀ i < T.size, (T'[i]! != c') = (T[i]! != c) := by
  classical
  obtain ⟨hpos, hall, hinc⟩ := verifyComp_spec T D T' hv
  by_cases hex : ∃ j < T.size, T[j]! = c
  · obtain ⟨j, hj, hjc⟩ := hex
    refine ⟨T'[j]!, (hall j hj).1.le, fun i hi => ?_⟩
    have hiff : T'[i]! = T'[j]! ↔ T[i]! = c := by
      constructor
      · intro h; rw [← (hall i hi).2, h, (hall j hj).2, hjc]
      · intro h
        apply inj_arr D hinc _ _ (hall i hi).1 (hall j hj).1
        rw [(hall i hi).2, (hall j hj).2, h, hjc]
    by_cases h1 : T[i]! = c
    · simp [h1, hiff.2 h1]
    · have h2 : T'[i]! ≠ T'[j]! := fun h => h1 (hiff.1 h)
      rw [bne_iff_ne.2 h2, bne_iff_ne.2 h1]
  · push_neg at hex
    refine ⟨D.size, le_refl _, fun i hi => ?_⟩
    have h1 : T'[i]! ≠ D.size := ne_of_lt (hall i hi).1
    have h2 : T[i]! ≠ c := hex i hi
    rw [bne_iff_ne.2 h1, bne_iff_ne.2 h2]

lemma all_congr' {α : Type*} (l : List α) (F G : α → Bool) (h : ∀ q ∈ l, F q = G q) : l.all F = l.all G := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons]
    rw [h a (List.mem_cons_self), ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

lemma tabsC_WF (Λ cap : ℕ) (ps : List ℕ) (hps : ∀ q ∈ ps, 0 < q) (hv : verifyAll Λ cap ps = true) :
    WF (tabsC Λ cap ps) := by
  intro qt hqt
  unfold tabsC at hqt
  rw [List.mem_map] at hqt
  obtain ⟨q, hq, rfl⟩ := hqt
  unfold verifyAll at hv
  rw [List.all_eq_true] at hv
  have hvq := hv q hq
  split_ifs with hcap
  · exact ⟨hps q hq, hps q hq⟩
  · simp only [hcap, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hvq
    exact ⟨hps q hq, (verifyComp_spec _ _ _ hvq.1.1).1⟩

theorem transfer (Λ cap : ℕ) (ps : List ℕ) (hv : verifyAll Λ cap ps = true) (r : ℕ → ℕ) :
    ∃ r' : ℕ → ℕ, ∀ i < Λ * Λ * Λ, good (tabsC Λ cap ps) r' i = good (tabs Λ cap ps) r i := by
  classical
  unfold verifyAll at hv
  rw [List.all_eq_true] at hv
  have hrel : ∀ q, ∃ c' : ℕ, (q ∈ ps → ¬ q ≤ cap →
      c' < q ∧ ∀ i < Λ * Λ * Λ, ((compress (tab Λ q)).2[i]! != c') = ((tab Λ q)[i]! != r q % q)) := by
    intro q
    by_cases h : q ∈ ps ∧ ¬ q ≤ cap
    · have hvq := hv q h.1
      simp only [h.2, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hvq
      obtain ⟨⟨hcomp, hlt⟩, hsize⟩ := hvq
      obtain ⟨c', hc'le, hc'⟩ := relabel _ _ _ hcomp (r q % q)
      refine ⟨c', fun _ _ => ⟨lt_of_le_of_lt hc'le hlt, fun i hi => hc' i (by rw [hsize]; exact hi)⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c hc using hrel
  refine ⟨fun q => if q ≤ cap then r q else c q, fun i hi => ?_⟩
  unfold good tabsC tabs
  rw [List.all_map, List.all_map]
  apply all_congr'
  intro q hq
  simp only [Function.comp]
  split_ifs with hcap
  · simp [hcap]
  · simp only [hcap, ite_false]
    obtain ⟨hlt, hc'⟩ := hc q hq hcap
    rw [Nat.mod_eq_of_lt hlt]
    exact hc' i hi

end Erdos10.E6.Heads

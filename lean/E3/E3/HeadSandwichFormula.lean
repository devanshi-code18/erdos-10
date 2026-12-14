import E3.HeadSandwichCode
import E3.HeadSandwichDNF
import E3.HeadSandwichSize

/-! # The Boolean DNF for the union of the forbidden head events -/

namespace E3.HeadSandwich

open Finset
open E3.HeadSandwichDNF (SatisfiesDNF conjoin disjoin satisfies_conjoin satisfies_disjoin
  card_conjoin_le card_disjoin_le)

/-- The blocks of the head period whose primes divide this order. -/
def blocksFor (K M d : ℕ) : Finset (HeadBlock K M) :=
  univ.filter (fun i => i.2.val ∈ d.primeFactors)

lemma mem_blocksFor {K M d : ℕ} {i : HeadBlock K M} :
    i ∈ blocksFor K M d ↔ i.2.val ∈ d.primeFactors := by simp [blocksFor]

lemma card_blocksFor_le (K M d : ℕ) : (blocksFor K M d).card ≤ K * d.primeFactors.card := by
  classical
  let F : (blocksFor K M d) → Fin K × {p : ℕ // p ∈ d.primeFactors} :=
    fun i => (i.val.1, ⟨i.val.2.val, mem_blocksFor.mp i.property⟩)
  have hinj : Function.Injective F := by
    intro i j h
    have h1' := congrArg (fun v : Fin K × {p : ℕ // p ∈ d.primeFactors} => v.1) h
    have h1 : i.val.1 = j.val.1 := h1'
    have h2' := congrArg (fun v : Fin K × {p : ℕ // p ∈ d.primeFactors} => v.2.val) h
    have h2 : i.val.2.val = j.val.2.val := h2'
    exact Subtype.ext (Prod.ext h1 (Subtype.ext h2))
  have h := Fintype.card_le_of_injective F hinj
  simpa [Fintype.card_prod] using h

lemma eq_mod_of_pow_components (d : ℕ) (hd : 0 < d) (x y : ℕ)
    (h : ∀ p ∈ d.primeFactors, x % p ^ d.factorization p = y % p ^ d.factorization p) :
    x % d = y % d := by
  have he : (x : ZMod d) = (y : ZMod d) := by
    apply (ZMod.equivPi d hd.ne').injective
    funext p
    rw [equivPi_natCast, equivPi_natCast]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (h p.val p.property)
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 he

lemma headPoints_prefix {K M d : ℕ} (hM : 0 < M) (hd : 0 < d) (hdM : d ∣ M)
    (i : HeadBlock K M) (a : Fin K → ℕ) :
    (headPoints a i).val % i.2.val ^ d.factorization i.2.val =
      a i.1 % i.2.val ^ d.factorization i.2.val := by
  apply Nat.mod_mod_of_dvd
  exact Nat.ordProj_dvd_ordProj_of_dvd hM.ne' hdM _

lemma tuples_mod_iff_prefixes {K M d : ℕ} (hM : 0 < M) (hd : 0 < d) (hdM : d ∣ M)
    (a b : Fin K → ℕ) :
    (∀ j, a j % d = b j % d) ↔
    (∀ i ∈ blocksFor K M d,
      (headPoints a i).val % i.2.val ^ d.factorization i.2.val =
        (headPoints b i).val % i.2.val ^ d.factorization i.2.val) := by
  constructor
  · intro h i _
    rw [headPoints_prefix hM hd hdM, headPoints_prefix hM hd hdM]
    have hd' : i.2.val ^ d.factorization i.2.val ∣ d := Nat.ordProj_dvd _ _
    rw [← Nat.mod_mod_of_dvd (a i.1) hd', ← Nat.mod_mod_of_dvd (b i.1) hd', h i.1]
  · intro h j
    apply eq_mod_of_pow_components d hd
    intro p hp
    let i : HeadBlock K M := (j, ⟨p, Nat.primeFactors_mono hdM hM.ne' hp⟩)
    have hi := h i (mem_blocksFor.mpr hp)
    rw [headPoints_prefix hM hd hdM, headPoints_prefix hM hd hdM] at hi
    exact hi

/-- Decode an entire Boolean word to least complete representatives. -/
noncomputable def decodeTuple (K M : ℕ) (hM : 0 < M) (x : Bits (BitPositions (headWords K M))) :
    Fin K → ℕ := fun j => (((headEquiv K M hM).symm (fun i => headDecode K M i (words x i))) j : ℕ)

lemma headPoints_decodeTuple {K M : ℕ} (hM : 0 < M) (x : Bits (BitPositions (headWords K M))) :
    headPoints (decodeTuple K M hM x) = fun i => headDecode K M i (words x i) := by
  let w : BlockPoints (@blockD K M) := fun i => headDecode K M i (words x i)
  let a := (headEquiv K M hM).symm w
  change headPoints (fun j => (a j : ℕ)) = w
  rw [← headEquiv_eq_headPoints K M hM a]
  exact (headEquiv K M hM).apply_symm_apply w

/-- A clause list of bounded size for equality of the decoded tuple to a prescribed tuple
modulo any given divisor of the common head period. -/
lemma exists_tuple_formula {K M d B : ℕ} (hM : 0 < M) (hd : 0 < d) (hdM : d ∣ M)
    (hB0 : 1 ≤ B) (hB : ∀ i : HeadBlock K M, (headWords K M i + 1) ^ 2 ≤ B)
    (u : Fin K → ℕ) :
    ∃ A : DNF (BitPositions (headWords K M)), A.card ≤ B ^ (K * d.primeFactors.card) ∧
      ∀ x, SatisfiesDNF x A ↔ ∀ j, decodeTuple K M hM x j % d = u j % d := by
  classical
  have hloc (i : HeadBlock K M) :
      ∃ A : DNF (Fin (headWords K M i)), A.card ≤ (headWords K M i + 1) ^ 2 ∧
      ∀ w, ((headDecode K M i w).val % i.2.val ^ d.factorization i.2.val =
        (headPoints u i).val % i.2.val ^ d.factorization i.2.val) ↔ SatisfiesDNF w A := by
    exact headDecode_prefix_clause i (headPoints u i) _
      ((Nat.factorization_le_iff_dvd hd.ne' hM.ne').2 hdM _)
  choose loc hlocSize hlocLaw using hloc
  let reidx (i : HeadBlock K M) : DNF (BitPositions (headWords K M)) :=
    (loc i).image (E3.HeadSandwichInterval.reindexClause (fun j => ⟨i,j⟩))
  have hsize : ∀ i, (reidx i).card ≤ B := fun i =>
    Finset.card_image_le.trans ((hlocSize i).trans (hB i))
  have hri (i : HeadBlock K M) (x : Bits (BitPositions (headWords K M))) :
      SatisfiesDNF x (reidx i) ↔ SatisfiesDNF (words x i) (loc i) := by
    unfold reidx E3.HeadSandwichDNF.SatisfiesDNF E3.HeadSandwichDNF.Satisfies
    rw [Finset.exists_mem_image]
    have he (C : Finset (Fin (headWords K M i) × Bool)) :
        (∀ p ∈ E3.HeadSandwichInterval.reindexClause (fun j => (⟨i,j⟩ : BitPositions (headWords K M))) C,
          x p.1 = p.2) ↔ ∀ p ∈ C, words x i p.1 = p.2 :=
      E3.HeadSandwichInterval.satisfies_reindexClause (fun j : Fin (headWords K M i) =>
        (⟨i,j⟩ : BitPositions (headWords K M))) x C
    exact ⟨fun ⟨C,hC,hx⟩ => ⟨C,hC,(he C).1 hx⟩, fun ⟨C,hC,hx⟩ => ⟨C,hC,(he C).2 hx⟩⟩
  refine ⟨conjoin (blocksFor K M d) reidx, ?_, fun x => ?_⟩
  · calc
      _ ≤ ∏ i ∈ blocksFor K M d, (reidx i).card := card_conjoin_le _ _
      _ ≤ ∏ _i ∈ blocksFor K M d, B := prod_le_prod' (fun i _ => hsize i)
      _ = B ^ (blocksFor K M d).card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ hB0 (card_blocksFor_le K M d)
  · rw [satisfies_conjoin]
    simp_rw [hri, ← hlocLaw]
    rw [tuples_mod_iff_prefixes hM hd hdM, headPoints_decodeTuple]

/-- Each head test needs at most `d^K B^(K ω(d))` terms, uniformly in its target. -/
lemma exists_hit_formula {K M p B : ℕ} (hM : 0 < M) (hp : p.Prime) (hp2 : p ≠ 2)
    (hdM : ord2 p ∣ M) (hB0 : 1 ≤ B) (hB : ∀ i : HeadBlock K M, (headWords K M i + 1) ^ 2 ≤ B)
    (t : ℕ → ℕ) :
    ∃ A : DNF (BitPositions (headWords K M)),
      A.card ≤ ord2 p ^ K * B ^ (K * (ord2 p).primeFactors.card) ∧
      ∀ x, SatisfiesDNF x A ↔ hit p t (decodeTuple K M hM x) := by
  classical
  let d := ord2 p
  have hd : 0 < d := ord2_pos' hp hp2
  let R := (univ : Finset (Fin K → Fin d)).filter (fun u => hit p t (fun j => u j))
  have hf (u : Fin K → Fin d) := exists_tuple_formula hM hd hdM hB0 hB (fun j => (u j : ℕ))
  choose F hFsize hFeval using hf
  refine ⟨disjoin R F, ?_, fun x => ?_⟩
  · calc
      _ ≤ ∑ u ∈ R, (F u).card := card_disjoin_le _ _
      _ ≤ ∑ _u ∈ R, B ^ (K * d.primeFactors.card) := sum_le_sum (fun u _ => hFsize u)
      _ = R.card * B ^ (K * d.primeFactors.card) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        have ht := Finset.card_filter_le (s := (univ : Finset (Fin K → Fin d))) (fun u => hit p t (fun j => u j))
        simpa [R, Fintype.card_fun, d] using ht
  · rw [satisfies_disjoin]
    simp_rw [hFeval]
    constructor
    · rintro ⟨u, hu, hux⟩
      have hh := (mem_filter.mp hu).2
      exact (hit_congr_of_ord_dvd (dvd_refl (ord2 p)) _ _ hux (t p)).2 hh
    · intro hx
      let u : Fin K → Fin d := fun j => ⟨decodeTuple K M hM x j % d, Nat.mod_lt _ hd⟩
      have hu : ∀ j, decodeTuple K M hM x j % d = (u j : ℕ) % d := fun j => by
        change _ = (_ % d) % d
        rw [Nat.mod_mod]
      exact ⟨u, mem_filter.mpr ⟨mem_univ _, (hit_congr_of_ord_dvd (dvd_refl (ord2 p)) _ _ hu (t p)).1 hx⟩, hu⟩

/-- DNF coding every forbidden head event. -/
theorem exists_head_formula {K M B : ℕ} (hM : 0 < M) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ ord2 p ∣ M)
    (hB0 : 1 ≤ B) (hB : ∀ i : HeadBlock K M, (headWords K M i + 1) ^ 2 ≤ B) (t : ℕ → ℕ) :
    ∃ A : DNF (BitPositions (headWords K M)),
      A.card ≤ ∑ p ∈ P, ord2 p ^ K * B ^ (K * (ord2 p).primeFactors.card) ∧
      ∀ x, 1 - dnfValue A x = avoidI P t (decodeTuple K M hM x) := by
  classical
  have hp (p : P) := exists_hit_formula hM (hP p p.property).1 (hP p p.property).2.1
    (hP p p.property).2.2 hB0 hB t
  choose F hFc hFx using hp
  refine ⟨disjoin P.attach F, ?_, fun x => ?_⟩
  · exact (card_disjoin_le _ _).trans (by
      rw [← Finset.sum_attach P]
      exact sum_le_sum (fun p _ => hFc p))
  · unfold dnfValue
    rw [avoidI_eq_ite]
    have hh : SatisfiesDNF x (disjoin P.attach F) ↔ ¬ avoid P t (decodeTuple K M hM x) := by
      rw [satisfies_disjoin]
      simp only [hFx, Finset.mem_attach, true_and, avoid, hit]
      push Not
      exact ⟨fun ⟨p,hp⟩ => ⟨p, p.property, hp⟩, fun ⟨p,hp,he⟩ => ⟨⟨p,hp⟩, he⟩⟩
    have heq : (∃ a ∈ disjoin P.attach F, ∀ i ∈ a, x i.1 = i.2) ↔
        ¬ avoid P t (decodeTuple K M hM x) := hh
    by_cases hv : avoid P t (decodeTuple K M hM x)
    · rw [if_neg (fun h => (heq.mp h) hv), if_pos hv]; norm_num
    · rw [if_pos (heq.mpr hv), if_neg hv]; norm_num

end E3.HeadSandwich

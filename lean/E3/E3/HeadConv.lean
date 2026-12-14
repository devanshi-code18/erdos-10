import E3.HeadLowerStep
import E3.NCKMertens

/-!
# Theorem 10.20: conversions between moduli, atom bounds for `hitProb`, touching weights
-/

namespace E3

open Finset Real

/-- The avoidance predicate on least residues. -/
def avoidPred {K : ℕ} (S : Finset ℕ) (t : ℕ → ℕ) (x : Fin K → ℕ) : Prop :=
  ∀ p ∈ S, (∑ i, 2 ^ x i) % p ≠ t p % p

instance {K : ℕ} (S : Finset ℕ) (t : ℕ → ℕ) : DecidablePred (avoidPred (K := K) S t) := by
  unfold avoidPred; infer_instance

lemma sum_pow_mod_congr {K : ℕ} (p d : ℕ) (hd : ord2 p ∣ d) (x y : Fin K → ℕ)
    (hxy : ∀ i, x i % d = y i % d) : (∑ i, 2 ^ x i) % p = (∑ i, 2 ^ y i) % p := by
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (s := univ) (f := fun i => 2 ^ y i)]
  congr 1
  refine sum_congr rfl (fun i _ => pow_mod_ord _ _ ?_)
  exact (Nat.mod_mod_of_dvd _ hd).symm.trans ((congrArg (· % ord2 p) (hxy i)).trans (Nat.mod_mod_of_dvd _ hd))

lemma ord2_dvd_lcmOrd {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) : ord2 p ∣ lcmOrd S :=
  Finset.dvd_lcm hp

/-- `U(G_S)` computed at any multiple `M` of `lcm ord`. -/
lemma avoid_count_eq (K M : ℕ) [NeZero M] (S : Finset ℕ) (t : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (hdvd : lcmOrd S ∣ M) :
    ((univ.filter (avoidC (K := K) (M := M) S t)).card : ℝ) / (M : ℝ) ^ K = headProb K S t := by
  have hL := lcmOrd_pos S hS
  haveI : NeZero (lcmOrd S) := ⟨hL.ne'⟩
  have hE : ∀ x y : Fin K → ℕ, (∀ i, x i % lcmOrd S = y i % lcmOrd S) →
      (avoidPred S t x ↔ avoidPred S t y) := by
    intro x y hxy
    unfold avoidPred
    constructor
    · intro h p hp; rw [← sum_pow_mod_congr p _ (ord2_dvd_lcmOrd hp) x y hxy]; exact h p hp
    · intro h p hp; rw [sum_pow_mod_congr p _ (ord2_dvd_lcmOrd hp) x y hxy]; exact h p hp
  have hlift := count_lift K (lcmOrd S) M hdvd (avoidPred S t) hE
  have h1 : univ.filter (avoidC (K := K) (M := M) S t)
      = univ.filter (fun a : Cplx K M => avoidPred S t (fun i => (a i).val)) := by
    ext a; simp only [mem_filter, mem_univ, true_and, avoidC, avoidPred, hitC]
  have h2 : completeAvoid K (lcmOrd S) S t
      = (univ.filter (fun b : Cplx K (lcmOrd S) => avoidPred S t (fun i => (b i).val))).card := by
    unfold completeAvoid
    rw [← card_fin_eq_cplx]
    rfl
  unfold headProb
  rw [h1, h2]
  have hM : (0 : ℝ) < (M : ℝ) ^ K := by have := Nat.pos_of_ne_zero (NeZero.ne M); positivity
  have hLR : (0 : ℝ) < (lcmOrd S : ℝ) ^ K := by positivity
  rw [div_eq_div_iff hM.ne' hLR.ne']
  linarith

/-- `U(B_q)` computed at any multiple `M` of `ord_q 2`. -/
lemma hit_count_eq (K M : ℕ) [NeZero M] (q : ℕ) (t : ℕ → ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hdvd : ord2 q ∣ M) :
    ((univ.filter (hitC (K := K) (M := M) q t)).card : ℝ) / (M : ℝ) ^ K = hitProb K q t := by
  have hd := ord2_pos' hq hq2
  haveI : NeZero (ord2 q) := ⟨hd.ne'⟩
  set E : (Fin K → ℕ) → Prop := fun x => (∑ i, 2 ^ x i) % q = t q % q with hEdef
  have hE : ∀ x y : Fin K → ℕ, (∀ i, x i % ord2 q = y i % ord2 q) → (E x ↔ E y) := by
    intro x y hxy
    simp only [hEdef]
    rw [sum_pow_mod_congr q _ dvd_rfl x y hxy]
  have hlift := count_lift K (ord2 q) M hdvd E hE
  have h1 : univ.filter (hitC (K := K) (M := M) q t) = univ.filter (fun a : Cplx K M => E (fun i => (a i).val)) := by
    ext a; simp only [mem_filter, mem_univ, true_and, hitC, hEdef]
  have h2 : (univ.filter (fun c : Fin K → Fin (ord2 q) => (∑ i, 2 ^ (c i : ℕ)) % q = t q % q)).card
      = (univ.filter (fun b : Cplx K (ord2 q) => E (fun i => (b i).val))).card :=
    card_fin_eq_cplx K (ord2 q) E
  unfold hitProb
  rw [h1, h2]
  have hM : (0 : ℝ) < (M : ℝ) ^ K := by have := Nat.pos_of_ne_zero (NeZero.ne M); positivity
  have hLR : (0 : ℝ) < (ord2 q : ℝ) ^ K := by positivity
  rw [div_eq_div_iff hM.ne' hLR.ne']
  linarith

/-- Atom bound for one test in the complete model. -/
lemma hitProb_le_atom (hAtom : AtomLemma) (A : ℝ) (hA : 2 < A) :
    ∃ (K_A : ℕ) (C_A : ℝ), ∀ K : ℕ, K_A ≤ K → Even K → ∀ (q : ℕ) (t : ℕ → ℕ), q.Prime → q ≠ 2 →
      2 ≤ ord2 q → hitProb K q t ≤ 1 / q + C_A * (ord2 q : ℝ) ^ (-A) := by
  obtain ⟨K_A, C_A, hKA, hat⟩ := hAtom A hA
  refine ⟨K_A, C_A, fun K hK hKe q t hq hq2 hd2 => ?_⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hres := card_res_hit_le K q hq hq2 t
  set d := ord2 q with hd
  have hdpos : 0 < d := by omega
  set u := ZMod.unitOfCoprime 2 ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2))
  have hu : ((u : (ZMod q)ˣ) : ZMod q) = 2 := by simp [u]
  have hord : orderOf u = d := by rw [hd]; unfold ord2; rw [← hu, orderOf_units]
  have hcardG : Nat.card (Subgroup.zpowers u) = d := by rw [Nat.card_zpowers, hord]
  have hAt := (hat q hq hq2 (Subgroup.zpowers u) (by rw [hcardG]; exact hd2) K hK hKe
    (fun _ => 1) (t q : ZMod q)).1
  rw [hcardG] at hAt
  have hdR : (0 : ℝ) < (d : ℝ) ^ K := by positivity
  have hfin : (univ.filter (fun c : Fin K → Fin d => (∑ i, 2 ^ (c i : ℕ)) % q = t q % q)).card
      = ((resTuples K d).filter (hit q t)).card := by
    refine Finset.card_bij (fun c _ => fun i => (c i : ℕ)) ?_ ?_ ?_
    · intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc
      simp only [mem_filter, resTuples, Fintype.mem_piFinset, mem_range, hit]
      exact ⟨fun i => (c i).isLt, hc⟩
    · intro c _ c' _ h; funext i; exact Fin.ext (congrFun h i)
    · intro x hx
      simp only [mem_filter, resTuples, Fintype.mem_piFinset, mem_range, hit] at hx
      exact ⟨fun i => ⟨x i, hx.1 i⟩, by simpa using hx.2, rfl⟩
  unfold hitProb
  rw [← hd, hfin, div_le_iff₀ hdR]
  have := (div_le_iff₀ hdR).1 hAt
  have hres' := (Nat.cast_le (α := ℝ)).2 hres
  calc _ ≤ _ := hres'
    _ ≤ (1 / q + C_A * (d : ℝ) ^ (-A)) * (d : ℝ) ^ K := this

end E3

import E7.Vendor.HeadsBB

/-!
# Paper Corollary 10.7 `cor:barriers-heads`, the cases `Λ ≥ 48`

For `Λ` and the head primes `S_Λ` (all primes `q` with `ord_q(2) ∣ Λ`, `head_primes_*`), every choice
of residues `r q` leaves at least `m_Λ` of the `Λ³` ordered triples `t ∈ (ℤ/Λ)³` with
`2^{t₁} + 2^{t₂} + 2^{t₃} ≢ r q (mod q)` for all `q ∈ S_Λ`, and `m_Λ` is attained (the table of
the corollary). (`2^t mod q` depends only on `t mod Λ`, since `ord_q(2) ∣ Λ`.)

Method: the branch and bound `HeadsCore.check` (residue choices split prime by prime, nodes closed
by the union bound `#alive − ∑_{remaining q} maxkill_q(alive) ≥ m_Λ`), proved sound in
`E2/HeadsBB.lean` (`check_sound`, `count_eq`), and run by `native_decide` on the compiled module
`HeadsCore` (`cert_*`). The attaining residues come from F3's solver (`phase3/F3/heads/hm_L*.txt`),
completed at the large primes by an exact search.
-/

namespace Erdos10.E6.Heads

open HeadsCore

/-! ## Head primes -/

lemma prime_dvd_prod_iff (q : ℕ) (hq : q.Prime) :
    ∀ L : List ℕ, (∀ p ∈ L, p.Prime) → (q ∣ L.prod ↔ q ∈ L)
  | [], _ => by simp [hq.ne_one, Nat.dvd_one]
  | p :: L, hL => by
    rw [List.prod_cons, List.mem_cons]
    have hp : p.Prime := hL p (List.mem_cons_self)
    rw [Nat.Prime.dvd_mul hq, Nat.prime_dvd_prime_iff_eq hq hp,
      prime_dvd_prod_iff q hq L (fun x hx => hL x (List.mem_cons_of_mem _ hx))]

lemma ord_dvd_iff (q Λ : ℕ) : orderOf (2 : ZMod q) ∣ Λ ↔ q ∣ 2 ^ Λ - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one]
  have : ((2 : ZMod q) ^ Λ = 1) ↔ (((2 ^ Λ : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q)) := by push_cast; rfl
  rw [this, ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h; exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp h.symm
  · intro h; exact ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr h).symm

/-! ## From a certificate to the corollary -/

/-- A successful branch and bound plus an attaining residue choice give the exact minimum. -/
theorem heads_of_cert (Λ M target : ℕ) (hΛ : 0 < Λ) (hM : 0 < M) (ps : List ℕ) (hps : ∀ q ∈ ps, 0 < q)
    (S : Finset ℕ) (hS : S = ps.toFinset)
    (hc : check target (tabs Λ M ps) (Array.range (Λ * Λ * Λ)) = true) (r₀ : ℕ → ℕ)
    (ha : ((Array.range (Λ * Λ * Λ)).toList.filter (good (tabs Λ M ps) r₀)).length = target) :
    (∀ r : ℕ → ℕ, target ≤ specCount Λ S r) ∧ ∃ r : ℕ → ℕ, specCount Λ S r = target := by
  subst hS
  refine ⟨fun r => ?_, ⟨r₀, ?_⟩⟩
  · have h := check_sound target (tabs Λ M ps) (Array.range (Λ * Λ * Λ)) (tabs_WF Λ M hM ps hps) hc r
    rwa [count_eq Λ M hΛ ps r] at h
  · rw [← count_eq Λ M hΛ ps r₀]; exact ha

/-- With compression of the primes above `cap`. -/
theorem heads_of_certC (Λ cap target : ℕ) (hΛ : 0 < Λ) (ps : List ℕ) (hps : ∀ q ∈ ps, 0 < q)
    (S : Finset ℕ) (hS : S = ps.toFinset)
    (hc : check target (tabsC Λ cap ps) (Array.range (Λ * Λ * Λ)) = true) (hv : verifyAll Λ cap ps = true)
    (r₀ : ℕ → ℕ) (ha : ((Array.range (Λ * Λ * Λ)).toList.filter (good (tabs Λ cap ps) r₀)).length = target) :
    (∀ r : ℕ → ℕ, target ≤ specCount Λ S r) ∧ ∃ r : ℕ → ℕ, specCount Λ S r = target := by
  subst hS
  refine ⟨fun r => ?_, ⟨r₀, ?_⟩⟩
  · obtain ⟨r', hr'⟩ := transfer Λ cap ps hv r
    have h := check_sound target (tabsC Λ cap ps) (Array.range (Λ * Λ * Λ)) (tabsC_WF Λ cap ps hps hv) hc r'
    have hf : (Array.range (Λ * Λ * Λ)).toList.filter (good (tabsC Λ cap ps) r')
        = (Array.range (Λ * Λ * Λ)).toList.filter (good (tabs Λ cap ps) r) := by
      apply List.filter_congr
      intro i hi
      rw [Array.toList_range, List.mem_range] at hi
      exact hr' i hi
    rw [hf, count_eq Λ cap hΛ ps r] at h
    exact h
  · rw [← count_eq Λ cap hΛ ps r₀]; exact ha

/-- Compression threshold: primes above it are relabelled by ranks (bound only, no splitting). -/
def capM : ℕ := 100000

/-! ## `Λ = 48` -/

/-- Head primes for `Λ = 48`, in the order used by the branch and bound. -/
def ps48 : List ℕ := [3, 5, 7, 13, 17, 241, 97, 257, 673]

theorem head_primes_48 (q : ℕ) (hq : q.Prime) :
    orderOf (2 : ZMod q) ∣ 48 ↔ q ∈ ({3, 5, 7, 13, 17, 97, 241, 257, 673} : Finset ℕ) := by
  rw [ord_dvd_iff, show 2 ^ 48 - 1 = [3, 3, 5, 7, 13, 17, 97, 241, 257, 673].prod by norm_num,
    prime_dvd_prod_iff q hq _ (by simp only [List.forall_mem_cons]; norm_num)]
  simp

theorem cert_48 : check 30946 (tabsC 48 capM ps48) (Array.range (48 * 48 * 48)) = true := by
  native_decide

theorem verify_48 : verifyAll 48 capM ps48 = true := by
  native_decide

/-- Attaining residues. -/
def r48 (q : ℕ) : ℕ :=
  if q = 3 then 1 else if q = 5 then 1 else if q = 7 then 0 else if q = 13 then 4 else if q = 17 then 1
  else if q = 241 then 240 else if q = 97 then 4 else if q = 257 then 1 else if q = 673 then 418 else 0

theorem attained_48 :
    ((Array.range (48 * 48 * 48)).toList.filter (good (tabs 48 capM ps48) r48)).length = 30946 := by
  native_decide

/-- **Corollary 10.7, `Λ = 48`**: at least `30946` of the `48³ = 110592` ordered triples survive
every choice of residues at the head primes, and `30946` is attained (`u_48 = 0.27982`). -/
theorem heads_48 :
    (∀ r : ℕ → ℕ, 30946 ≤ ((Finset.univ : Finset (Fin 48 × Fin 48 × Fin 48)).filter fun t =>
      ∀ q ∈ ({3, 5, 7, 13, 17, 97, 241, 257, 673} : Finset ℕ),
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q).card) ∧
    ∃ r : ℕ → ℕ, ((Finset.univ : Finset (Fin 48 × Fin 48 × Fin 48)).filter fun t =>
      ∀ q ∈ ({3, 5, 7, 13, 17, 97, 241, 257, 673} : Finset ℕ),
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q).card = 30946 :=
  heads_of_certC 48 capM 30946 (by norm_num) ps48 (by decide) _ (by decide) cert_48 verify_48 r48 attained_48

/-! ## `Λ = 60` -/

def ps60 : List ℕ := [3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]

theorem head_primes_60 (q : ℕ) (hq : q.Prime) :
    orderOf (2 : ZMod q) ∣ 60 ↔ q ∈ ({3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321} : Finset ℕ) := by
  rw [ord_dvd_iff, show 2 ^ 60 - 1 = [3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321].prod by norm_num,
    prime_dvd_prod_iff q hq _ (by simp only [List.forall_mem_cons]; norm_num)]
  simp

theorem cert_60 : check 56428 (tabsC 60 capM ps60) (Array.range (60 * 60 * 60)) = true := by
  native_decide

theorem verify_60 : verifyAll 60 capM ps60 = true := by
  native_decide

def r60 (q : ℕ) : ℕ :=
  if q = 3 then 1 else if q = 5 then 1 else if q = 7 then 0 else if q = 11 then 2 else if q = 13 then 4
  else if q = 31 then 26 else if q = 41 then 23 else if q = 61 then 59 else if q = 151 then 74
  else if q = 331 then 128 else if q = 1321 then 1305 else 0

theorem attained_60 :
    ((Array.range (60 * 60 * 60)).toList.filter (good (tabs 60 capM ps60) r60)).length = 56428 := by
  native_decide

/-- **Corollary 10.7, `Λ = 60`**: minimum `56428/216000` (`u_60 = 0.26124`). -/
theorem heads_60 :
    (∀ r : ℕ → ℕ, 56428 ≤ ((Finset.univ : Finset (Fin 60 × Fin 60 × Fin 60)).filter fun t =>
      ∀ q ∈ ({3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321} : Finset ℕ),
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q).card) ∧
    ∃ r : ℕ → ℕ, ((Finset.univ : Finset (Fin 60 × Fin 60 × Fin 60)).filter fun t =>
      ∀ q ∈ ({3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321} : Finset ℕ),
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q).card = 56428 :=
  heads_of_certC 60 capM 56428 (by norm_num) ps60 (by decide) _ (by decide) cert_60 verify_60 r60 attained_60

/-! ## `Λ = 64` -/

def ps64 : List ℕ := [3, 5, 17, 257, 641, 65537, 6700417]

theorem head_primes_64 (q : ℕ) (hq : q.Prime) :
    orderOf (2 : ZMod q) ∣ 64 ↔ q ∈ ({3, 5, 17, 257, 65537, 641, 6700417} : Finset ℕ) := by
  rw [ord_dvd_iff, show 2 ^ 64 - 1 = [3, 5, 17, 257, 641, 65537, 6700417].prod by norm_num,
    prime_dvd_prod_iff q hq _ (by simp only [List.forall_mem_cons]; norm_num)]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem cert_64 : check 106200 (tabsC 64 capM ps64) (Array.range (64 * 64 * 64)) = true := by
  native_decide

theorem verify_64 : verifyAll 64 capM ps64 = true := by
  native_decide

def r64 (q : ℕ) : ℕ :=
  if q = 3 then 1 else if q = 5 then 1 else if q = 17 then 1 else if q = 257 then 1 else if q = 641 then 1
  else if q = 65537 then 1 else if q = 6700417 then 6700416 else 0

theorem attained_64 :
    ((Array.range (64 * 64 * 64)).toList.filter (good (tabs 64 capM ps64) r64)).length = 106200 := by
  native_decide

/-- **Corollary 10.7, `Λ = 64`**: minimum `106200/262144` (`u_64 = 0.40512`). -/
theorem heads_64 :
    (∀ r : ℕ → ℕ, 106200 ≤ ((Finset.univ : Finset (Fin 64 × Fin 64 × Fin 64)).filter fun t =>
      ∀ q ∈ ({3, 5, 17, 257, 65537, 641, 6700417} : Finset ℕ),
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q).card) ∧
    ∃ r : ℕ → ℕ, ((Finset.univ : Finset (Fin 64 × Fin 64 × Fin 64)).filter fun t =>
      ∀ q ∈ ({3, 5, 17, 257, 65537, 641, 6700417} : Finset ℕ),
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q).card = 106200 :=
  heads_of_certC 64 capM 106200 (by norm_num) ps64 (by decide) _ (by decide) cert_64 verify_64 r64 attained_64

end Erdos10.E6.Heads

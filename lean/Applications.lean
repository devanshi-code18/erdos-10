import Erdos10

namespace Erdos10

/-- The residue-avoidance conclusion of the analytic theorem on one odd-prime support. -/
def AvoidsOddDivisors (k : Nat) : Prop :=
  ∀ m r : Nat, 0 < m →
    ∃ es : List Nat, es.length ≤ k ∧ (∀ e ∈ es, 0 < e) ∧
      ∀ p : Nat, IsPrime p → p ≠ 2 → p ∣ m → shift es % p ≠ r % p

/-- The arbitrarily large prime conclusion of Dirichlet's theorem. -/
def DirichletStatement : Prop :=
  ∀ m a : Nat, 0 < m → Nat.gcd a m = 1 →
    ∀ lower : Nat, ∃ p : Nat, IsPrime p ∧ lower ≤ p ∧ p % m = a % m

theorem prime_factor_of_two_le {n : Nat} (h : 2 ≤ n) :
    ∃ p, IsPrime p ∧ p ∣ n := by
  have aux : ∀ bound m : Nat, m < bound → 2 ≤ m → ∃ p, IsPrime p ∧ p ∣ m := by
    intro bound
    induction bound with
    | zero =>
      intro m hm _
      omega
    | succ bound ih =>
      intro m hmb hm
      rcases Classical.em (IsPrime m) with hpm | hpm
      · exact ⟨m, hpm, Nat.dvd_refl _⟩
      · have hbad : ¬ ∀ d : Nat, d ∣ m → d = 1 ∨ d = m :=
          fun hall => hpm ⟨hm, hall⟩
        obtain ⟨d, hd⟩ := Classical.not_forall.mp hbad
        have hdiv : d ∣ m := Classical.byContradiction (fun hh => hd (fun hh' => False.elim (hh hh')))
        have hneq1 : d ≠ 1 := fun he => hd (fun _ => Or.inl he)
        have hneqm : d ≠ m := fun he => hd (fun _ => Or.inr he)
        have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdiv (by omega)
        have hdle : d ≤ m := Nat.le_of_dvd (by omega) hdiv
        obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
        exact ⟨p, hp, Nat.dvd_trans hpd hdiv⟩
  exact aux (n + 1) n (Nat.lt_succ_self _) h

theorem shift_even (es : List Nat) (he : ∀ e ∈ es, 0 < e) :
    shift es % 2 = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hhead : 0 < e := he e (by simp)
    have htail := ih (fun a ha => he a (by simp [ha]))
    cases e with
    | zero => omega
    | succ e =>
      simp only [shift_cons, Nat.pow_succ]
      omega

theorem shift_residue_exists {m : Nat} (hm : 0 < m) (r s : Nat) :
    ∃ a : Nat, (a + s) % m = r % m := by
  refine ⟨r % m + m - s % m, ?_⟩
  have hs := Nat.mod_lt s hm
  rw [← Nat.add_mod_mod, Nat.sub_add_cancel (by omega : s % m ≤ r % m + m)]
  simp

theorem mod_add_residue {m p a s r : Nat} (hp : p ∣ m)
    (ha : (a + s) % m = r % m) :
    (a + s) % p = r % p := by
  have h := congrArg (fun x : Nat => x % p) ha
  simpa only [Nat.mod_mod_of_dvd _ hp] using h

theorem coprime_of_avoids_odd_divisors {a s r m : Nat}
    (hm : 0 < m) (hmod : (a + s) % m = r % m)
    (hpar : s % 2 = 0) (hr : r % 2 = 1)
    (havoid : ∀ p, IsPrime p → p ≠ 2 → p ∣ m → s % p ≠ r % p) :
    Nat.gcd a m = 1 := by
  by_cases he : Nat.gcd a m = 1
  · exact he
  · have hg := Nat.gcd_pos_of_pos_right a hm
    obtain ⟨p, hp, hpd⟩ := prime_factor_of_two_le (n := Nat.gcd a m) (by omega)
    have hpa : p ∣ a := Nat.dvd_trans hpd (Nat.gcd_dvd_left a m)
    have hpm : p ∣ m := Nat.dvd_trans hpd (Nat.gcd_dvd_right a m)
    have hpres := mod_add_residue hpm hmod
    have hzero : a % p = 0 := Nat.mod_eq_zero_of_dvd hpa
    have hs : s % p = r % p := by
      simpa only [Nat.add_mod, hzero, Nat.zero_add, Nat.mod_mod] using hpres
    by_cases hp2 : p = 2
    · subst p
      omega
    · exact False.elim (havoid p hp hp2 hpm hs)

/-- The exact arithmetic-progression consequence, with the two paper inputs explicit. -/
theorem progressions_of_local_avoidance {k : Nat} (havoid : AvoidsOddDivisors k)
    (dirichlet : DirichletStatement) {m : Nat} (hm : 0 < m) (r lower : Nat) :
    ∃ n : Nat, lower ≤ n ∧ n % m = r % m ∧ PrimeRepresents (k + 1) n := by
  let unit := if r % 2 = 0 then 1 else 0
  let r' := r + 2 * m - unit
  have hr' : r' + unit = r + 2 * m := by
    apply Nat.sub_add_cancel
    dsimp [unit]
    split <;> omega
  have hrodd : r' % 2 = 1 := by
    dsimp [r', unit]
    split <;> omega
  obtain ⟨es, hlen, hpos, hlocal⟩ := havoid m r' hm
  obtain ⟨a, hamod⟩ := shift_residue_exists hm r' (shift es)
  have hcop := coprime_of_avoids_odd_divisors hm hamod (shift_even es hpos) hrodd hlocal
  obtain ⟨p, hp, hpb, hpmod⟩ := dirichlet m a hm hcop lower
  let es' := if r % 2 = 0 then 0 :: es else es
  have hlen' : es'.length ≤ k + 1 := by
    dsimp [es']
    split <;> simp_all <;> omega
  have hshift' : shift es' = shift es + unit := by
    dsimp [es', unit]
    split <;> simp_all [Nat.add_comm]
  have hp' : (p + shift es) % m = r' % m := by
    calc
      (p + shift es) % m = (p % m + shift es) % m := (Nat.mod_add_mod _ _ _).symm
      _ = (a % m + shift es) % m := by rw [hpmod]
      _ = r' % m := by rw [Nat.mod_add_mod, hamod]
  let n := p + shift es'
  refine ⟨n, by dsimp [n]; omega, ?_, ⟨p, es', hp, hlen', rfl⟩⟩
  calc
    n % m = ((p + shift es) + unit) % m := by simp [n, hshift', Nat.add_assoc]
    _ = ((p + shift es) % m + unit) % m := (Nat.mod_add_mod _ _ _).symm
    _ = (r' + unit) % m := by rw [hp', Nat.mod_add_mod]
    _ = r % m := by rw [hr', Nat.add_mod, Nat.mul_mod_left]; simp

/-- The period reduction yields a bounded cofactor avoiding the factors of the Mersenne modulus. -/
theorem mersenne_cofactor_of_local_avoidance {k n T : Nat}
    (havoid : AvoidsOddDivisors k) (hT : 0 < T) (hsize : 2 * (k * 2 ^ T) ≤ n) :
    ∃ es : List Nat, es.length ≤ k ∧ (∀ e ∈ es, 0 < e ∧ e ≤ T) ∧
      2 * (n - shift es) ≥ n ∧ Nat.gcd (n - shift es) (2 ^ T - 1) = 1 := by
  let M := 2 ^ T - 1
  have hpow : 2 ≤ 2 ^ T := by
    have hh := Nat.pow_le_pow_of_le (a := 2) (by decide) (show 1 ≤ T from hT)
    simpa using hh
  have hM : 0 < M := by dsimp [M]; omega
  have hper : 2 ^ T % M = 1 % M := by
    have he : 2 ^ T = 1 + M := by dsimp [M]; omega
    rw [he, Nat.add_mod_right]
  obtain ⟨fs, hfslen, _, hfavoid⟩ := havoid M n hM
  obtain ⟨es, heslen, hrange, hmod, hesbound⟩ := bounded_period_shift hT hper fs hfslen
  have hM_odd : M % 2 = 1 := by
    cases T with
    | zero => omega
    | succ T => dsimp [M]; rw [Nat.pow_succ]; omega
  have hshift : shift es ≤ n := by omega
  let a := n - shift es
  have hasum : a + shift es = n := Nat.sub_add_cancel hshift
  refine ⟨es, heslen.symm ▸ hfslen, hrange, by omega, ?_⟩
  change Nat.gcd a M = 1
  by_cases h : Nat.gcd a M = 1
  · exact h
  · have hg := Nat.gcd_pos_of_pos_right a hM
    obtain ⟨p, hp, hpd⟩ := prime_factor_of_two_le (n := Nat.gcd a M) (by omega)
    have hpM : p ∣ M := Nat.dvd_trans hpd (Nat.gcd_dvd_right a M)
    have hpa : p ∣ a := Nat.dvd_trans hpd (Nat.gcd_dvd_left a M)
    have hp2 : p ≠ 2 := by
      intro hp2
      subst p
      have hzero : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hpM
      rw [hM_odd] at hzero
      contradiction
    have hesmod := congrArg (fun x : Nat => x % p) hmod
    simp only [Nat.mod_mod_of_dvd _ hpM] at hesmod
    have hs : shift es % p = n % p := by
      have hz : a % p = 0 := Nat.mod_eq_zero_of_dvd hpa
      rw [← hasum, Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod]
    exact False.elim (hfavoid p hp hp2 hpM (hesmod ▸ hs))


private def powersMod32 : List Nat := [0, 1, 2, 4, 8, 16]

private theorem power_mod_32_mem (e : Nat) : 2 ^ e % 32 ∈ powersMod32 := by
  by_cases h : 5 ≤ e
  · have hd : 32 ∣ 2 ^ e := Nat.pow_dvd_pow 2 h
    simp [powersMod32, Nat.mod_eq_zero_of_dvd hd]
  · have he : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
    rcases he with he | he | he | he | he <;> subst e <;> decide

private theorem small_residues_miss_thirty :
    powersMod32.all (fun a => powersMod32.all (fun b =>
      powersMod32.all (fun c => decide ((a + b + c) % 32 ≠ 30)))) = true := by
  decide

private theorem three_residues_miss_thirty {a b c : Nat}
    (ha : a ∈ powersMod32) (hb : b ∈ powersMod32) (hc : c ∈ powersMod32) :
    (a + b + c) % 32 ≠ 30 := by
  have h₁ := List.all_eq_true.mp small_residues_miss_thirty a ha
  have h₂ := List.all_eq_true.mp h₁ b hb
  exact of_decide_eq_true (List.all_eq_true.mp h₂ c hc)

/-- At most three powers, including repeated powers, cannot have residue 30 modulo 32. -/
theorem three_powers_miss_30_mod_32 {es : List Nat} (hlen : es.length ≤ 3) :
    shift es % 32 ≠ 30 := by
  cases es with
  | nil => decide
  | cons a es =>
    cases es with
    | nil =>
      have h := three_residues_miss_thirty (power_mod_32_mem a)
        (b := 0) (c := 0) (by decide) (by decide)
      simpa [Nat.mod_mod] using h
    | cons b es =>
      cases es with
      | nil =>
        have h := three_residues_miss_thirty (power_mod_32_mem a) (power_mod_32_mem b)
          (c := 0) (by decide)
        simp only [shift_cons, shift_nil, Nat.add_zero]
        omega
      | cons c es =>
        cases es with
        | nil =>
          have h := three_residues_miss_thirty (power_mod_32_mem a) (power_mod_32_mem b)
            (power_mod_32_mem c)
          simp only [shift_cons, shift_nil, Nat.add_zero]
          omega
        | cons d es => simp at hlen

/-- Failure for two powers at residue 31 modulo 32 lifts to failure for three at its successor. -/
theorem successor_of_failed_two_at_31 {n : Nat} (h31 : n % 32 = 31)
    (hfail : ¬ PrimeRepresents 2 n) : ¬ PrimeRepresents 3 (n + 1) := by
  intro hrep
  obtain ⟨p, es, hp, hlen, hsum⟩ := hrep
  rcases prime_two_or_odd hp with hp2 | hodd
  · subst p
    exact three_powers_miss_30_mod_32 hlen (by omega)
  · have hnodd : n % 2 = 1 := by omega
    exact hfail (odd_prime_rep_from_successor hnodd ⟨p, es, ⟨hp, hodd⟩, hlen, hsum⟩)

end Erdos10

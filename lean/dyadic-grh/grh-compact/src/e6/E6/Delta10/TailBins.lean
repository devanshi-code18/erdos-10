import E6.Cantelli
import E6.Delta10.CC
import E6.Delta10.Carry
import E6.Delta10.FarBound

/-!
# The contribution of a dyadic block of moduli to `Δ_K`

For `u = 2^s` and any block length `b ≥ 1`,
`∑_{u < e ≤ 2u} deltaTerm K e ≤ R(k)/u² · (4u² + π K 2^{b-1}) · D_K(b)/b^{2K}`
whenever `2u < ∏_{j ≤ k} p_j` (the first `k + 1` odd primes).
-/

open Real Finset

namespace Erdos10.Delta10

open Erdos10.Variance

lemma Rk_nonneg (k : ℕ) : 0 ≤ Rk k := prod_nonneg (fun _ _ => sq_nonneg _)

theorem bin_deltaTerm (K b s k : ℕ) (hb : 0 < b)
    (hk : 2 ^ (s + 1) < ∏ j ∈ range (k + 1), op j) :
    ∑ e ∈ Ioc (2 ^ s) (2 ^ (s + 1)), deltaTerm K e
      ≤ Rk k / ((2 : ℝ) ^ s) ^ 2 *
          ((4 * ((2 : ℝ) ^ s) ^ 2 + π * (K * 2 ^ (b - 1) : ℕ)) * ((DK K b : ℝ) / (b : ℝ) ^ (2 * K))) := by
  set u : ℕ := 2 ^ s with hu
  have hu1 : 1 ≤ u := Nat.one_le_two_pow
  have h2u : 2 ^ (s + 1) = 2 * u := by rw [hu, pow_succ]; ring
  set E := (Ioc u (2 * u)).filter (fun e => Odd e ∧ Squarefree e ∧ 1 < e) with hE
  have hsum : ∑ e ∈ Ioc (2 ^ s) (2 ^ (s + 1)), deltaTerm K e
      = ∑ e ∈ E, cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
          ‖phi e (m : ZMod e)‖ ^ (2 * K) := by
    rw [hE, sum_filter, h2u]
    rfl
  have hEmem : ∀ e ∈ E, u < e ∧ e ≤ 2 * u := fun e he => by
    simp only [hE, mem_filter, mem_Ioc] at he; exact he.1
  have huR : (0 : ℝ) < u := by exact_mod_cast hu1
  have hC : ∀ e ∈ E, cc e ≤ Rk k / (u : ℝ) ^ 2 := by
    intro e he
    simp only [hE, mem_filter, mem_Ioc] at he
    obtain ⟨⟨h1, h2⟩, hodd, hsq, _⟩ := he
    have hlt : e < ∏ j ∈ range (k + 1), op j := by omega
    have key := cc_mul_sq_le hodd hsq hlt
    have heR : (u : ℝ) < e := by exact_mod_cast h1
    have he0 : (0 : ℝ) < e := huR.trans heR
    rw [le_div_iff₀ (by positivity)]
    calc cc e * (u : ℝ) ^ 2 ≤ cc e * (e : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ huR.le heR.le 2) (cc_nonneg e)
      _ ≤ Rk k := key
  have hJ : ∑ e ∈ E, cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
        ‖phi e (m : ZMod e)‖ ^ (2 * K)
      ≤ ∑ e ∈ E, cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
        ‖Vb e b (m : ZMod e)‖ ^ (2 * K) := by
    refine sum_le_sum (fun e he => ?_)
    simp only [hE, mem_filter] at he
    exact mul_le_mul_of_nonneg_left (sum_phi_pow_le_sum_Vb_pow he.2.1 hb K) (cc_nonneg e)
  have hLS := bin_large_sieve K b u hb hu1 E hEmem (Rk k / (u : ℝ) ^ 2)
    (div_nonneg (Rk_nonneg k) (by positivity)) hC
  rw [hsum]
  have hcast : (u : ℝ) = (2 : ℝ) ^ s := by rw [hu]; push_cast; ring
  rw [hcast] at hLS
  exact hJ.trans hLS

end Erdos10.Delta10

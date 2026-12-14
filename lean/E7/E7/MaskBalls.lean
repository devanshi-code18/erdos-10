import Mathlib

/-!
# E7 / Proposition `prop:barriers-maskedprimes`: first piece (signed-power balls)

For `N = 2^L`, `B_t ⊆ ℤ/Nℤ` is the set of sums of at most `t` elements of `{±2^a : a < L}`.
Proved here: `B_u + B_v ⊆ B_{u+v}`, `−B_u = B_u`, monotonicity, the neighbour property used in (c)
(`n ∈ c + B_t ⇒ n − 2^a + 2^b ∈ c + B_{t+2}`), and the inner-ball inequality (eq:barriers-inner):
if `r` minimizes `log|B_t| − Dt` over `0 ≤ t ≤ R`, then `|B_{r−k}|/|B_r| ≥ e^{−Dk}` for `k ≤ r`.
-/

open Finset
open scoped Pointwise

namespace E7.Mask

variable (N L : ℕ)

/-- the signed powers `±2^a`, `a < L` -/
def gens : Finset (ZMod N) := (range L).image (fun a => (2 : ZMod N) ^ a) ∪ (range L).image (fun a => -(2 : ZMod N) ^ a)

/-- `B_t`: sums of at most `t` signed powers -/
def B : ℕ → Finset (ZMod N)
  | 0 => {0}
  | t + 1 => B t ∪ (B t + gens N L)

lemma zero_mem_B : ∀ t, (0 : ZMod N) ∈ B N L t
  | 0 => by simp [B]
  | t + 1 => by simp only [B, mem_union]; exact Or.inl (zero_mem_B t)

lemma B_mono_succ (t : ℕ) : B N L t ⊆ B N L (t + 1) := by
  intro x hx; simp only [B, mem_union]; exact Or.inl hx

lemma B_mono {s t : ℕ} (h : s ≤ t) : B N L s ⊆ B N L t := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (B_mono_succ N L _)

lemma gens_neg (g : ZMod N) (hg : g ∈ gens N L) : -g ∈ gens N L := by
  simp only [gens, mem_union, mem_image, mem_range] at hg ⊢
  rcases hg with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · exact Or.inr ⟨a, ha, rfl⟩
  · exact Or.inl ⟨a, ha, by ring⟩

lemma B_neg : ∀ t, ∀ x ∈ B N L t, -x ∈ B N L t
  | 0, x, hx => by simp [B] at hx ⊢; exact hx
  | t + 1, x, hx => by
    simp only [B, mem_union] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (B_neg t x hx)
    · right
      obtain ⟨y, hy, g, hg, rfl⟩ := mem_add.mp hx
      exact mem_add.mpr ⟨-y, B_neg t y hy, -g, gens_neg N L g hg, by ring⟩

/-- `B_u + B_v ⊆ B_{u+v}` -/
lemma B_add (u : ℕ) : ∀ v, B N L u + B N L v ⊆ B N L (u + v)
  | 0 => by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
    simp [B] at hz; subst hz; simpa using hy
  | v + 1 => by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
    simp only [B, mem_union] at hz ⊢
    rcases hz with hz | hz
    · exact Or.inl (B_add u v (mem_add.mpr ⟨y, hy, z, hz, rfl⟩))
    · right
      obtain ⟨w, hw, g, hg, rfl⟩ := mem_add.mp hz
      exact mem_add.mpr ⟨y + w, B_add u v (mem_add.mpr ⟨y, hy, w, hw, rfl⟩), g, hg, by ring⟩

lemma pow_mem_gens (a : ℕ) (ha : a < L) : (2 : ZMod N) ^ a ∈ gens N L := by
  simp only [gens, mem_union, mem_image, mem_range]; exact Or.inl ⟨a, ha, rfl⟩

lemma neg_pow_mem_gens (a : ℕ) (ha : a < L) : -(2 : ZMod N) ^ a ∈ gens N L := by
  simp only [gens, mem_union, mem_image, mem_range]; exact Or.inr ⟨a, ha, rfl⟩

lemma gens_mem_B1 (g : ZMod N) (hg : g ∈ gens N L) : g ∈ B N L 1 := by
  simp only [B, mem_union]; right; exact mem_add.mpr ⟨0, by simp [B], g, hg, by ring⟩

/-- **the neighbour property** used in (c): `n ∈ c + B_{t}` ⇒ `n − 2^a + 2^b ∈ c + B_{t+2}` -/
lemma neighbour (t a b : ℕ) (ha : a < L) (hb : b < L) (c n : ZMod N) (hn : n - c ∈ B N L t) :
    (n - 2 ^ a + 2 ^ b) - c ∈ B N L (t + 2) := by
  have h2 : -(2 : ZMod N) ^ a + 2 ^ b ∈ B N L 2 := by
    have := B_add N L 1 1 (mem_add.mpr ⟨_, gens_mem_B1 N L _ (neg_pow_mem_gens N L a ha), _,
      gens_mem_B1 N L _ (pow_mem_gens N L b hb), rfl⟩)
    simpa using this
  have := B_add N L t 2 (mem_add.mpr ⟨n - c, hn, _, h2, rfl⟩)
  convert this using 1; ring

/-- **the inner-ball inequality** (eq:barriers-inner) -/
theorem inner_ball (D : ℝ) (R r : ℕ) (hrR : r ≤ R)
    (hmin : ∀ t ≤ R, Real.log (B N L r).card - D * r ≤ Real.log (B N L t).card - D * t)
    (k : ℕ) (hk : k ≤ r) :
    Real.exp (-(D * k)) ≤ ((B N L (r - k)).card : ℝ) / (B N L r).card := by
  have hpos : ∀ t, (0 : ℝ) < (B N L t).card := fun t => by
    exact_mod_cast card_pos.mpr ⟨0, zero_mem_B N L t⟩
  have h := hmin (r - k) (by omega)
  have hcast : ((r - k : ℕ) : ℝ) = r - k := by rw [Nat.cast_sub hk]
  rw [hcast] at h
  rw [le_div_iff₀ (hpos r), ← Real.exp_log (hpos r), ← Real.exp_log (hpos (r - k)), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

end E7.Mask

# Erdős #10, phase 5, agent F2. Milestone 3: direct UHL⁺ variance data and an exact F_2[t] reformulation of the ℓ¹ wall

Private. Labels as before.

## 1. Direct UHL⁺ variance test (CHECKED, `huhl/uhl_var.py`)
Setup:
- r(n) = Σ_{s∈S_k} Λ(n−s) (primes only, weight log p), with S_k = {s < N/2 : s_2(s) = k};
- the W-trick model r_w(n) = Σ_s (W/φ(W))1_{(n−s,W)=1}, W = Π_{p≤w} p;
- 20,000 random n ∈ (N/2, N].
UHL⁺ predicts E|r − r_w|² ≍ |S_k| log N (the diagonal; the off-diagonal cancels with coefficient 1). Failure would show growth like |S_k|².

| N | k | \|S_k\| | w | E\|r−r_w\|² / (\|S_k\| L ln 2) | E\|r−r_w\|² / \|S_k\|² | fraction with r(n) = 0 |
|---|---|---|---|---|---|---|
| 2^24 | 1 | 23 | 7 / 13 / 23 | 0.72 / 0.66 / 0.60 | 0.52 / 0.48 / 0.43 | 0.4905 |
| 2^24 | 2 | 253 | 7 / 13 / 23 | 0.72 / 0.68 / 0.61 | 0.047 / 0.045 / 0.040 | 0.0475 |
| 2^24 | 3 | 1771 | 7 / 13 / 23 | 0.77 / 0.73 / 0.65 | 0.0073 / 0.0069 / 0.0061 | 0 |
| 2^28 | 2 | 351 | 7 / 13 / 23 | 0.83 / 0.77 / 0.70 | 0.046 / 0.043 / 0.039 | 0.0506 |
| 2^28 | 3 | 2925 | 7 / 13 / 23 | 0.93 / 0.87 / 0.78 | 0.0061 / 0.0058 / 0.0052 | 0 |

Reading:
- The variance sits at the diagonal scale |S_k|·L for k = 1, 2, 3: the normalized value stays in [0.6, 0.93] while |S_k| grows by a factor of 127.
- So the averaged Hardy–Littlewood over S_k − S_k with coefficient 1 (UHL⁺) holds numerically at these sizes.
- The relative variance falls like L/|S_k|, which is the density-1 mechanism.
- r(n) = 0 at k = 1, 2 comes from parity (even n needs the unit power) and local obstructions; min r_w/|S_k| → 0 at w = 23 for k = 2.
- The slight growth of the normalized value from 2^24 to 2^28 (0.77 → 0.93 at k = 3) is consistent with log-factors (Λ vs L ln 2, prime powers ignored). The data are too short to decide. An L = 30 run is in progress (L = 32 does not fit this node's 8 GB limit with a byte sieve).

## 2. F_2[t]: exact reformulation of the Type II wall (PROVED identity; HYPOTHESIS O_ε)
Setup:
- Polynomials over F_2; g ranges over F_2^{dg} (degree < dg), h over degree < dh; L = dg + dh − 1.
- Tilt w(f) = Π_{i<L} (2q)^{f_i}(2(1−q))^{1−f_i} = Σ_{S⊆[0,L)} ε^{|S|} χ_S(f), with ε = 1 − 2q and χ_S(f) = (−1)^{Σ_{i∈S} f_i}.
- Hankel map H_S: F_2^{dh} → F_2^{dg}, (H_S h)_j = Σ_l 1_S(j+l) h_l. Equivalently, H_S h lists the coefficients of h·S^r in degrees [dh, dh+dg−2], where S^r(t) = Σ_{i∈S} t^{L−1−i}. This is a middle window of the product.

**Identity (PROVED; Walsh expansion and orthogonality on F_2^{dg}; also checked to 1e−14 at dg = 4, dh = 5, q = 0.3 with random real b).** For any coefficients (b_h):
Σ_{g∈F_2^{dg}} |Σ_h b_h w(gh)|² = 2^{dg} Σ_{S,T} ε^{|S|+|T|} ⟨M_S, M_T⟩,  where M_S(y) = Σ_{h : H_S h = y} b_h  (y ∈ F_2^{dg}).
So after one Cauchy–Schwarz the Type II sum T(a,b) = Σ a_g b_h w(gh) satisfies
|T|² ≤ 2^{dg}‖a‖² Σ_{S,T} ε^{|S|+|T|} ⟨M_S, M_T⟩.
The three parts:
- (S,T) = (∅,∅) gives the main term |Σb|².
- The diagonal S = T gives Σ_S ε^{2|S|}‖M_S‖². When b is flat, ‖M_S‖² ≈ ‖b‖² for every S, so the diagonal is (1+ε²)^L‖b‖² = 2^{s(q)L}‖b‖². This is exactly the random-model threshold |B| ≥ 2^{sL}.
- The triangle inequality over S ≠ T gives (Σ_S ε^{|S|}‖M_S‖)² ≈ (1+ε)^{2L}‖b‖². This is exactly the Walsh-ℓ¹ wall, log2(1+ε) < dh/(2L).

**Consequence.** For this Cauchy–Schwarz route, random-model Type II (beyond the ℓ¹ wall) is equivalent to
  **O_ε (orthogonality hypothesis):** Σ_{S≠T} ε^{|S|+|T|} ⟨M_S, M_T⟩ ≪ 2^{s(q)L}‖b‖² 2^{o(L)}.
For b = μ, ⟨M_S, M_T⟩ = Σ_{(h,h′) : H_S h = H_T h′} μ(h)μ(h′). These are two-point Möbius correlations under the relation "h·S^r and h′·T^r agree on the middle coefficients [dh, dh+dg−2]", averaged over all (S,T) with weights ε^{|S|+|T|}.
- This is the F_2[t] analogue of the integer middle-digit decorrelation C_mid from phase 3.
- It is a "digital Chowla on average" over an exponentially large family of linear relations. Known Chowla-type results in F_q[t] (Sawin–Shusterman, Annals 2022) need q odd and large, so q = 2 is not covered.
- The milestone-2 numerics (irreducible × μ Type II at random-model strength for d = 12–14, q = 0.2368) are numerical evidence for O_ε.
- In the worst case O_ε fails: over full spaces the operator norm is within 0.03–0.06 per coefficient of the ℓ¹ bound, through degenerate rows. Restricting to h with h(0) = 1 and exact degree already removes most of the excess (+0.12 vs ℓ¹ +0.37 per coefficient at q = 0.2368).

## 3. Plan (cost estimates, first pieces)
- **(2c-i) F_2[t], q large first.** Replace F_2 by F_Q with Q = 2^r large and a "digit tilt" on F_Q-coefficients. Sawin–Shusterman-type Möbius correlations for large Q might then prove O_ε in that model. That would be the first rigorous proof that the ℓ¹ wall is not fundamental.
  - Cost: research-level; 1–2 agents × 2–4 weeks to decide feasibility.
  - First step: check whether the Hankel relations H_S h = H_T h′ fit their "polynomial shifts with large Q" framework.
- **(2c-ii) Integer analogue.** The phase-3 decomposition C = G_2·G_∞·C_mid plus the identity above suggests that O_ε for integers is "middle-digit Chowla on average". Plan:
  - numerics: ⟨M_S, M_T⟩ for S ≠ T at d ≤ 14 (1 day);
  - then a large-sieve-type inequality over the family {(S,T)} weighted by ε^{|S|+|T|} (research).
- **(1) UHL⁺.**
  - Data at L = 32 (30 min).
  - Then attempt H_UHL in the weighted form via the same identity on the integer side: Parseval turns ∫|Err|²|G_k|² into a correlation of Err-weights along S_k − S_k. That is circular (it is UHL⁺ itself), so a proof needs new input (§4 of milestone 1: cancellation across characters).
- **(2b) Maynard transfer.** On hold per coordinator; cost estimate kept (40–60 pages; 3 agents × 1 week; window ≈ [0.40, 0.60]).

# F2 phase 4: working notes (tilted DMR beyond the central window)

## Inputs checked so far
- Bourgain, arXiv 1109.2784 (Möbius–Walsh). Read the source. The bound is uniform over every Walsh function W_A but saves only 2^{−λ^{1/10}} unconditionally, or 2^{−cλ/(log λ)²} under GRH. That is not a power saving. Power savings appear only when |A| ≍ λ (M–R regime: Type II saving 2^{−c(μ/λ)|A|}).
  - Consequence (PROVED, arithmetic): the Walsh expansion w_q = Σ_S (−ε)^{|S|} W_S, with ε = 2q − 1, has Walsh ℓ¹ norm (1+|ε|)^L = x^{log2(1+|ε|)}. The dominant S have density η = |ε|/(1+|ε|), and beating the count needs a saving x^{−δ} with δ > −log2(1−η) ≈ 1.44η. M–R-type savings are c·η with small c, so the Walsh route closes for NO fixed ε unless c > 1.44.
- Swaenepoel: the relative error is a power of L (not of x), so the Parseval transfer gives Walsh bounds with only L^{−δ} savings for |S| ≤ 0.0021L. Too weak.

## Route A (circle method, GRH now a theorem): a PNT for tilts in a fixed window around q = 1/2
Setup: N = 2^L, Λ_Q = Σ_{q≤Q} μ(q)/φ(q) c_q (Ramanujan model), Q = x^{1/3}, Dirichlet parameter Q' = x^{2/3}.
- Step 1 (PROVED, standard inputs). sup_θ |S(θ) − S_Q(θ)| ≪ x^{5/6} L^C. Inputs: GRH in the major-arc form S(a/q+β) = μ(q)/φ(q)V(β) + O(q^{1/2}x^{1/2}(1+|β|x)^{1/2}L²) for q ≤ Q, |β| ≤ 1/(qQ'); Vinogradov x/√q + x^{4/5} + √(xq) for Q < q ≤ Q'; the model S_Q is ≪ QQ'L on minor arcs and differs from the main term by ≪ Q³ on major arcs.
- Step 2 (PROVED). Σ_n (Λ − Λ_Q)(n) w(n) = Σ_h ŵ(h)(S − S_Q)(h/N) ≪ E[w]·x^{5/6 + r(q)} L^C, where r(q) is the tilt's Fourier ℓ¹ rate (CHECKED table: r(0.52) = 0.155, r(0.53) = 0.190). Power saving iff r(q) < 1/6, i.e. |q − 1/2| < ≈0.023.
- Step 3 (the remaining input = Type I). The model term equals N·E[w]·[2q + Σ_{3≤q'≤Q} (μ(q')/φ(q')) Σ_{d|q'} μ(q'/d) R_d], with R_d = Σ_{a≠0 (d)} ŵ(a/d) (exact). So the theorem follows from Σ_{d ≤ x^{1/3}} |R_d|/φ(d) ≪ x^{−δ}, a weighted level of distribution x^{1/3} for w_q.
  - Mersenne obstruction to pointwise level of distribution: for d = 2^t − 1 with t ≈ L/2, multiples n < 2^L of d are essentially n = A·2^t + (d − A), so s_2(n) = t exactly and R_d ≈ (1 − ε²)^{L/2} − 1 → −1. Such d cost only ≈ 1/d each in the weighted sum (harmless for t ≥ δL). Moduli d with small ord_d(2) (orbits of a/d clustered) are the general danger: |ŵ(a/d)| ≈ c_q^{L/t}.
  - Numerics running: R_d at Mersenne d, and S(D) = Σ|R_d|/d by sampling (p4/typeI_near_half.py).

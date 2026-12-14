# Referee verdicts: F3 phase 4, Theorem S (Dec 14, private)

Small numerical check for (b): an internal note.

**Overall: Theorem S is SOUND as stated** (fixed K, log Q ≤ (log H)^c with c < 1/C0). Its only non-elementary inputs are the report's (5), the refereed atom lemma, Korobov, and Bourgain's one-prime short-orbit bound.

| Item | Verdict |
|---|---|
| (a) Transfer of (5) to period Q; loss vs tail | SOUND |
| (b) High-order tail on cells mod Q (t_q) | SOUND |
| (c) No Q2, [B3] or PS needed | SOUND |
| (3) Failure-point analysis | SOUND as a method barrier; the quantitative mass claim is a sketch |
| Side remark "Q up to H^{o(1)} under EB" | GAP: needs K to grow |

## (a) Transfer of (5): SOUND
- **The statement of (5) is in terms of the maximum order, not the maximum prime.** report.md: "Let Z ≥ 3 and P any set of odd primes with ord_p 2 ≤ Z … U(G) ≥ (log 3Z)^{−C0}".
- **Why that is enough here.** The proof's only Z-dependence is the entropy term Σ over dense p (p < d_p^{10}) of θ(d_p)/p. Dense primes satisfy p ≤ Z^{10}, so Brun–Titchmarsh gives ≪ 1 + log log 3Z. Sparse primes enter only the leak, which is independent of their size.
- I checked this proof in the report text. It is the same argument as A02's LOWER_TAIL (4), which I refereed SOUND (M6).
- **Application.** Head primes may be as large as 2^Q, but their orders divide Q, so Z ≤ Q. U is uniform on the prime-power coordinates mod L = lcm(d_q) | Q, which is the projection of uniform on (Z/Q)^K.
- **Box transfer.** Each exponent mod Q is within total variation Q/H of uniform, so the joint law is within KQ/H. Survival is ≥ H^K[(log 3Q)^{−C0} − O(KQ/H)], and KQ/H = o((log H)^{−cC0}) because Q ≤ e^{(log H)^c} = H^{o(1)}.
- **Loss comparison.** Big primes (step 3) cost an absolute A/(A′ log₂H) + A/(L log₂H) + o(1/log H). The head survives at (log 3Q)^{−C0} ≥ ((log H)^c + 2)^{−C0} ≍ (log H)^{−cC0}. Since cC0 < 1, the ratio is (log H)^{1−cC0} → ∞, so any fixed A′ and L work.
  - This loss is intrinsic: each prime q > H^L with d_q ≥ H kills up to H^{K−1} tuples, and there can be ≍ AH/(L log H) of them. So a 1/log H absolute loss cannot be avoided, and c < 1/C0 is the true limit of this proof at fixed K.
- **Constants.** (5) has no explicit leading constant (absorbed in C0 for Z ≥ 3). The final ≥ (log 3Q)^{−C0}/2 follows from survivors ≥ (log 3Q)^{−C0}(1 − 0.2231 − o(1)) − O(1/log H).

## (b) High-order tail on cells mod Q: SOUND
- **Cell subgroup size.** On a cell a_i ≡ c_i (mod Q), 2^{a_i} = 2^{c_i}θ^j with θ = 2^Q and j < J = H/Q + O(1). The order of θ mod q is t_q = d_q/gcd(d_q, Q) ≥ d_q/Q ≥ H^{1−ε′}/e^{(log H)^c} = H^{1−ε′−o(1)}.
- **Why the NC_K problem does not recur.** That issue came from primes whose order shares a large factor with the period (t_q = 2 for d_q = 2g, g | L0). Here every tail order is at least H^{1−ε′} while Q = H^{o(1)}, so t_q is always within a factor Q of d_q.
- **Per-cell bound, uniform in the cell.**
  - Korobov on the progression: |Σ_{j<J} e(xθ^j/q)| ≤ (J/t_q + 1 + log t_q)√q.
  - For q ≤ A′H this gives max_{ξ≠0}|φ_cell| ≤ √(A′H)(1/t_q + (1 + log q)/J) = H^{−1/2+ε′+o(1)}.
  - Bourgain–Chang is not even needed in step 2; Korobov suffices because q ≤ A′H.
- **Parseval step.** (1/q)Σ_ξ|φ_i|² equals the collision probability, which is ≤ 1/J + 1/t_q ≤ 2QH^{−1+ε′}. Hence |Pr(A_q | cell) − 1/q| ≤ max|φ|^{K−2}·2QH^{−1+ε′}.
  - Summed over ≤ π(A′H) primes this is ≤ A′H^{−(1/2−ε′)(K−2)+ε′+o(1)} = o(1) for K ≥ 4 (ε′ = 0.2).
  - The 1/q part over H^{1−ε′} < q ≤ A′H is log(1/(1−ε′)) + o(1) = 0.223 + o(1) ≤ 1/4. This is a plain sum over all primes in the range; the mass lemma is not needed.
- **Relative union bound.** The per-cell bound holds uniformly over all cells, so on every head-avoiding cell the tail kills at most 1/4 + o(1). Big primes are removed absolutely from the whole box, so they need no cell argument.
- **Numerical check** (toy H = 2^16, Q = 60, 40 random tail primes × 3 cells):
  - t_q ≥ d_q/Q in every case (min ratio 2).
  - The largest cell sum over all nonzero ξ was 0.085 of the Korobov bound.
- **Step 3 note.** For A′H < q ≤ H^{2−2/K} with H^{1−ε′} ≤ d_q < H, Korobov fails (it needs ε′ < 1/K). Bourgain's one-prime short-orbit bound with δ = (1−ε′)/2 is required there. The text's "Korobov or B–C one prime" covers this.
- **Atom lemma.** For q > H^L with H^{1−ε′} ≤ d_q < H the use is correct: total Σ_{d ≥ H^{1−ε′}} d·Cd^{−A′} = o(1/log H) with K ≥ K_{A′}. The step-2 "structured excess" bullet is redundant given the Fourier bound.

## (c) No Q2, [B3] or PS: SOUND
- The proof is (5) for the head, plus union bounds (relative on cells, absolute for big primes).
- There is no sieve, so PS is not used.
- Every exponential sum has a single prime modulus (Korobov, Bourgain one-prime), so neither Q2 (pair short-GP sums) nor [B3] (arbitrary-modulus complete sums) is used.
- **Disclosure for the paper.** (5) itself rests on BGK, the Bourgain–Chang CRAS two-large-prime complete-subgroup bound, polynomial BSG and Plünnecke–Ruzsa (through the refereed atom lemma). These concern complete subgroups, not Q2.
- **Notation nit.** A′ denotes both the tail cutoff A′H and the atom-lemma exponent; rename one.

## (3) Failure-point analysis: SOUND as a method barrier; quantitative mass claim is a sketch
- **Correct.**
  - Box exponents carry log₂H bits. Conditioning on a mod Q_{k−1} leaves a progression of length H/Q_{k−1}, and a mod l^v is near-uniform only while Q_{k−1}l^v ≤ H^{1−ε}.
  - Beyond total modulus ~H all coordinates are determined, so no distortion is possible there.
  - Events not measurable at that level get first-moment control only.
- **Imprecise.**
  - "Orders not dividing any Q ≤ H^{1−ε}" is false literally, since each d_q ≤ q divides itself. It should read: no single filtration modulus Q ≤ H^{1−ε} is a common multiple of the orders of a subfamily of reciprocal mass ≫ 1.
  - The lower bound "undecided mass ≥ log log H − O(log log log H) for every Q" is not proved by what is written. Brun–Titchmarsh only gives decided mass ≪ Σ_{d|Q} 1/φ(d), which can itself be ≍ log log H for highly composite Q. Erdős–Murty density alone does not finish it either.
  - The claim is plausible (for Q = lcm(1..Z), decided primes need q − 1 to have a (ln H)-smooth divisor ≥ q^{1/2}, which is rare). Label it HEURISTIC, or add the counting argument.
- **Understated.** Relative bounds on cells fail already at Q ≳ L·log H/A, not only when "Q is a power of H": each huge prime kills ≤ Q/H of a cell, and AH/(L log H) of them can total AQ/(L log H). This is why Theorem S takes big primes absolutely. Consistent with the theorem.
- **Conclusion.** The middle range (orders not dividing Q and below H^{1−ε′}) remains exactly HS + CL. Agreed.

## Side remark (end of step 4): GAP
"Q can be as large as H^{o(1)} along a slowly growing L under EB" does not work at fixed K.
- For H^{2−2/K} < q ≤ H^L the error is ≍ (AH/log H)·q^{−ε(1/L)(K−2)}·H^{−(1−ε′)}. It is o(1/log H) only if (2 − 2/K)·ε(1/L)·(K−2) > ε′.
- If ε(1/L) → 0 (even polynomially, as EB allows), that forces K → ∞. Fixed budget is lost.
- Theorem S as stated, with c < 1/C0 and fixed K, L, is unaffected.

# F3 phase 5, milestone 1: recent literature against the middle range

Private. Labels: PROVED / CHECKED / HYPOTHESIS. Notation as in Theorem S′ (an internal note):
- H = log2 n; Z1 = exp((log H)^{c′}); d_q = ord_q 2;
- "dense" means q < d_q^{10};
- middle = orders in (Z1, H^η), η fixed small.

## Verdict
1. No 2023–2026 result found closes the middle range. The closest inputs are [B3] (complete sums mod any q, uniform in ω) and the distortion refinements of Dai–Li–Li–Yi (Nov 2026). Neither reaches the dense middle primes. The exact reason is in §3.
2. One small repair is PROVED here (Theorem S″, §2): sparse middle primes (q ≥ d_q^{10}) cost only an absolute exp(−(log H)^{c′}). So the gap is exactly the DENSE middle primes: q ∈ (Z1, H^{10η}) with ord_q 2 ∈ (max(Z1, q^{1/10}), H^η). By Erdős–Murty that is almost every prime in that range, with reciprocal mass ~ (1 − c′)·log log H.
3. Precise missing statement (MS), §4: a complete-model, dimension-one survival bound for dense middle primes, conditioned on head avoidance. Fourier decay cannot supply it, because it provably fails for common-period cliques.

## 1. Candidates checked (exact statement, hypotheses, does it plug in?)

### Exponential sums: Bourgain–Chang (bounded C0)
- **Source:** GAFA 16 (2006), Cor 4.5 and Thm 4.7; CRAS 339 (2004), title "...modulus involving few prime factors". Read from the preprint and the numdam PDF.
- **Statement:** q has few prime factors (Σν < C0), and ord_p θ > q^δ for every p | q. Then incomplete orbit sums satisfy |Σ_{s≤t} e_q(ξθ^s)| < t^{1−ε(δ,C0)}.
- **Fit:** Already used in S′ (Lemma T, Step 3). ε depends on C0. Remark 4.6: the per-prime order condition is necessary for incomplete sums.
- **Middle range:** NO. Unbounded depth needs unbounded C0.

### Exponential sums: Bourgain [B3], arbitrary modulus
- **Source:** J. Anal. Math. 97 (2005), via Bourgain–Chang Remark 4.8 and Kim, arXiv 1509.03768, Thm 2.3. The primary text is paywalled.
- **Statement:** for any q and any H < Z_q^* with |H| > q^δ, max over units ξ of |Σ_{x∈H} e_q(ξx)| < q^{−ε(δ)}|H|. Uniform in ω(q).
- **Fit:** Gives the complete-model sieve remainder for NON-concentrated moduli built from dense middle primes. Those moduli are periodic in the box: sieve level (H^{10η})^{2+} ≤ H^{1−ε}.
- **Middle range:** fails for cliques. If every q | d has order dividing L′ < d^δ, the K-fold sum mod d is supported on ≤ L′^K points, so no Fourier decay is possible. Partial.

### Exponential sums: single prime
- **BGK and Kowalski's exposition** (arXiv 2401.04756, 2024): one prime, |H| ≥ p^γ, saving p^{−ν(γ)}. ν(γ) is explicit in Shkredov (Moscow J. Comb. NT 8 (2019), Cor 16). Kowalski's Remark 1.2(2): subgroups of size (log p)^C are open.
- **Fit:** not needed. Dense middle primes have d ≥ q^{1/10}, a fixed γ. The obstruction is joint, not single-prime. NO.
- **di Benedetto–Garaev–Garcia–Gonzalez-Sanchez–Shparlinski–Trujillo** (arXiv 2003.06165): one prime, |H| > p^{1/4}, saving H^{−31/2880}. Explicit, but one prime and |H| > p^{1/4}. NO.
- **Kurlberg (2007, expository); Bourgain–Konyagin–Shparlinski** (arXiv 1103.0567): small subgroups or cosets, for almost all p. The NO-side adversary chooses P, and the gap is not single-prime. NO.
- **Jung** (arXiv 2612.10539, Dec 2026): orbit sums mod 2^n. Irrelevant. NO.

### Covering systems (distortion method)
- **Dai–Li–Li–Yi** (arXiv 2611.15110, Nov 2026): BBMST distortion plus a "joint comparison based on directional convexity" and a sharper fibre density bound. They get 45 | lcm for odd distinct coverings, minimum modulus ≤ 14000 (distinct) and ≤ 7 (squarefree).
- **Fit:** complete model over Z with positive-probability conclusions (ν(G) ≥ 1/2). It does not give dimension-one survival (Π(1 − 1/q)-type) or a box transfer. NO, but it is the best current distortion technology.
- **Xiang** (Hexagon 2612.01061, Dec 2026, AI-assisted; mirrored at aiXiv 2612.02565): the prime-by-prime BBMST union criterion Σ_p μ_p(B_p) < 1 provably cannot settle Erdős–Selfridge. Realizable non-covering families push the sum above 1.03 even with optimal δ_p.
- **Fit:** the same phenomenon as our phase-4 finding (distortion cannot reach the middle without global structure). It is a barrier, not a tool. NO.
- **Gokalp** (aiXiv 2611.03226); **Lasu Shin** (AI-assisted, 7 | Q): Erdős #7 divisibility constraints. NO.

### Erdős #10 itself and neighbours
- **erdosproblemaday.com/report/10** (Jul 2026): computation to 1.117·10^9 plus a literature audit. No fixed-k result in either direction. Consistent with ours.
- **Johnston–Trudgian** (arXiv 2605.17825): on GRH, two primes plus 6 powers. A different problem. NO.
- **AI results list** (Cairn Commons, updated 13 Dec 2026): no claimed result on Erdős #10 or on bounded-exponent coverings. NO.

### Other routes
- **Pseudorandomness for CNFs** (Bazzi; Razborov; Braverman): Bazzi's O(log²(m/ε)) bound is still the depth-2 bound found. Even a hypothetical k = O(log m·log(1/ε)) would only raise the head to exp(c·log H/log log H), leaving middle mass ~ log log log H. NO.
- **Affine sieve** (Bourgain–Gamburd–Sarnak): it would give the middle sieve if a uniform expansion (Fourier decay) held mod every squarefree d. That uniformity is exactly what fails for cliques. NO.

## 2. Theorem S″ (PROVED; extends S′)
**Statement.** Same as S′ (for every A ≥ 1 and η ∈ (0,1) there are an even K(η) and c′ ∈ (0, min(1/3, 1/C0)), and for every such c′ an H_0(A, η, c′)), but P may also contain any primes with Z1 < d_q < H^η and q ≥ d_q^{10}. The conclusion becomes ≥ 0.45·η·δ0·E^K survivors, with δ0 = (log 3Z1)^{−C0}.

**Proof** (one added step; everything else is S′ verbatim).
1. Let P_sp = {q ∈ P : Z1 < d_q < H^η, q ≥ d_q^{10}}.
2. For q ∈ P_sp: d_q < H^η ≤ E. Box counting and the atom lemma [R] with exponent 3 (K ≥ K_atom(3/η) ≥ K_atom(3)) give Pr_box(A_q) ≤ (1 + d_q/E)^K·M_K(q) ≤ 2^K(1/q + C_3 d_q^{−3}) ≤ 2^K(1 + C_3)·d_q^{−3}.
3. Fewer than d primes have order exactly d (they divide 2^d − 1 and are ≥ d + 1).
4. Hence Σ_{q∈P_sp} Pr(A_q) ≤ 2^K(1 + C_3)·Σ_{d>Z1} d^{−2} ≤ 2^K(1 + C_3)/Z1.
5. This is ≤ 0.05·η·δ0 for H ≥ H_0, because Z1^{−1} = exp(−(log H)^{c′}) while δ0 ≥ (2(log H)^{c′})^{−C0}.
6. Subtract it from S′'s bound (η/2)δ0. ∎

**Remark.** The referee's relative-order (HS) concern does not arise here: the bound is absolute, and the growing head makes Z1^{−1} negligible.

## 3. Why the dense middle primes resist every candidate
Write 𝒬 = {q ∈ P : Z1 < d_q < H^η, q < d_q^{10}} ⊂ (Z1, H^{10η}).
- **Box versus complete model:** not the issue. A sieve over 𝒬 needs level (H^{10η})^{2+η′} ≤ H^{1−ε}. All its moduli, times the head-polynomial moduli M_i ≤ H^{o(1)}, are periodic in the box, so box = complete model up to H^{−ε}.
- **Depth:** the mass of 𝒬 is unbounded (Erdős–Murty: almost all q have d_q ≥ q^{1/2}). So fixed-depth Bonferroni (S′'s Lemma T) is out, and a genuine sieve with multiplicative-enough densities is required.
- **Remainders [B3]:** fine for non-concentrated moduli.
- **(CL) Cliques:** for primes sharing a common period L′ < (product)^δ, decay fails, as shown above. G2 (Baker–Harman) shows clique mass cannot be split off at mass < 1/2.
- **(HS) Interface with the head:** conditional on the head cells, q acts through ⟨2^{L}⟩ with relative order t_q = d_q/gcd(d_q, L). Near-head primes (small t_q) have conditional densities up to K^{−1/2} instead of 1/q.
  - Their reciprocal mass is a fixed arithmetic quantity, since P may contain every prime.
  - The Dickman heuristic gives about ∫_1^∞ ρ(u) du/u ≈ 0.55. It is bounded but not small, and it recurs at every head scale.
  - The only unconditional upper bound, Σ_{d∈S}(1 + log d)/d, is ~ log Z1·η log H. No counting result (Kurlberg–Pomerance-type results on large prime factors of ord_p a) gives upper bounds for the smooth-order primes.
- **(5):** gives survival (log X)^{−C0} with C0 > 1. That is below the 1/log H tail losses at X = H^{10η}, and its proof does not transfer to the box beyond exp((log H)^{1/2}).

## 4. The precise missing statement (MS)
**(MS)** There are K and c > 0 such that, for every H, every head event G (avoidance of the primes of order ≤ Z1 with arbitrary residues), every subset 𝒬′ of the dense primes with orders in (Z1, H^η), and all residues:

  U( G ∩ ∩_{q∈𝒬′} A_q^c ) ≥ c · U(G) · Π_{q∈𝒬′} (1 − 1/q),

where U is the complete exponent model. The statement must be proved by a sieve whose moduli stay ≤ H^{1−ε}, or carry over to the box some other way.

**Consequence.** MS together with S″ gives unconditional NC_K. The tail Bonferroni runs relative to the sieve-weighted head-plus-middle event exactly as in Lemma T, with the middle's sieve weights periodic.

**Closest known results:**
- (5) [E]: the same inequality with the loss (log 3Z)^{−C0} in place of c·Π(1 − 1/q);
- [B3]: MS in the absence of cliques and of near-head primes (by a standard sieve with β-weights; PS is PROVED by G2);
- Dai–Li–Li–Yi: sharper distortion constants, still a positive-probability, prime-by-prime conclusion.

MS asks for a dimension-one sieve with positively correlated, non-multiplicative local densities. Nothing in the 2023–2026 literature found here addresses that.

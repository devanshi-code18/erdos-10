# Addendum to the assembled cluster lemma (an internal note): U1 written out

Notation as in the assembled write-up. Y = (1/3) log E and M = lcm(1..Y). F(p) := gcd(p - 1, M), so F(p) = Π_{ℓ<=Y} ℓ^{f_ℓ} with f_ℓ = min(v_ℓ(p-1), v_ℓ(M)) and ℓ^{f_ℓ} <= Y. θ(m) = Π_{ℓ|m, ℓ>Q}(1 - ℓ^{-1/4})^{-1}; θ depends only on the prime set of m, and θ(ℓ) <= 2.

## U1.0 Reduction
For p ∈ U1 (1 < t_p < p^{ε1}, no excess, d_p >= p^{1/3}):
- every prime factor of t_p exceeds Y, so t_p > Y, so p > Y^{1/ε1};
- g_p = d_p/t_p >= p^{1/3-ε1} >= p^{1/4} (ε1 <= 1/12) and g_p | F(p), so θ(g_p) <= θ(F(p)).
Hence Σ_{U1} θ(g_p)/p <= Σ_{x dyadic, x >= Y^{1/ε1}/2} x^{-1}·W(x), where
  W(x) := Σ_{x<p<=2x, F(p) > x^{1/4}} θ(F(p)).
Proposition U1. There is an absolute C3 (given Q) with W(x) <= C3 (x/log x) e^{-(u/4-1)} for x >= Y^{12} and Y large, where u = log x/log Y.
Corollary. Σ_{U1} θ(g_p)/p <= Σ_j C3 e^{1-u_j/4}/log(2^j) <= (C3 e/log 2)∫_{1/ε1 - o(1)}^∞ e^{-u/4} du/u <= C_U ε1 e^{-1/(4ε1)}.

## U1.1 Canonical decomposition
Fix p ∈ (x, 2x] with F(p) > x^{1/4}. Let ℓ* be the least prime with Π_{ℓ<=ℓ*} ℓ^{f_ℓ} > x^{1/4}, and g := Π_{ℓ<ℓ*} ℓ^{f_ℓ}. Then:
- (a) x^{1/4}/Y < g <= x^{1/4} (minimality; ℓ*^{f_ℓ*} <= Y);
- (b) ℓ* | p - 1, since f_{ℓ*} >= 1 by minimality;
- (c) g | p - 1;
- (d) for ℓ < ℓ* with ℓ ∤ g: v_ℓ(p-1) = 0, since f_ℓ = 0 and v_ℓ(M) >= 1, i.e. p ≢ 1 mod ℓ;
- (e) 2 | g (p odd), so ℓ* >= 3 and 2 ∉ L(g) := {ℓ < ℓ* : ℓ ∤ g};
- (f) the prime set of F(p) is primes(g) ∪ {ℓ*} ∪ primes(F_>), where F_> is the part from primes in (ℓ*, Y]. So θ(F(p)) = θ(g)θ(ℓ*)θ(F_>).
θ-expansion: θ(F_>) = Σ_{a | rad F_>} h(a), with h multiplicative, supported on squarefree a whose primes lie in (max(Q, ℓ*), Y], and h(ℓ) = (1 - ℓ^{-1/4})^{-1} - 1 <= 2ℓ^{-1/4}.
Therefore W(x) <= Σ_{ℓ*} Σ_g Σ_a θ(g)θ(ℓ*)h(a)·N(g, ℓ*, a), where
  N(g, ℓ*, a) := #{x < p <= 2x prime : p ≡ 1 mod g ℓ* a, p ≢ 1 mod ℓ for all ℓ ∈ L(g)}.
(The exact valuations at ℓ | g are dropped: this only loses a bounded factor. The valuation-0 conditions (d) are the essential sieve input.)

## U1.2 The sieve bound (q := g ℓ* <= x^{1/4}Y <= x^{1/3})
- Large a (a > x^{1/3}): N <= #{n ∈ (x, 2x] : n ≡ 1 mod qa} <= 3x/(qa), which is 0 if qa > 2x. Rankin: Σ_{a>x^{1/3}} h(a)/a <= Σ_{a>x^{1/3}} 2^{ω(a)} a^{-5/4} <= x^{-1/24} ζ(9/8)^2. With Σ_g θ(g)/g <= C log Y and Σ_{ℓ*<=Y} θ(ℓ*)/ℓ* <= C log log Y, the large-a total is <= C x^{1-1/24} log Y log log Y <= x^{1-1/48}. For log Y >= 12 this is below the bound of Proposition U1.
- Small a (a <= x^{1/3}, so qa <= x^{2/3} and gcd(a, q) = 1). Write p = 1 + qa·m, m in an interval of length X = x/(qa) >= x^{1/3}. Sift m by primes ℓ' <= w := x^{1/10} <= X^{3/10}:
  - ℓ' ∤ qa: remove m ≡ -(qa)^{-1} (p ≡ 0); for ℓ' ∈ L(g), also remove m ≡ 0 (p ≡ 1). These are two distinct classes;
  - ℓ' | qa: no condition.
  Here ω(ℓ') ∈ {0, 1, 2}, ω(ℓ') < ℓ' (ω = 2 only for ℓ' >= 3), |r_d| <= 2^{ω(d)}, and the dimension condition holds with κ = 2. Since p > x > w, every counted p survives. The upper-bound sieve of dimension 2 (Brun's or Selberg's; Halberstam–Richert, Sieve Methods, Thm 2.2) gives, with an absolute C,
    N(g, ℓ*, a) <= C X Π_{ℓ'<=w}(1 - ω(ℓ')/ℓ') = C (x/(qa))·(qa/φ(qa))·Π_{ℓ'<=w}(1 - 1/ℓ')·Π_{ℓ∈L(g)} (1 - 2/ℓ)/(1 - 1/ℓ)
                   <= C' x/(φ(q)φ(a) log x)·Π_{ℓ∈L(g)} (1 - 1/(ℓ-1))      (Mertens; all primes of qa are <= Y < w).
- Sum over a: Σ_a h(a)/φ(a) <= Π_{ℓ>Q}(1 + 2ℓ^{-1/4}/(ℓ-1)) =: B1 < ∞.

## U1.3 Rankin merge over g (fixed ℓ*), σ := 1/log ℓ*
By (a), 1 <= (gY/x^{1/4})^σ. With g ranging over integers composed of primes < ℓ* and ℓ^{v_ℓ(g)} <= Y:
  Σ_g θ(g)/φ(g)·Π_{L(g)}(1 - 1/(ℓ-1)) <= (Y/x^{1/4})^σ·Π_{ℓ<ℓ*} β_ℓ,
  β_ℓ := (1 - 1/(ℓ-1))·1[ℓ ≠ 2] + θ(ℓ)Σ_{k>=1} ℓ^{kσ}/φ(ℓ^k).
- For ℓ < ℓ*: ℓ^σ <= e, and Σ_{k>=1} ℓ^{kσ}/φ(ℓ^k) = (ℓ^σ/(ℓ-1))/(1 - ℓ^{σ-1}).
- For ℓ >= 7: 1/(1 - ℓ^{σ-1}) <= 1 + 2e/ℓ, so β_ℓ <= 1 + (θ(ℓ)ℓ^σ - 1)/(ℓ - 1) + 4e^2/ℓ^2. For ℓ <= 5 (and ℓ < ℓ*): ℓ^{σ-1} <= e^{log ℓ/log ℓ*}/ℓ with ℓ* >= nextprime(ℓ), giving 2^{σ-1} <= 0.94, 3^{σ-1} <= 0.66, 5^{σ-1} <= 0.46. So β_2, β_3, β_5 are each bounded by an absolute constant (<= 2·Σ_k 0.94^k·2 < 70).
- Σ_{ℓ<ℓ*} (ℓ^σ - 1)/(ℓ - 1) <= Σ_{ℓ<ℓ*} 2eσ log ℓ/ℓ <= 2e(1 + O(1/log ℓ*)) (Mertens, Σ_{ℓ<v} log ℓ/ℓ = log v + O(1)).
- Σ_ℓ (θ(ℓ) - 1)ℓ^σ/(ℓ-1) <= Σ_{ℓ>Q} 4eℓ^{-5/4} < ∞.
So Π_{ℓ<ℓ*} β_ℓ <= B2, absolute (given Q). Note the sieve factor 1 - 1/(ℓ - 1) cancels the 1 + 1/ℓ of the plain Rankin sum prime by prime; that is why there is no log ℓ* loss. With (Y/x^{1/4})^σ = exp(-(u/4 - 1)/t), t := log ℓ*/log Y ∈ (0, 1]:
  W(x) <= C'B1B2 (x/log x) Σ_{3<=ℓ*<=Y} (θ(ℓ*)/(ℓ*-1))·e^{-a/t(ℓ*)} + x^{1-1/48},  a := u/4 - 1.

## U1.4 The ℓ*-sum
Let f(t) = e^{-a/t}, which is increasing on (0, 1] with f(1) = e^{-a}. Write Σ_{ℓ<=v} 1/ℓ = log log v + b + R(v), |R(v)| <= c0/log v. Partial summation:
  Σ_{ℓ<=Y} f(log ℓ/log Y)/ℓ = ∫_{2}^{Y} f(log v/log Y) dv/(v log v) + [f R]_2^Y - ∫ R df
    <= ∫_0^1 e^{-a/t} dt/t + c0 e^{-a}/log Y + (c0/log Y)∫_0^1 (a/t^3) e^{-a/t} dt
    = E_1(a) + (c0/log Y)e^{-a}(2 + 1/a) <= 2e^{-a}  (a >= 1, Y large),
using E_1(a) <= e^{-a}/a and ∫_0^1 (a/t^3)e^{-a/t} dt = ∫_1^∞ a s e^{-as} ds = e^{-a}(1 + 1/a). With θ(ℓ*) <= 2 and 1/(ℓ*-1) <= 2/ℓ*, the ℓ*-sum is <= 8e^{-a}. This proves Proposition U1 with C3 = 8C'B1B2 + 1. ∎

## Remarks
- No GRH and no Poisson–Dirichlet input; only Brun–Titchmarsh-strength sieve upper bounds, Mertens, and Rankin.
- U1's count holds for all p with F(p) > p^{1/4}; the no-excess and t_p hypotheses only serve to place U1 primes above Y^{1/ε1}.
- Atom lemma small-d branch (being re-refereed; my independent read, no gap found).
  - Its conclusion is T_K(H) <= C d^{2K-A} with K = K_A ≈ 2^{O(A/δ)}. At fixed k no saving above k - 1 is possible (T_k >= k! d^k), so arbitrary A forces K -> ∞. This does not contradict the published fixed-k Stepanov-type energy bounds (k = 2, 3).
  - The flattening step never uses |H| >= p^δ. It needs only p >= n^2 (n <= d^{A+4δ}), so that ≥ n^2 eligible scalars fit in F_p for the collision count. The orbit Cauchy–Schwarz, scalar closure and ratio pivot (|S|^{2^J}, J = J_A bounded) are standard.
  - The survey data (max r_8 ≈ 105 d^4 + d^8/p) are consistent with it.
  - Load-bearing uses in Theorem R: §0 (tiny orders d_p < p^{1/(2A+2)}) and U5. Without that branch, those two items would need T_3 <= d^{4-η}, which is open.

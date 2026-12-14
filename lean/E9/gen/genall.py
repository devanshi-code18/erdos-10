L = ['import E9.R2.D%d' % d for d in range(25, 401)]
L.append('''
/-!
# Paper v22, Proposition 10.9 `prop:barriers-r2data`, range `25 ≤ d ≤ 400`

For every prime `q` with `ord_q(2) = d`, `25 ≤ d ≤ 400`: `R₂(q) ≤ 17` if `q ≥ d²` and `R₂(q) ≤ 11`
if `q ≥ d⁴` (`r2data_25_400`). With `Erdos10.E2.R2.r2data_le_24` (same `r2`, verbatim) this covers the
paper's range `8 ≤ d ≤ 400` (1049 primitive prime factors; 1030 of them have `25 ≤ d ≤ 400`).
Each `E9.R2.D<d>` holds the complete factorization of `primPart d es` (the primitive part of
`2^d - 1`, up to intrinsic factors), Pocklington certificates for its primes, and one kernel check
`dCheck d es fs certs = true` (`decide +kernel`).
-/

namespace Erdos10.E9.R2

/-- **Proposition 10.9, `25 ≤ d ≤ 400`.** -/
theorem r2data_25_400 (d : ℕ) (hd1 : 25 ≤ d) (hd2 : d ≤ 400) (q : ℕ) (hq : q.Prime)
    (hord : orderOf (2 : ZMod q) = d) :
    (d ^ 2 ≤ q → ∀ c, c ≠ 0 → r2 q d c ≤ 17) ∧ (d ^ 4 ≤ q → ∀ c, c ≠ 0 → r2 q d c ≤ 11) := by
  interval_cases d''')
for d in range(25, 401):
    L.append('  · exact D%d.bound q hq hord' % d)
L.append('\nend Erdos10.E9.R2\n')
open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'E9', 'R2All.lean'), 'w').write('\n'.join(L))

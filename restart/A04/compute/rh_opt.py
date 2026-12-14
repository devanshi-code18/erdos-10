# Optimum of c(c') = 1/2 - (1/2 - c')/(2 - H(c'))  (RH + digit-sparse block shifts), and the general
# reduction c = (1-th)c' + th/2  s.t. (1-th)(1-H(c')) <= delta(th)
from math import log2
from fractions import Fraction
H=lambda p: 0 if p<=0 else -p*log2(p)-(1-p)*log2(1-p)
best=min((0.5-(0.5-c)/(2-H(c)),c) for c in [i/100000 for i in range(1,50000)])
c=best[1]; u=1/(2-H(c))
print(f"RH: c*={best[0]:.5f} at c'={c:.5f}, u={u:.4f}, block exponent theta=1-u={1-u:.4f}")

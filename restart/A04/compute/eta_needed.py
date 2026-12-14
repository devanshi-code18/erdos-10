# Unconditional R1 via zero density: first moment over the union of digit-indexed blocks.
# Zeros at sigma=1-s, height <= T=n^u (u=1-theta). Contribution handled if EITHER
#  pointwise (needs sup|K_S'(t)| <= |S'| t^{-eta}):   s(uA-1) < u*eta
#  Cauchy-Schwarz with sum_gamma |K|^2 <= T|S'|:      s(2-uA) > u(1-H(c'))  [and s=1/2 term: u(2-H)<1]
# A(sigma): best of Ingham 3/(2-s), Guth-Maynard 30/13, Huxley 3/(3s-1) (s>=3/4), Heath-Brown 9/(7s-1) (s>=11/14)
from math import log2
H=lambda p: 0 if p<=0 else -p*log2(p)-(1-p)*log2(1-p)
def A(sig):
    c=[3/(2-sig), 30/13]
    if sig>=0.75: c.append(3/(3*sig-1))
    if sig>=11/14: c.append(9/(7*sig-1))
    return min(c)
def eta_needed(theta,cp):
    u=1-theta; h=H(cp)
    if u*(2-h)>=1: return None
    need=0.0
    for i in range(1,5000):
        s=0.5*i/5000; sig=1-s; a=A(sig)
        if s*(2-u*a) > u*(1-h): continue
        need=max(need, s*(u*a-1)/u)
    return need
best=[]
for ti in range(20,52):
    theta=ti/100
    for ci in range(1,300):
        cp=ci/1000; c=(1-theta)*cp+theta/2
        if c>=0.258: break
        e=eta_needed(theta,cp)
        if e is not None: best.append((e,c,theta,cp))
best.sort()
for e,c,t,cp in best[:8]: print(f"eta>={e:.4f}  gives c={c:.4f} (theta={t}, c'={cp})")
for target in [0.257,0.25,0.24]:
    b=min((x for x in best if x[1]<=target), default=None); print(target, b)
print("--- with eta capped by typical Bernoulli(c') decay log2(1/(1-c')) and by H(c')/2:")
ok=[(e,c,t,cp) for e,c,t,cp in best if e<=min(log2(1/(1-cp)),H(cp)/2)]
print(sorted(ok,key=lambda x:x[1])[:5] if ok else "none: unconditional R1 via zero density fails even with optimal-typical digital decay")
print("min over (theta,c') of eta_needed - log2(1/(1-c')):", min((e-log2(1/(1-cp)),c,t,cp) for e,c,t,cp in best))

# Lower bounds for #{p < X : s_2(p) <= lam*log2 X} >= X^{e(lam)-eps} from (D)-type inputs (windows of length X^theta,
# prefix of weight beta in the top (1-theta) bits; need #windows > #deficient = X^{gamma(theta)}).
import B
def e_from(lam, gam_fun, thetas):
    best=-1
    for th in thetas:
        beta=lam-th/2
        if beta<0 or beta>(1-th)/2: continue
        nwin=(1-th)*B.H(beta/(1-th))
        g=gam_fun(th)
        if g is None or nwin<=g: continue
        best=max(best, th+nwin)
    return best
RH=lambda th: (1-2*th) if th<=0.5 else 0.0
TH=[t/2000 for t in range(1,1000)]
print(" lam   H(lam)  e_RH    e_Jarv(0.45/0.5)  e_GRHpieces")
for lam in [0.237,0.24,0.25,0.26,0.28,0.30,0.33,0.36,0.40,0.45,0.5]:
    eJ=max(e_from(lam,lambda th: 0.18 if abs(th-0.45)<1e-9 else None,[0.45]), e_from(lam,lambda th: 0.07 if abs(th-0.5)<1e-9 else None,[0.5]))
    eG=0.5+0.5*B.H(2*lam-0.5) if lam>=0.25 else -1
    print(f"{lam:5.3f} {B.H(lam):7.4f} {e_from(lam,RH,TH):7.4f} {eJ:9.4f}        {eG:7.4f}")

# DV with loss X^kappa (variance <= X^kappa * diagonal). Find largest kappa that still beats a target coefficient.
import B, math
def best_coef(kappa):
    best=9
    for i in range(0,51,1):
        q=i/100; s=math.log2(2*(q*q+(1-q)**2))
        for t in range(5,999,3):
            th=t/1000
            g=1-2*th+th*s+kappa
            if g>=1-th: continue
            c=q*th+(1-th)*B.Hinv(max(g,0)/(1-th))
            best=min(best,c)
    return best
for kappa in (0,0.02,0.05,0.1,0.15,0.2,0.25):
    print(f"kappa={kappa}: best coef {best_coef(kappa):.4f}")
for target in (0.2368378,0.23,0.2,0.15):
    lo,hi=0.0,1.0
    for _ in range(25):
        m=(lo+hi)/2
        if best_coef(m)<target: lo=m
        else: hi=m
    print(f"target {target}: kappa* ~ {lo:.4f}")

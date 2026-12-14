# Hybrid explicit-formula (linear-regime digit bits, benefit R(u)) + counting (benefit H(u)/2) optimization.
import math, numpy as np
H=lambda u: 0 if u<=0 or u>=1 else -u*math.log2(u)-(1-u)*math.log2(1-u)
# R(u) from M=24 FFT numerics (diff_small_u.py / diff_digitset.py), linear interpolation; R(0)=0
pts=[(0,0),(0.042,0.104),(0.083,0.193),(0.125,0.27),(0.167,0.338),(0.208,0.397),(0.25,0.449),(0.292,0.493),(0.4,0.5547),(0.5,0.6)]
us=[p[0] for p in pts]; Rs=[p[1] for p in pts]
R=lambda u: float(np.interp(u,us,Rs))
def opt(Rfun):
    best=(9,None)
    for th in np.linspace(0.2,0.5,61):
        for f2 in np.linspace(0,0.5,26):   # fraction of the (1-th) top bits in linear regime (<=1/2)
            m1=(1-th)*(1-f2); m2=(1-th)*f2
            for u1 in np.linspace(0,0.3,61):
                need=0.5-th-0.5*m1*H(u1)
                if need<=0: u2=0.0
                elif m2==0: continue
                else:
                    # smallest u2 with m2*R(u2)>=need
                    grid=np.linspace(0,0.5,501); ok=[g for g in grid if m2*Rfun(g)>=need]
                    if not ok: continue
                    u2=ok[0]
                c=u1*m1+u2*m2+th/2
                if c<best[0]: best=(c,(round(th,3),round(f2,2),round(u1,3),round(u2,3)))
    return best
print("R=H/2 (control):",opt(lambda u:H(u)/2))
print("R numeric M=24 :",opt(R))

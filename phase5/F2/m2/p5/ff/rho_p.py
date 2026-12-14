# L^p growth rates rho_p(q) of the tilt: sum_{k mod 2^b} prod |g((k+v)/2^i)|^p ~ 2^{rho_p b}; rho_1 = r*, rho_2 = s(q).
import math, sys
def rate(q, p, m=12, iters=300):
    n=1<<m; w=1.0/n; rows=[]
    for i in range(n):
        ent=[]
        for k0 in (0,1):
            c=(k0+(i+0.5)*w)/2.0
            val=math.hypot((1-q)+q*math.cos(2*math.pi*c), q*math.sin(2*math.pi*c))**p
            ent.append((int((k0+i*w)/2.0*n), val))
        rows.append(ent)
    h=[1.0]*n; lam=1
    for _ in range(iters):
        nh=[sum(v*h[j] for j,v in r) for r in rows]; lam=max(nh); h=[x/lam for x in nh]
    return math.log2(lam)
if __name__=='__main__':
    for q in [float(x) for x in sys.argv[1:]]:
        s=math.log2(2*(q*q+(1-q)**2))
        print(q, "s=%.4f"%s, " ".join("p=%.2f:%.4f"%(p,rate(q,p)) for p in (1,1.1,1.25,1.5,1.75,2)))

import numpy as np, math, sys
def absg(q,t): return np.sqrt((1-q)**2+q**2+2*q*(1-q)*np.cos(2*np.pi*t))
def BL(q,L,v=0.0):
    A=np.ones(1); 
    for k in range(L):
        r=np.arange(1<<k)
        g0=absg(q,(r+v)/2**(k+1)); g1=absg(q,(r+(1<<k)+v)/2**(k+1))
        A=np.concatenate([A*g0,A*g1])
    return A.sum()
for q in [0.2368,0.24,0.46677,0.5]:
    out=[]
    prev=None
    for L in [16,18,20,22,24,26]:
        b0=BL(q,L,0.0); bv=max(BL(q,L,v) for v in [0.13,0.37,0.61,0.89])
        out.append((L,math.log2(b0)/L, math.log2(bv)/L, (math.log2(b0)-prev)/2 if prev else float('nan')))
        prev=math.log2(b0)
    print(f"q={q}: L: log2 B_L(0)/L, log2 max_v B_L(v)/L, local slope of log2 B_L(0)")
    for L,a,b,s in out: print(f"   L={L} {a:.4f} {b:.4f} slope {s:.4f}")

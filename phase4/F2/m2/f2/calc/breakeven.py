from math import log2
def H(x): return 0.0 if x<=0 or x>=1 else -x*log2(x)-(1-x)*log2(1-x)
def Hinv(y):  # inverse on [0,1/2]
    lo,hi=0.0,0.5
    for _ in range(200):
        m=(lo+hi)/2
        if H(m)<y: lo=m
        else: hi=m
    return (lo+hi)/2
def coef(th,g):  # coefficient from (D) with (theta,gamma)
    return th/2+(1-th)*Hinv(g/(1-th))
astar=coef(0.45,0.18)
#print("alpha* =",astar, " single-interval threshold 2*alpha* =",2*astar)
#print("Jarviniemi (0.5,0.07):",coef(0.5,0.07))
def gstar(th):  # largest gamma with coef<astar
    b=astar-th/2
    if b<=0: return None
    return (1-th)*H(b/(1-th))
#print(" theta  g*(theta)  gamma_lin  coef(lin)  gamma_RH=1-2th coef(RH)")
if 0:
 for th in [0.30,0.35,0.3922,0.40,0.42,0.44,0.45,0.46,0.47,0.48,0.49,0.50,0.51,0.515]:
    gl=0.18-2.2*(th-0.45)
    gr=1-2*th
    print(f"{th:6.4f} {gstar(th):9.5f} {gl:9.5f} {coef(th,max(gl,0)) if 0.45<=th<=0.5 else float('nan'):9.5f} {gr:9.5f} {coef(th,gr):9.5f}")
# RH optimum
best=min((coef(t/10000,1-2*t/10000),t/10000) for t in range(2000,5000))
#print("RH optimum",best)
# LH (Gafni-Tao: mu<=1-theta/2 -> gamma=1-3theta/2)
best=min((coef(t/10000,max(0,1-1.5*t/10000)),t/10000) for t in range(1000,6600))
#print("LH-type mu<=1-th/2 optimum",best)

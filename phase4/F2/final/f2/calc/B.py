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

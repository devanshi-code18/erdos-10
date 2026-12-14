# 4-factor bad region: a1<=a2<=a3<=a4 < s, sum=1, no pair sum in [s,1-s] (triples are 1-a_i >= 1-s automatically).
# loss4 = int da1 da2 da3/(a1 a2 a3 a4), with a1 >= eps (smaller primes are absorbed by the fundamental lemma / Type I).
import math
def s_of(q): return math.log2(2*(q*q+(1-q)**2))
def loss4(s,eps=0.005,n=400):
    h=(s-eps)/n; tot=0.0
    for i in range(n):
        a1=eps+(i+0.5)*h
        for j in range(i,n):
            a2=eps+(j+0.5)*h
            for k in range(j,n):
                a3=eps+(k+0.5)*h; a4=1-a1-a2-a3
                if a4<a3 or a4>=s: continue
                bad=True
                for x,y in ((a1,a2),(a1,a3),(a1,a4),(a2,a3),(a2,a4),(a3,a4)):
                    if s<=x+y<=1-s: bad=False;break
                if bad: tot+=h**3/(a1*a2*a3*a4)
    return tot
for q in (0.2368,0.22,0.2):
    s=s_of(q); print(f"q={q} s={s:.4f} loss4(eps=0.005)={loss4(s):.4f}")

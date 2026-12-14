# Loss from products p1 p2 p3 (p_i = x^{a_i}) with no sub-product in the Type II window [s, 1-s], all a_i < s
# (Type I handles everything with a factor/sub-product >= 1-s or the smooth part below; Heath-Brown/Harman style).
# loss = int_{a1<=a2<=a3, a1+a2+a3=1, a3<s} da1 da2 / (a1 a2 a3)   (relative to x/log x).  4-factor regions checked crudely.
import math, itertools
def loss3(s,n=1500):
    tot=0.0; h=1.0/n
    for i in range(1,n):
        a1=i*h
        for j in range(i,n):
            a2=j*h; a3=1-a1-a2
            if a3<a2 or a3>=s: continue
            tot+=h*h/(a1*a2*a3)
    return tot
def s_of(q): return math.log2(2*(q*q+(1-q)**2))
for q in (0.2451,0.24,0.2368,0.235,0.23,0.22,0.2):
    s=s_of(q)
    print(f"q={q}: s={s:.4f}  3-factor loss={loss3(s):.4f}")

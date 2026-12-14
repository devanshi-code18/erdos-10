# Harman losses for Type II window W = [s, (1-s)/(1+s)] U [2s/(1+s), 1-s]  ("long window" M-R heuristic), Type I level 1-s.
import math, itertools, sys
sys.path.insert(0,'.')
import harmanW as H
def inW(t,s):
    a=(1-s)/(1+s)
    return (s<=t<=a) or (1-a<=t<=1-s)
H.inW=inW
for q in (0.25,0.2368,0.23,0.22,0.2116):
    s=H.s_of(q); l=H.loss(s,n2=4000,n3=400,n4=120)
    print(f"q={q} s={s:.4f} W=[{s:.3f},{(1-s)/(1+s):.3f}]u[{2*s/(1+s):.3f},{1-s:.3f}] loss2={l[0]:.3f} loss3={l[1]:.3f} loss4={l[2]:.3f} total={sum(l):.3f}")

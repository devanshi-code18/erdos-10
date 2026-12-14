import math, sys
from sympy import primerange, n_order
from math import lcm
rows=[]
for H in [36,48,60,72,90]:
  for c in [4,8,16,32]:
    Y=c*H
    allp=list(primerange(3,Y+1)); ords={q:n_order(2,q) for q in allp}
    for th in [0.35,0.5]:
      m=int(Y**th); L=1
      for i in range(1,m+1): L=lcm(L,i)
      F=[q for q in allp if L%ords[q]==0]
      bits=sum(math.log2(q) for q in F)
      # baseline all primes <= Yb with same bits
      acc=0; Yb=3
      for q in allp+list(primerange(Y+1,40*Y)):
          if acc+math.log2(q)>bits: break
          acc+=math.log2(q); Yb=q
      name=f"F_H{H}_c{c}_t{int(th*100)}"
      open(f"sets/{name}.txt","w").write("\n".join(map(str,F))+"\n")
      open(f"sets/B_{name}.txt","w").write("\n".join(map(str,primerange(3,Yb+1)))+"\n")
      rows.append((H,c,th,m,len(F),len(allp),bits/H,Yb))
      print(f"H={H} Y={Y} theta={th} m={m} clique primes {len(F)}/{len(allp)} ({len(F)/len(allp):.2f}) bits={bits/H:.1f}H baseline all primes <= {Yb}",flush=True)

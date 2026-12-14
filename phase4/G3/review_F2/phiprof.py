import collections, math, cmath
def load(L):
    T=collections.defaultdict(float)
    for l in open('ctable.txt'):
        b,k,c,s=l.split()
        if int(b)<=L: T[int(k)]+=float(s)
    return T
for q in [0.5,0.46677]:
  rho=q/(1-q)
  print(f"q={q}: |R-1|*1e4 vs phi (rows) and L (cols); 'rand' = sqrt(L ln2 * sum_n |w|^2)/|main| estimate at L=32")
  Ls=[24,26,28,30,32]; Ts={L:load(L) for L in Ls}
  for phi in [0,0.1,0.2,0.3,0.4,0.5,0.6,0.7,0.8,1.0,1.2,1.5]:
    row=[]
    for L in Ls:
      z=rho*cmath.exp(1j*phi); num=sum(s*z**k for k,s in Ts[L].items()); main=2*z/(1+z)*(1+z)**L
      row.append(abs(num/main-1))
    L=32; z=rho*cmath.exp(1j*phi); main=abs(2*z/(1+z)*(1+z)**L); rnd=math.sqrt(L*math.log(2)*2*rho**2*(1+rho**2)**(L-1))/main
    print(f"  phi={phi:.2f} (C at L=32: {phi*math.sqrt(32):.2f}) "+" ".join(f"{1e4*r:9.2f}" for r in row)+f"   rand~{1e4*rnd:8.2f}")

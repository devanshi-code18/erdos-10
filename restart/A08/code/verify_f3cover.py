# Independent check of the F_3[t] covering: build f by CRT, test random lifts f of degree n:
# every h with wt(h) <= 2 gives f + h reducible (direct irreducibility test), i.e. d_3(f) >= 3.
import random, re
import galois
GF3=galois.GF(3)
lines=open('./A08/data/f3_covering_m4.txt').read().strip().split('\n')
T=galois.Poly([1,0],field=GF3)
mods=[];res=[]
for ln in lines:
    Qs=re.search(r"Q=(.*) e=",ln).group(1); rho=int(re.search(r"rho=(\d+)",ln).group(1))
    Q=galois.Poly.Str(Qs,field=GF3) if hasattr(galois.Poly,'Str') else eval(Qs)
    d=Q.degree
    # rho integer -> polynomial of degree < d, base-3 digits with a_0 = least significant
    coeffs=[]; x=rho
    for i in range(d): coeffs.append(x%3); x//=3
    R=galois.Poly(coeffs[::-1] if coeffs else [0],field=GF3)
    mods.append(Q); res.append(R)
# extra conditions: f == 0 mod t; f == -1 mod Q1, f == -2 mod Q2 with Q1,Q2 unused irreducibles
used=set(str(q) for q in mods)
extra=[]
for cand in galois.irreducible_polys(3,3):
    if str(cand) not in used and cand!=T:
        extra.append(cand)
    if len(extra)==2: break
mods+= [T, extra[0], extra[1]]
res += [galois.Poly([0],field=GF3), galois.Poly([2],field=GF3), galois.Poly([1],field=GF3)]
M=galois.Poly([1],field=GF3)
for Q in mods: M=M*Q
A=galois.Poly([0],field=GF3)
for Q,R in zip(mods,res):
    Mi=M//Q
    inv=pow(Mi % Q, -1, Q) if False else None
    # extended gcd inverse
    g,s,_=galois.egcd(Mi % Q, Q)
    inv=(s* pow(g.coeffs[0],-1)) if False else s//g
    A=(A + R*inv*Mi) % M
for Q,R in zip(mods,res): assert A % Q == R % Q, (Q,R)
print("deg modulus",M.degree,"; CRT ok")
random.seed(7)
for trial in range(4):
    n=M.degree+random.randint(1,6)
    u=galois.Poly([1]+[random.randrange(3) for _ in range(n-M.degree)],field=GF3)
    f=A+M*u
    f=f*pow(int(f.coeffs[0]),-1,3) if int(f.coeffs[0])!=1 else f
    assert f.degree==n
    bad=0; tested=0
    for c0 in range(3):
        for a in range(1,n):
            for c in range(3):
                for b in [0]:
                    h=galois.Poly.Degrees([a,0],coeffs=[c,c0],field=GF3) if c else galois.Poly([c0],field=GF3)
                    g=f+h; tested+=1
                    if g.degree==n and g.is_irreducible(): bad+=1
    # also wt-2 h without constant term are divisible by t (f(0)=0): check f(0)
    print("trial",trial,"n",n,"f(0)=",int(f.coeffs[-1]),"tested",tested,"irreducible found",bad,flush=True)

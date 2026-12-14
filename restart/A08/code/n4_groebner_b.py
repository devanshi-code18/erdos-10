import sympy as sp
t,u,be,de,ga,x,y,x3,y3,cinv=sp.symbols('t u be de ga x y x3 y3 cinv')
def sqconds(D,xx,yy):
    D=sp.Poly(D,u); lc=D.LC()
    T=sp.Poly(sp.expand(lc*(u**2+xx*u+yy)**2),u)
    return [sp.expand(D.coeff_monomial(u**i)-T.coeff_monomial(u**i)) for i in range(4)]
def analyze(f,label):
    co=sp.Poly(f,t).all_coeffs()[::-1]   # c0..c4
    g1=sp.expand(f-co[1]*t)               # line 1 base
    D1=sp.discriminant(g1+u*t,t)
    g3=sp.expand(f-co[3]*t**3)            # line 3 base; reversal (monic): t^4 g3(1/t)/g3(0)
    r3=sp.expand(sp.expand(t**4*g3.subs(t,1/t))/co[0])
    D3=sp.discriminant(sp.expand(r3+u*t),t)
    E=sqconds(D1,x,y)+[sp.numer(sp.together(e)) for e in sqconds(D3,x3,y3)]+[ga*cinv-1]
    G=sp.groebner(E,x,y,x3,y3,cinv,be,de,ga,order='lex')
    el=[g for g in G.exprs if not any(g.has(v) for v in (x,y,x3,y3,cinv))]
    print(label,"unit ideal:",G.exprs==[1],"eliminant:",el[:4])
# D4 case: f = h^2 + de*h + ga, h = t^2 + be*t
h=t**2+be*t
analyze(sp.expand(h**2+de*h+ga),"D4")
# C4 case: translates of t^4
analyze(sp.expand((t+be)**4+ga),"C4")

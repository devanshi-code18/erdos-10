import sympy as sp
t,u,a,b,d,c=sp.symbols('t u a b d c')
g=t**4+a*t**3+b*t**2+d          # f with coefficient of t removed (line a=1); f(0)=d != 0
D1=sp.Poly(sp.discriminant(g+u*t,t),u)
gs=sp.expand(t**4*g.subs(t,1/t)/d)  # reversal (monic), line 1 of reversal = line 3 of f
D3=sp.Poly(sp.discriminant(sp.expand(gs+u*t),t),u)
print("deg",D1.degree(),D3.degree())
# condition: D(u) = lc * (u^2 + x u + y)^2
x,y=sp.symbols('x y')
def sqconds(D):
    lc=D.LC()
    target=sp.Poly(sp.expand(lc*(u**2+x*u+y)**2),u)
    eqs=[sp.expand(D.coeff_monomial(u**i)-target.coeff_monomial(u**i)) for i in range(4)]
    return eqs
E1=sqconds(D1)
G=sp.groebner([sp.numer(sp.together(e)) for e in E1]+[d*c-1],x,y,c,a,b,d,order='lex')
print("line1 square conditions eliminate to:", [gg for gg in G.exprs if not gg.has(x) and not gg.has(y) and not gg.has(c)][:5])
x3,y3=sp.symbols('x3 y3')
def sqconds2(D,xx,yy):
    lc=D.LC()
    target=sp.Poly(sp.expand(lc*(u**2+xx*u+yy)**2),u)
    return [sp.numer(sp.together(sp.expand(D.coeff_monomial(u**i)-target.coeff_monomial(u**i)))) for i in range(4)]
E3=sqconds2(D3,x3,y3)
allE=[sp.numer(sp.together(e)) for e in E1]+E3+[d*c-1]
G2=sp.groebner(allE,x,y,x3,y3,c,a,b,d,order='lex')
elim=[gg for gg in G2.exprs if not any(gg.has(v) for v in (x,y,x3,y3,c))]
print("both lines square: eliminant in (a,b,d):", elim)
print("is unit ideal:", G2.exprs==[1])

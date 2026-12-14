# Check: for odd m>=3, the Aurifeuillian halves of Phi_{4m}(2)-part: L=2^m-2^{(m+1)/2}+1, M=2^m+2^{(m+1)/2}+1
# satisfy {N(1-g^m), N(1-(-g)^m)} = {L, M} with g = 1+i, and primitive primes of N(Phi_m(+-g)) have ord_p(2) = 4m and lie in the matching half.
from sympy import cyclotomic_poly, Symbol, factorint, n_order, expand, I, re, im, Poly
x=Symbol('x')
def gauss_pow(a,b,n):  # (a+bi)^n as integer pair
    ra,rb=1,0
    for _ in range(n): ra,rb=ra*a-rb*b, ra*b+rb*a
    return ra,rb
def phi_at(m,a,b):
    P=Poly(cyclotomic_poly(m,x),x).all_coeffs()[::-1]  # low to high
    sr,si=0,0; pr,pi=1,0
    for c in P:
        sr+=c*pr; si+=c*pi
        pr,pi=pr*a-pi*b, pr*b+pi*a
    return sr,si
bad=0
for m in range(3,80,2):
    L=2**m-2**((m+1)//2)+1; M=2**m+2**((m+1)//2)+1
    halves=[]
    for s in (1,-1):
        gr,gi=gauss_pow(s,s,m); N=(1-gr)**2+gi**2; halves.append(N)
        fr,fi=phi_at(m,s,s); NF=fr*fr+fi*fi
        for p in factorint(NF):
            if (m%p)==0: continue
            if n_order(2,p)!=4*m or N%p!=0: bad+=1; print('bad',m,s,p)
    if sorted(halves)!=sorted([L,M]): bad+=1; print('halves mismatch',m)
print('checked odd m<80; problems:',bad)

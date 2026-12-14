import json, math
d=json.load(open('jointcov_M5040.json')); ch=d['choice']
ps=[c[0] for c in ch]; assert len(set(ps))==len(ps)
q, q2 = 1000003, 1000033
assert q not in ps and q2 not in ps
# congruences on n: n = 0 mod 4; n = 1 + N_p mod p; N = n-1 = 0 mod q^2; m = n/2 - 1 = 0 mod q2  (n = 2 mod 2*q2 -> n = 2 mod q2 since n even)
cong=[(0,4)]+[((1+Np)%p,p) for p,t,Np,b,c in ch]+[(1,q*q),(2,q2)]
n0,Q=0,1
for r,m in cong:
    x=((r-n0)*pow(Q,-1,m))%m; n0+=Q*x; Q*=m
print('log10 Q', round(math.log10(Q),1))
cert=ps+[q,q2]
def LB(m):
    v=0
    while m%2==0: m//=2; v+=1
    for p in cert:
        while m%p==0: m//=p; v+=1
    return v+(1 if m>1 else 0)
import random
for trial in range(3):
    n=n0+Q*random.randrange(10**6,10**7)
    L=n.bit_length(); bad=[]
    shifts=[0]+[1<<a for a in range(L)]+[(1<<a)+(1<<b) for a in range(L) for b in range(a+1,L)]
    for s in shifts:
        if s<=n-2 and LB(n-s)<3: bad.append(s)
    print('n bits',L,'shifts checked',len(shifts),'with certified Omega<3:',len(bad))
json.dump({'n0':str(n0),'Q':str(Q),'cert_primes':cert},open('jointcov_M5040_crt.json','w'))

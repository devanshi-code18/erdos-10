# kappa_3 = sum over primes q with ord_q(2)=2^{r+1} (factors of F_r, r<=11) of rho_3(q) (exact for d<=256, else bound (1+M_q)/d^2)
import gmpy2
F={5:[641,6700417],6:[274177,67280421310721],7:[59649589127497217,5704689200685129054721],
8:[1238926361552897],9:[2424833,7455602825647884208337395736200454918783366342657],
10:[45592577,6487031809,4659775785220018543264560743076778192897],
11:[319489,974849,167988556341760475137,3560841906445833920513]}
for r in range(5):F[r]=[2**(2**r)+1]
# add cofactors
for r in range(5,12):
    m=2**(2**r)+1
    for q in F[r]: assert m%q==0; m//=q
    if m>1: F[r].append(m)
tot=0
for r in range(12):
    d=2**(r+1)
    for q in F[r]:
        assert gmpy2.is_prime(q,25), (r,q)
        H=[pow(2,i,q) for i in range(d)]
        if d<=128:
            cnt={}
            for x in H:
                for y in H:
                    s=(x+y)%q
                    for z in H:
                        t=(s+z)%q; cnt[t]=cnt.get(t,0)+1
            rho=max(cnt.values())/d**3; how='exact'
        else:
            cnt={}
            for x in H:
                for y in H:
                    s=(x+y)%q
                    if s: cnt[s]=cnt.get(s,0)+1
            M=max(cnt.values()); rho=(1+M)/d**2; how='bound M=%d'%M
        tot+=rho
        print(r,d,str(q)[:25],"%.6f"%rho,how,flush=True)
print("sum r<=11:",tot)

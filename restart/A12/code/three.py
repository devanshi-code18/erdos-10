import gmpy2
xs=list(map(int,open('e2odd_2p36.txt')))
res=[]
for n in xs:
    L=n.bit_length(); cnt=0; tot=0
    for a in range(1,L):
        for b in range(a+1,L):
            for c in range(b+1,L):
                s=(1<<a)+(1<<b)+(1<<c)
                if s<n:
                    tot+=1; cnt+=gmpy2.is_prime(n-s)
    res.append((n,L,tot,cnt))
for r in res: print(*r, "%.3f"%(r[3]/r[2]))
print("min count", min(r[3] for r in res))

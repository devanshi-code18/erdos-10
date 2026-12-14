import sys
M=int(sys.argv[1]); PMAX=int(sys.argv[2]); ABS=int(sys.argv[3])
def primes_upto(N):
    s=bytearray([1])*(N+1); s[0]=s[1]=0
    for i in range(2,int(N**0.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(3,N+1) if s[i]]
divs=[d for d in range(1,M+1) if M%d==0]
have=set()
for p in primes_upto(PMAX):
    if pow(2,M,p)!=1: continue
    t=next(d for d in divs if pow(2,d,p)==1); have.add(t); print(t,p)
if ABS:
    for d in divs:
        if d not in (1,6) and d not in have: print(d,-d)

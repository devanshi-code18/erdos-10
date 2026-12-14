# CHECK: n = 2^(2^m) - 1: every n - 2^b - 2^c with 1 <= b < c < L = floor(log2(n/4)) is composite (Fermat factor F_{v2(c-b)}),
# while #{37-rough members} is large. Also report whether some n - 2^(b+1) is prime (repeated exponent, not covered).
from math import gcd, log, prod
from family_stats import is_prime
P37=prod([2,3,5,7,11,13,17,19,23,29,31,37]); V37=prod(1-1/p for p in [2,3,5,7,11,13,17,19,23,29,31,37])
for m in [3,4,5,6,7]:
    n=2**(2**m)-1; L=(n//4).bit_length()-1
    primes=0; rough=0
    for b in range(1,L):
        for c in range(b+1,L):
            x=n-2**b-2**c
            j=((c-b)&-(c-b)).bit_length()-1
            assert x%(2**(2**j)+1)==0 and x>2**(2**j)+1
            if gcd(x,P37)==1: rough+=1
            if is_prime(x): primes+=1
    single=sum(1 for b in range(1,L) if is_prime(n-2**(b+1)))
    print(f"m={m} L={L} distinct-pair members={L*(L-1)//2 - (L-1)} primes={primes} rough={rough} pred={rough/(V37*log(n)):.2f} single-power primes={single}")

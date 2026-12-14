#!/usr/bin/env python3
"""Independent checks using explicit shifts and an odd-integer-only sieve."""
from itertools import combinations
from math import comb, isqrt


def canonical_test():
    cases = 0
    for m0 in range(1,9):
        for m1 in range(m0,9):
            for j in range(4):
                for k in range(5):
                    counts = [0,0]
                    for d in range(1 << (m1+j)):
                        direct = any(d < (1 << (m+j)) and (d % (1 << m)).bit_count() <= k
                                     for m in range(m0,m1+1))
                        m = max(m0,d.bit_length()-j) if d else m0
                        canonical = m <= m1 and (d % (1 << m)).bit_count() <= k
                        assert direct == canonical
                        counts[d%2] += canonical
                        cases += 1
                    for delta in (0,1):
                        A = lambda m: sum(comb(m-1,r) for r in range(k-delta+1))
                        formula = (A(m1) if j==0 else
                                   (1<<j)*A(m0)+(1<<(j-1))*sum(A(m) for m in range(m0+1,m1+1)))
                        assert counts[delta] == formula
    return cases


def prime_odds(N):
    sieve = bytearray(b'1')*(N//2)
    sieve[0] = 48
    for p in range(3,isqrt(N-1)+1,2):
        if sieve[p//2] == 49:
            start=p*p//2
            sieve[start::p] = b'0'*(1+(len(sieve)-1-start)//p)
    return int(sieve[::-1],2)


def get_shifts(ms,j,k):
    return {((u<<m)+sum(1<<a for a in ix))//2
            for m in ms for u in range(1<<j) for r in range(k+1)
            for ix in combinations(range(1,m),r)}


def hit(P, shifts):
    out=0
    for d in shifts:
        out |= P<<d
    return out


def misses(out,N,odd):
    lo=N//4-(not odd)
    hi=N//2-(not odd)
    vals=(~out) & ((1<<hi)-(1<<lo))
    failed=[]
    while vals:
        bit=vals & -vals
        failed.append(2*bit.bit_length()-(1 if odd else 0))
        vals ^= bit
    return failed


if __name__=='__main__':
    print(f'canonical modulus: {canonical_test()} exact cases')
    N=1<<27
    P=prime_odds(N)
    data=[]
    for ms,j,k in ((range(9,14),2,1),(range(9,14),3,1),((13,),1,2),((13,),0,3)):
        S=get_shifts(ms,j,k)
        out=hit(P,S)
        pair=(misses(out,N,True),misses(out,N,False))
        print('m=',list(ms),'j=',j,'odd k=',k,'shifts=',len(S),'misses:',pair)
        data.append(pair)
    assert len(data[0][0])==len(data[0][1])==4
    assert all(pair == ([],[]) for pair in data[1:])

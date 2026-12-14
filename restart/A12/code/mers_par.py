# For L=2^v: search c with 2^L-1-2^c PRP; parallel; stop at first hit (prints all hits found in completed chunks).
import gmpy2, sys
from multiprocessing import Pool
v=int(sys.argv[1]); L=1<<v; n=(gmpy2.mpz(1)<<L)-1
def test(c): return c if gmpy2.is_prime(n-(gmpy2.mpz(1)<<c),1) else None
if __name__=="__main__":
    order=list(range(L))
    with Pool(32) as P:
        for i in range(0,L,256):
            hits=[c for c in P.map(test,order[i:i+256]) if c is not None]
            if hits: print(v,L,"hit c =",hits,"after", i+256, flush=True); break
        else: print(v,L,"NO HIT: all 2^L-1-2^c composite (MR base-2 witness each)",flush=True)

# For L=2^v: find c with 2^L-1-2^c prime (BPSW probable prime). Report all such c count up to cap.
import gmpy2, sys, time
for v in range(2, int(sys.argv[1])+1):
    L=1<<v; n=(gmpy2.mpz(1)<<L)-1; t=time.time()
    hits=[c for c in range(L) if gmpy2.is_prime(n-(gmpy2.mpz(1)<<c), 2)]
    print(v, L, len(hits), hits[:12], round(time.time()-t,1), flush=True)

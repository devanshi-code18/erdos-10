# Reproduction

Environment: Linux x86-64; C compiler `python3 -m ziglang cc` (pip ziglang 0.17.1); Python 3.12 with numpy, numba 0.68, gmpy2, sympy.

```
cd src
python3 -m ziglang cc -O3 -march=native -pthread fwd.c -o fwd -lm

# validation
./fwd 0 4194304 1 8 16 16 | cut -d' ' -f1,2 > /tmp/a.txt; python3 ref.py 0 4194304 1 > /tmp/r.txt; cmp /tmp/a.txt /tmp/r.txt   # E_1 below 2^22, exact b°
./fwd 1100000000 1300000000 2 18 32 ; python3 ref.py 1100000000 1300000000 2                                               # E_2 in [1.1e9,1.3e9]

# Impl A (forward), dyadic intervals [2^k, 2^(k+1)):  fwd LO HI J K threads logW   -> lines "n b°(n) witness_m"
./fwd 0 $((1<<40)) 2 18 120 > ../runs/A_E2_0_2p40.txt
../runs/run_A.sh 40 46 120          # runs/A_E2_k{40..45}.txt

# Impl B (backward):  bwd.py LO HI K2 logW threads   -> lines "n"
python3 bwd.py 0 $((1<<35)) 21 24 36 > ../runs/B_E2_0_2p35.txt
../runs/run_B.sh 35 46 150          # runs/B_E2_k{35..45}.txt

# exact b°, budgets of n and n+1, list of every N needing 4
cd ../runs && python3 ../src/post.py $((1<<46)) A_E2_*.txt          # -> need4.txt
# certificates and independent check (pure Python)
python3 ../src/cert.py A_E2_*.txt > cert_E2.txt && python3 ../src/check_cert.py --mr cert_E2.txt > chk.txt
# table
cd .. && python3 src/make_table.py $((1<<46)) > TABLE.md

# model
python3 src/model.py 2 1000 2000 30 61 3,5,17,257,65537       # Bernoulli/Poisson predictions, E_2
python3 src/greedy.py 3 1000 44 22                             # best congruence class for weight <= 3
python3 src/reps.py runs/A_E2_*.txt                            # weight-3 representation counts on E_2
# Mersenne targets: z(L) = min zeros of an L-bit prime
python3 src/mersenne.py 3000 16 > runs/mersenne_zeros_3000_v2.txt
```

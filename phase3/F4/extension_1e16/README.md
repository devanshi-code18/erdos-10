# Exact-four extension: build and run

[REPORT.md](REPORT.md) describes the result, calibration and cross-checks. [SECOND_PASS.md](SECOND_PASS.md) describes an independent rerun that has not been executed.

## Requirements

Linux, a C compiler with `unsigned __int128`, POSIX threads and OpenMP (GCC recommended), Python 3.10 or newer, and Bash. For CUDA, install a complete CUDA toolkit (including development headers and runtime; CUDA 12.8 was used), a compatible NVIDIA driver and an A100 or compatible compute-capability 8.0 device. `CUDA_ARCH` and `NVCC` can be overridden when building for other devices; calibrate before trusting their results.

```sh
bash build.sh cpu                  # builds fwd_fast, post, fwd_prime_count
bash build.sh cuda                 # also builds g1 with the CUDA toolchain
python3 check_data.py              # offline: 484 shards, 175,127 targets, overlap 31,728
sha256sum -c SHA256SUMS
```

## Reproduce a shard

```sh
python3 run_shard.py --shard 0 --engine cpu --threads 16 --out results/cpu-0000
python3 run_shard.py --shard 300 --engine cuda --device 0 --out results/cuda-0300
python3 run_shard.py --shard 483 --engine cpu --threads 16 --out results/cpu-0483
```

Run each shard ID 0–483 once, with its engine in `data/shards.csv`, to reproduce the first pass. Use a fresh output directory per shard. Require successful completion and inspect `search.log` and `check.log`. Each shard emits `exactly-four.txt`, a summary, and plain and gzipped certificates. Compare per-shard counts and the numerically ordered concatenation of the target lists against the included data. For individual certificate hashes, hash `cert.txt`, not the archive; factors and compressed bytes may differ legitimately between implementations. The supplied checker deliberately stops if it encounters a higher odd budget instead of classifying it as weight three.

The CPU parameters match production; the thread count is adjustable and does not change the interval or expected output. Each A100 process used about 1.1 GiB of device memory in production. Keep one process per device for comparable timing. The exact mathematical interval is stored in `result.json`; any CUDA padding is never counted.

## Small positive check and calibration

```sh
python3 run_shard.py --probe --engine cpu --threads 4 --out results/cpu-probe
python3 src/check_cert.py --td < results/cpu-probe/cert.txt
python3 run_shard.py --probe --engine cuda --device 0 --out results/cuda-probe
cmp results/cpu-probe/exactly-four.txt results/cuda-probe/exactly-four.txt
```

The probe should report one candidate and one exactly-four target. `--td` optionally verifies the witness prime by trial division; it is slower than the default deterministic modular test. To reproduce the positive-probe calibration counters at the original window size rather than the production size:

```bash
read -r lo hi < <(python3 -c 'print(1_495_327_223_840_768, 1_495_331_518_808_064)')
bin/fwd_prime_count "$lo" "$hi" 2 20 4 24
bin/g1 "$lo" "$hi" 20 0
G1_LEGACY_OR=1 G1_LEGACY_SIEVE=1 bin/g1 "$lo" "$hi" 20 0
```

Expect 122,916,824 odd primes, 409,879 survivors after the window, and the same sole candidate. Repeat using the high-end interval in the report to exercise large-integer arithmetic and an empty candidate list. The legacy switches are comparison paths in the same CUDA source, not a separately compiled second enumerator.

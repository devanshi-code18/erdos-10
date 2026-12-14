#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p bin
cc=${CC:-gcc}
"$cc" -O3 -std=c11 -pthread src/fwd_fast.c -o bin/fwd_fast
"$cc" -O3 -std=gnu17 -fopenmp src/post.c -o bin/post
"$cc" -O3 -std=gnu17 -pthread src/fwd_prime_count.c -o bin/fwd_prime_count -lm
case ${1:-cpu} in
  cpu) ;;
  cuda) "${NVCC:-nvcc}" -O3 -std=c++17 "-arch=${CUDA_ARCH:-sm_80}" src/g1_ext.cu -o bin/g1 ;;
  *) printf 'Usage: %s [cpu|cuda]\n' "$0" >&2; exit 2 ;;
esac

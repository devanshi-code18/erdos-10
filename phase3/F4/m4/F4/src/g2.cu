// g2.cu  (F4 code G2, GPU)  exhaustive E_2 search, written independently of g1.cu.
// E_2 = { odd n : n - m is not prime for every even m <= n-3 with s_2(m) <= 2 }.
// Method: per segment [B, B+S) the range [B - 2^K2, B + S) is re-sieved into a BYTE array (one byte per odd
// number; chunks of 2^15 in shared memory for primes < 2^15 with offsets by direct 64-bit division, larger primes
// by plain byte stores into global memory, first multiple recomputed every segment). Then every odd n is scanned
// BACKWARD (increasing even m < 2^K2 with s_2(m) <= 2, early exit at the first prime n - m). Unresolved n are
// tested on every larger m by BPSW (strong base 2 + strong Lucas, Selfridge parameters), with floating-point
// (double) modular multiplication (valid for moduli < 2^51).
// usage: g2 LO HI [K2=17] [dev=0]    LO, HI multiples of 2^26, 2^30 <= LO < HI <= 2^51
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <chrono>
#include <cuda_runtime.h>
typedef unsigned long long u64;
typedef long long i64;
typedef unsigned int u32;
#define CK(x) do { cudaError_t e = (x); if (e != cudaSuccess) { fprintf(stderr, "CUDA %s line %d: %s\n", #x, __LINE__, cudaGetErrorString(e)); exit(2);} } while (0)

#ifndef S2LOG
#define S2LOG 25
#endif
static const u64 S2 = 1ULL << S2LOG;         // numbers per segment
#ifndef CHLOG
#define CHLOG 16
#endif
#ifndef SQLOG
#define SQLOG 17
#endif
static const u32 CH = 1u << CHLOG;           // bytes (odd numbers) per shared-memory chunk
static const u32 SMALLQ = 1u << SQLOG;        // primes below this go to the chunk sieve

// ---------- arithmetic: a*b mod n via double, n < 2^51, a,b < n ----------
__device__ __forceinline__ u64 mulmod(u64 a, u64 b, u64 n) {
    double qd = (double)a * (double)b * (1.0 / (double)n);
    i64 q = (i64)qd;
    i64 r = (i64)(a * b - (u64)q * n);          // exact mod 2^64; |true r| small multiple of n
    while (r < 0) r += (i64)n;
    while (r >= (i64)n) r -= (i64)n;
    return (u64)r;
}
__device__ __forceinline__ u64 addmod(u64 a, u64 b, u64 n) { u64 s = a + b; return s >= n ? s - n : s; }
__device__ __forceinline__ u64 submod(u64 a, u64 b, u64 n) { return a >= b ? a - b : a + n - b; }
__device__ __forceinline__ u64 half(u64 a, u64 n) { return (a & 1) ? (a + n) >> 1 : a >> 1; }

__device__ bool strong2(u64 n) {
    u64 d = n - 1; int s = 0;
    while (!(d & 1)) { d >>= 1; s++; }
    u64 x = 1, b = 2, e = d;
    while (e) { if (e & 1) x = mulmod(x, b, n); b = mulmod(b, b, n); e >>= 1; }
    if (x == 1 || x == n - 1) return true;
    for (int i = 1; i < s; i++) { x = mulmod(x, x, n); if (x == n - 1) return true; if (x == 1) return false; }
    return false;
}
__device__ int jacobi(i64 a, u64 n) {          // n odd positive
    u64 x = (u64)(a % (i64)n + (i64)n) % n, y = n; int t = 1;
    while (x) {
        while (!(x & 1)) { x >>= 1; u64 r = y & 7; if (r == 3 || r == 5) t = -t; }
        u64 tmp = x; x = y; y = tmp;
        if ((x & 3) == 3 && (y & 3) == 3) t = -t;
        x %= y;
    }
    return y == 1 ? t : 0;
}
__device__ bool is_square(u64 n) {
    u64 r = (u64)sqrt((double)n);
    while (r * r > n) r--;
    while ((r + 1) * (r + 1) <= n) r++;
    return r * r == n;
}
__device__ bool strong_lucas(u64 n) {          // Selfridge method A, P = 1
    if (is_square(n)) return false;
    i64 D = 5;
    for (;;) {
        int j = jacobi(D, n);
        if (j == -1) break;
        if (j == 0 && (u64)(D < 0 ? -D : D) != n) return false;
        D = D > 0 ? -(D + 2) : -D + 2;
    }
    i64 Qs = (1 - D) / 4;
    u64 Q = (u64)(Qs % (i64)n + (i64)n) % n;
    u64 Dm = (u64)(D % (i64)n + (i64)n) % n;
    u64 d = n + 1; int s = 0;
    while (!(d & 1)) { d >>= 1; s++; }
    u64 U = 1, V = 1, Qk = Q;                    // k = 1
    for (int i = 62 - __clzll(d); i >= 0; i--) {
        U = mulmod(U, V, n);
        V = submod(mulmod(V, V, n), addmod(Qk, Qk, n), n);
        Qk = mulmod(Qk, Qk, n);
        if ((d >> i) & 1) {
            u64 U2 = half(addmod(U, V, n), n);
            u64 V2 = half(addmod(mulmod(Dm, U, n), V, n), n);
            U = U2; V = V2;
            Qk = mulmod(Qk, Q, n);
        }
    }
    if (U == 0 || V == 0) return true;
    for (int r = 1; r < s; r++) {
        V = submod(mulmod(V, V, n), addmod(Qk, Qk, n), n);
        if (V == 0) return true;
        Qk = mulmod(Qk, Qk, n);
    }
    return false;
}
__device__ bool bpsw_big(u64 n) {               // n > 2^16 odd, caller excluded factors <= 31
    if (n % 37 == 0) return false;
    return strong2(n) && strong_lucas(n);
}
__device__ bool bpsw(u64 n) {
    if (n < 2) return false;
    const u32 sp[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; i++) { if (n == sp[i]) return true; if (n % sp[i] == 0) return false; }
    return strong2(n) && strong_lucas(n);
}

// ---------- sieve ----------
// byte i <-> odd x = lo + 2i + 1, lo = B - M2 (even)
__global__ void s_chunk(unsigned char* __restrict__ by, u64 lo, u32 nbytes, const u32* __restrict__ sq, int nsq, int ncoop) {
    extern __shared__ unsigned char c[];
    __shared__ u32 first[512];
    u32 c0 = blockIdx.x * CH;                   // first byte of chunk
    u64 x0 = lo + 2ULL * c0 + 1;                // first odd number of chunk
    for (u32 i = threadIdx.x; i < CH; i += blockDim.x) c[i] = 1;
    // byte offset of first odd multiple of q that is >= max(q*q, x0)
    for (int k = threadIdx.x; k < ncoop; k += blockDim.x) {
        u64 q = sq[k], st = q * q;
        if (st < x0) { st = x0 + (q - x0 % q) % q; if (!(st & 1)) st += q; }
        first[k] = (st - x0) / 2 < CH ? (u32)((st - x0) / 2) : CH;
    }
    __syncthreads();
    for (int k = 0; k < ncoop; k++) {
        u32 q = sq[k];
        for (u32 j = first[k] + threadIdx.x * q; j < CH; j += blockDim.x * q) c[j] = 0;
    }
    for (int k = ncoop + threadIdx.x; k < nsq; k += blockDim.x) {
        u64 q = sq[k], st = q * q;
        if (st < x0) { st = x0 + (q - x0 % q) % q; if (!(st & 1)) st += q; }
        for (u64 j = (st - x0) / 2; j < CH; j += q) c[j] = 0;
    }
    __syncthreads();
    for (u32 i = threadIdx.x; i < CH; i += blockDim.x) if (c0 + i < nbytes) by[c0 + i] = c[i];
}
__global__ void s_large(unsigned char* __restrict__ by, u64 lo, u64 hi, const u32* __restrict__ lq, const double* __restrict__ linv, int nl) {
    int k = blockIdx.x * blockDim.x + threadIdx.x;
    if (k >= nl) return;
    u64 q = lq[k], st = q * q;
    if (st >= hi) return;
    u64 x0 = lo + 1;
    if (st < x0) {
        i64 r = (i64)(x0 - (u64)((double)x0 * linv[k]) * q);      // x0 mod q up to a few q
        while (r < 0) r += (i64)q;
        while (r >= (i64)q) r -= (i64)q;
        st = x0 + (r ? q - (u64)r : 0); if (!(st & 1)) st += q;
    }
    for (u64 x = st; x < hi; x += 2 * q) { u64 j = (x - lo - 1) / 2; atomicAnd((u32*)(by + (j & ~3ULL)), ~(0xFFu << (8 * (j & 3)))); }
}
// ---------- backward scan ----------
__constant__ u32 c_mh[512];
__constant__ u32 c_p2[10][64];                  // 2^a mod {3,5,...,31}
__device__ unsigned long long g_pcount;         // primes counted in [LO, HI)
__global__ void count_bytes(const unsigned char* __restrict__ by, u32 from, u32 n) {
    u32 i = blockIdx.x * blockDim.x + threadIdx.x;
    u32 c = 0;
    if (i < n / 4) { u32 w = ((const u32*)(by + from))[i]; c = __popc(w); }   // bytes are 0/1
    for (int o = 16; o; o >>= 1) c += __shfl_down_sync(0xffffffffu, c, o);
    if ((threadIdx.x & 31) == 0 && c) atomicAdd(&g_pcount, (unsigned long long)c);
}                     // m/2 for even m < 2^K2, s_2(m) <= 2, increasing (m = 0 first)
__global__ void scan4(const unsigned char* __restrict__ by, u64 B, u32 M2half, int nm, u64* __restrict__ out, u32* __restrict__ cnt, u32 cap) {
    u32 t = blockIdx.x * blockDim.x + threadIdx.x;    // n = B + 2j + 1 for j = 4t .. 4t+3
    if (t >= S2 / 8) return;
    u32 i = M2half + 4 * t;                           // byte of n_{4t}
    const u32* w = (const u32*)by;
    u32 found = 0;
    for (int k = 0; k < nm; k++) {
        u32 p = i - c_mh[k];
        u32 w0 = w[p >> 2], w1 = w[(p >> 2) + 1];
        found |= __funnelshift_r(w0, w1, 8 * (p & 3));
        if ((found & 0x01010101u) == 0x01010101u) return;
    }
    for (int b = 0; b < 4; b++) if (!((found >> (8 * b)) & 1)) {
        u32 q = atomicAdd(cnt, 1u);
        if (q < cap) out[q] = B + 2ULL * (4 * t + b) + 1;
    }
}
// two-phase backward scan: phase 1 = first NM1 values of m for every n (4 n per thread), unresolved groups queued
#define NM1 56                                  // all m < 2^11 (m/2 < 1024) are handled from shared memory
__global__ void scan_p1s(const unsigned char* __restrict__ by, u32 M2half, u64* __restrict__ pend, u32* __restrict__ npend) {
    __shared__ u32 sw[512 + 2];                 // bytes [i0 - 1024, i0 + 1024 + 8)
    u32 t = blockIdx.x * blockDim.x + threadIdx.x;
    u32 i0 = M2half + 4 * (blockIdx.x * blockDim.x);   // byte of the block's first n (multiple of 4)
    const u32* w = (const u32*)by;
    for (u32 k = threadIdx.x; k < 514; k += blockDim.x) sw[k] = w[(i0 - 1024) / 4 + k];
    __syncthreads();
    if (t >= S2 / 8) return;
    u32 loc = 1024 + 4 * threadIdx.x;           // local byte of n_{4t}
    u32 found = 0;
    #pragma unroll 8
    for (int k = 0; k < NM1; k++) {
        u32 p = loc - c_mh[k];
        found |= __funnelshift_r(sw[p >> 2], sw[(p >> 2) + 1], 8 * (p & 3));
    }
    if ((found & 0x01010101u) != 0x01010101u) { u32 q = atomicAdd(npend, 1u); pend[q] = ((u64)t << 32) | found; }
}
__global__ void scan_p1(const unsigned char* __restrict__ by, u32 M2half, u64* __restrict__ pend, u32* __restrict__ npend) {
    u32 t = blockIdx.x * blockDim.x + threadIdx.x;
    if (t >= S2 / 8) return;
    u32 i = M2half + 4 * t;
    const u32* w = (const u32*)by;
    u32 found = 0;
    #pragma unroll 4
    for (int k = 0; k < NM1; k++) {
        u32 p = i - c_mh[k];
        found |= __funnelshift_r(w[p >> 2], w[(p >> 2) + 1], 8 * (p & 3));
    }
    if ((found & 0x01010101u) != 0x01010101u) { u32 q = atomicAdd(npend, 1u); pend[q] = ((u64)t << 32) | found; }
}
__global__ void scan_p2(const unsigned char* __restrict__ by, u64 B, u32 M2half, int nm, const u64* __restrict__ pend, const u32* __restrict__ npend,
                        u64* __restrict__ out, u32* __restrict__ cnt, u32 cap) {
    u32 e = blockIdx.x * blockDim.x + threadIdx.x;
    if (e >= *npend) return;
    u64 v = pend[e];
    u32 t = (u32)(v >> 32), found = (u32)v;
    u32 i = M2half + 4 * t;
    const u32* w = (const u32*)by;
    for (int k = NM1; k < nm; k++) {
        u32 p = i - c_mh[k];
        found |= __funnelshift_r(w[p >> 2], w[(p >> 2) + 1], 8 * (p & 3));
        if ((found & 0x01010101u) == 0x01010101u) return;
    }
    for (int b = 0; b < 4; b++) if (!((found >> (8 * b)) & 1)) {
        u32 q = atomicAdd(cnt, 1u);
        if (q < cap) out[q] = B + 2ULL * (4 * t + b) + 1;
    }
}
__global__ void scan(const unsigned char* __restrict__ by, u64 B, u32 M2half, int nm, u64* __restrict__ out, u32* __restrict__ cnt, u32 cap) {
    u32 t = blockIdx.x * blockDim.x + threadIdx.x;    // n = B + 2t + 1
    if (t >= S2 / 2) return;
    u32 i = M2half + t;                               // byte of n
    for (int k = 0; k < nm; k++) if (by[i - c_mh[k]]) return;
    u32 p = atomicAdd(cnt, 1u);
    if (p < cap) out[p] = B + 2ULL * t + 1;
}
__global__ void finish(const u64* __restrict__ cand, u32 nc, int K2, u64* __restrict__ ex, u32* __restrict__ nex, unsigned long long* __restrict__ nt) {
    u32 i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= nc) return;
    u64 n = cand[i];
    unsigned long long tests = 0;
    // every even m >= 2^K2 with s_2(m) <= 2 and m <= n - 3, by decreasing top bit, then increasing low bit
    const u32 fq[10] = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31};
    u32 nr[10], ta[10];
    for (int t = 0; t < 10; t++) nr[t] = (u32)(n % fq[t]);
    for (int a = 62; a >= K2; a--) {
        u64 top = 1ULL << a;
        if (top > n - 3) continue;
        for (int t = 0; t < 10; t++) ta[t] = c_p2[t][a];                                                        // 2^a mod q
        { u64 x = n - top; tests++; if (bpsw(x)) { atomicAdd(nt, tests); return; } }
        u32 tb[10]; for (int t = 0; t < 10; t++) tb[t] = 2 % fq[t];                                              // 2^b mod q, b = 1
        for (int b = 1; b < a; b++) {
            u64 m = top + (1ULL << b);
            if (m > n - 3) break;
            u64 x = n - m;
            bool comp = false;
            for (int t = 0; t < 10; t++) { if ((nr[t] + 2 * fq[t] - ta[t] - tb[t]) % fq[t] == 0) { comp = true; break; } }
            for (int t = 0; t < 10; t++) { tb[t] = 2 * tb[t]; if (tb[t] >= fq[t]) tb[t] -= fq[t]; }
            if (comp) continue;                       // x > 2^K2 > 31 so a factor q < x
            tests++;
            if (bpsw_big(x)) { atomicAdd(nt, tests); return; }
        }
    }
    atomicAdd(nt, tests);
    u32 k = atomicAdd(nex, 1u);
    ex[k] = n;
}

static bool g_prof = getenv("G2PROF") != 0; static double g_t[8]; static std::chrono::steady_clock::time_point g_last;
static void PT(int i) { if (!g_prof) return; cudaDeviceSynchronize(); auto now = std::chrono::steady_clock::now();
  if (i) g_t[i] += std::chrono::duration<double>(now - g_last).count(); g_last = now; }
int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: g2 LO HI [K2] [dev]\n"); return 1; }
    u64 LO = strtoull(argv[1], 0, 0), HI = strtoull(argv[2], 0, 0);
    int K2 = argc > 3 ? atoi(argv[3]) : 17;
    int dev = argc > 4 ? atoi(argv[4]) : 0;
    if (LO % S2 || HI % S2 || LO < (1ULL << 30) || HI <= LO || HI > (1ULL << 51) || K2 < 8 || K2 > 22) { fprintf(stderr, "bad args\n"); return 1; }
    CK(cudaSetDevice(dev));
    auto t0 = std::chrono::steady_clock::now();
    const u64 M2 = 1ULL << K2;
    // primes up to floor(sqrt(HI))
    u64 r = 1; while ((r + 1) * (r + 1) <= HI) r++;
    std::vector<unsigned char> isc(r + 1, 0);
    std::vector<u32> sq, lq;
    for (u64 i = 2; i <= r; i++) {
        if (isc[i]) continue;
        for (u64 j = i * i; j <= r; j += i) isc[j] = 1;
        if (i == 2) continue;
        if (i < SMALLQ) sq.push_back((u32)i); else lq.push_back((u32)i);
    }
    int ncoop = 0; while (ncoop < (int)sq.size() && sq[ncoop] < 256) ncoop++;
    std::vector<u32> mh;
    for (u64 m = 0; m < M2; m += 2) if (__builtin_popcountll(m) <= 2) mh.push_back((u32)(m / 2));
    if (mh.size() > 512) { fprintf(stderr, "too many m\n"); return 1; }
    CK(cudaMemcpyToSymbol(c_mh, mh.data(), mh.size() * 4));
    { u32 p2[10][64]; const u32 fq[10] = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31};
      for (int t = 0; t < 10; t++) { u32 v = 1; for (int a = 0; a < 64; a++) { p2[t][a] = v; v = 2 * v % fq[t]; } }
      CK(cudaMemcpyToSymbol(c_p2, p2, sizeof(p2))); }
    { unsigned long long z = 0; CK(cudaMemcpyToSymbol(g_pcount, &z, 8)); }
    const u32 nbytes = (u32)((S2 + M2) / 2);
    unsigned char* d_by; u32 *d_sq, *d_lq, *d_cnt, *d_nex; u64 *d_cand, *d_ex; unsigned long long* d_nt;
    const u32 CAP = 1u << 26, EXCAP = 1u << 20;
    CK(cudaMalloc(&d_by, nbytes + 64));
    CK(cudaMalloc(&d_sq, sq.size() * 4)); CK(cudaMemcpy(d_sq, sq.data(), sq.size() * 4, cudaMemcpyHostToDevice));
    CK(cudaMalloc(&d_lq, lq.size() * 4 + 4)); CK(cudaMemcpy(d_lq, lq.data(), lq.size() * 4, cudaMemcpyHostToDevice));
    std::vector<double> linv(lq.size()); for (size_t k = 0; k < lq.size(); k++) linv[k] = 1.0 / (double)lq[k];
    double* d_linv; CK(cudaMalloc(&d_linv, linv.size() * 8 + 8)); CK(cudaMemcpy(d_linv, linv.data(), linv.size() * 8, cudaMemcpyHostToDevice));
    CK(cudaMalloc(&d_cnt, 4)); CK(cudaMalloc(&d_nex, 4)); CK(cudaMalloc(&d_nt, 8));
    u64* d_pend; u32* d_np; CK(cudaMalloc(&d_pend, S2 / 8 * 8)); CK(cudaMalloc(&d_np, 4));
    if (mh.size() < NM1) { fprintf(stderr, "window too small\n"); return 1; }
    CK(cudaMalloc(&d_cand, (u64)CAP * 8)); CK(cudaMalloc(&d_ex, (u64)EXCAP * 8));
    CK(cudaMemset(d_nt, 0, 8)); CK(cudaMemset(d_cnt, 0, 4));
    CK(cudaFuncSetAttribute(s_chunk, cudaFuncAttributeMaxDynamicSharedMemorySize, CH));
    std::vector<u64> exl; u64 tot_c = 0; int pend = 0;
    for (u64 B = LO; B < HI; B += S2) {
        u64 lo = B - M2;
        PT(0); s_chunk<<<(nbytes + CH - 1) / CH, 1024, CH>>>(d_by, lo, nbytes, d_sq, (int)sq.size(), ncoop);
        PT(1); if (lq.size()) s_large<<<((u32)lq.size() + 255) / 256, 256>>>(d_by, lo, B + S2, d_lq, d_linv, (int)lq.size());
        count_bytes<<<(u32)(S2 / 8 / 256), 256>>>(d_by, (u32)(M2 / 2), (u32)(S2 / 2));
        PT(2); CK(cudaMemsetAsync(d_np, 0, 4));
        scan_p1s<<<(u32)(S2 / 8 / 256), 256>>>(d_by, (u32)(M2 / 2), d_pend, d_np);
        scan_p2<<<(u32)(S2 / 8 / 256), 256>>>(d_by, B, (u32)(M2 / 2), (int)mh.size(), d_pend, d_np, d_cand, d_cnt, CAP); PT(3);
        pend++;
        if (pend >= 512 || B + S2 >= HI) {
            u32 nc; CK(cudaMemcpy(&nc, d_cnt, 4, cudaMemcpyDeviceToHost));
            if (nc > CAP) { fprintf(stderr, "CAP overflow\n"); return 3; }
            tot_c += nc;
            CK(cudaMemset(d_nex, 0, 4));
            PT(0); if (nc) finish<<<(nc + 127) / 128, 128>>>(d_cand, nc, K2, d_ex, d_nex, d_nt); PT(4);
            u32 ne; CK(cudaMemcpy(&ne, d_nex, 4, cudaMemcpyDeviceToHost));
            if (ne > EXCAP) { fprintf(stderr, "EXCAP overflow\n"); return 3; }
            if (ne) { std::vector<u64> t(ne); CK(cudaMemcpy(t.data(), d_ex, ne * 8, cudaMemcpyDeviceToHost)); exl.insert(exl.end(), t.begin(), t.end()); }
            CK(cudaMemset(d_cnt, 0, 4));
            pend = 0;
        }
        CK(cudaGetLastError());
    }
    CK(cudaDeviceSynchronize());
    std::sort(exl.begin(), exl.end());
    for (u64 n : exl) printf("%llu\n", n);
    unsigned long long nt; CK(cudaMemcpy(&nt, d_nt, 8, cudaMemcpyDeviceToHost));
    unsigned long long pc; CK(cudaMemcpyFromSymbol(&pc, g_pcount, 8));
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    fprintf(stderr, "# G2 LO=%llu HI=%llu K2=%d m_in_window=%zu unresolved_after_window=%llu bpsw_calls=%llu exceptions=%zu primes=%llu time=%.1fs\n",
            LO, HI, K2, mh.size(), tot_c, nt, exl.size(), pc, secs);
    if (g_prof) fprintf(stderr, "# prof chunk %.2f large %.2f scan %.2f finish %.2f\n", g_t[1], g_t[2], g_t[3], g_t[4]);
    return 0;
}

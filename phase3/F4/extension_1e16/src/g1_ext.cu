// g1.cu  (F4 code G1, GPU)  exhaustive E_2 search.
// E_2 = { odd n : n - m is not prime for every even m <= n-3 with s_2(m) <= 2 }.
// Method: segmented odd-only BIT sieve on GPU (pattern 3..17, medium primes in shared memory,
// large primes by global atomicAnd), survivors = AND over small m < 2^K of ~prime(n - m)
// (word-parallel, funnel shifts), then every large m (>= 2^K) tested on the survivors by
// small-prime residues + strong base-2 test + deterministic Miller-Rabin (Sinclair 7 bases),
// 64-bit Montgomery arithmetic.
// usage: g1 LO HI [K=20] [dev=0]      LO, HI multiples of 2^28, LO >= 2^30.
// output: lines "n" for every member of E_2 in [LO,HI); stderr: stats.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <chrono>
#include <algorithm>
#include <cuda_runtime.h>
typedef unsigned long long u64;
typedef unsigned int u32;
#define CK(x) do { cudaError_t e = (x); if (e != cudaSuccess) { fprintf(stderr, "CUDA %s line %d: %s\n", #x, __LINE__, cudaGetErrorString(e)); exit(2);} } while (0)

static const int SEGLOG = 28;                 // numbers per segment
static const u64 S = 1ULL << SEGLOG;
static const u64 SB = S / 2;                  // bits per segment
static const int TBLOG = 19;                  // tile bits (64 KB shared)
static const u32 TB = 1u << TBLOG;
static const u32 PAT = 255255;                // 3*5*7*11*13*17
static const u32 PAT2 = 392863;               // 19*23*29*31
static const u32 MEDMAX = 1u << 18;           // medium primes: 19 <= q < MEDMAX

__device__ __forceinline__ u64 mont_mul(u64 a, u64 b, u64 n, u64 ninv) {
    // returns a*b*R^-1 mod n, R = 2^64, n odd < 2^63
    u64 lo = a * b, hi = __umul64hi(a, b);
    u64 m = lo * ninv;                         // ninv = -n^-1 mod 2^64
    u64 mh = __umul64hi(m, n);
    u64 ml = m * n;
    u64 carry = (lo + ml < lo) ? 1 : 0;        // lo + ml == 0 mod 2^64
    u64 t = hi + mh + carry;
    return (t >= n) ? t - n : t;
}
__device__ __forceinline__ u64 ninv_of(u64 n) { u64 v = n; for (int i = 0; i < 5; i++) v *= 2 - n * v; return 0 - v; }
__device__ __forceinline__ u64 r2_of(u64 n, u64 r) { u64 x = r; for (int i = 0; i < 64; i++) { x <<= 1; if (x >= n) x -= n; } return x; }
__device__ bool sprp(u64 n, u64 a) {          // strong probable prime to base a, n odd >= 3, n < 2^63
    a %= n;
    if (a == 0) return true;
    u64 ninv = ninv_of(n);
    u64 r = (0ULL - n) % n;                    // R mod n
    u64 r2 = r2_of(n, r);                      // R^2 mod n
    u64 d = n - 1; int s = 0;
    while (!(d & 1)) { d >>= 1; s++; }
    u64 am = mont_mul(a, r2, n, ninv);         // a*R
    u64 x = r;                                 // 1*R
    for (int i = 63 - __clzll(d); i >= 0; i--) {
        x = mont_mul(x, x, n, ninv);
        if ((d >> i) & 1) x = mont_mul(x, am, n, ninv);
    }
    u64 one = r, mone = n - r;
    if (x == one || x == mone) return true;
    for (int i = 1; i < s; i++) {
        x = mont_mul(x, x, n, ninv);
        if (x == mone) return true;
        if (x == one) return false;
    }
    return false;
}
__device__ bool sprp2(u64 n) {                // strong base-2 test, multiplication by 2 = modular doubling
    u64 ninv = ninv_of(n);
    u64 r = (0ULL - n) % n;
    u64 d = n - 1; int s = 0;
    while (!(d & 1)) { d >>= 1; s++; }
    u64 x = r;
    for (int i = 63 - __clzll(d); i >= 0; i--) {
        x = mont_mul(x, x, n, ninv);
        if ((d >> i) & 1) { x <<= 1; if (x >= n) x -= n; }
    }
    u64 one = r, mone = n - r;
    if (x == one || x == mone) return true;
    for (int i = 1; i < s; i++) {
        x = mont_mul(x, x, n, ninv);
        if (x == mone) return true;
        if (x == one) return false;
    }
    return false;
}
__device__ bool is_prime_det(u64 n) {          // deterministic for n < 2^64
    if (n < 2) return false;
    if (n < 4) return true;
    if (!(n & 1)) return false;
    const u64 bases[7] = {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL};
    for (int i = 0; i < 7; i++) if (!sprp(n, bases[i])) return false;
    return true;
}

// ---------------- sieve kernels ----------------
// bit j of segment <-> x = B + 2j + 1 ; u = (x-1)/2 = B/2 + j
static const u32 TBB = 1u << 16;               // tile = 2^16 odd numbers, one byte each in shared memory
__global__ void k_medium(u32* __restrict__ seg, const u32* __restrict__ pat, const u32* __restrict__ pat2, u64 uB,
                         const u32* __restrict__ mp, const u64* __restrict__ moff, int nmed, int nA) {
    extern __shared__ u32 shw[];
    unsigned char* shb = (unsigned char*)shw;
    const u32 tstart = blockIdx.x * TBB;
    __shared__ u32 offA[64];
    u32 o = (u32)((uB + tstart) % PAT), o2 = (u32)((uB + tstart) % PAT2);
    if (threadIdx.x < nA) {
        u32 q = mp[threadIdx.x]; u64 off = moff[threadIdx.x]; u32 j;
        if (off >= tstart) j = (off - tstart >= TBB) ? TBB : (u32)(off - tstart);
        else { u32 r = (u32)(tstart - off) % q; j = r ? q - r : 0; }
        offA[threadIdx.x] = j;
    }
    for (u32 w = threadIdx.x; w < TBB / 32; w += blockDim.x) {      // expand 32 pattern bits to 32 bytes
        u32 p = (o + 32 * w) % PAT, p2 = (o2 + 32 * w) % PAT2;
        u32 bits = __funnelshift_r(pat[p >> 5], pat[(p >> 5) + 1], p & 31) & __funnelshift_r(pat2[p2 >> 5], pat2[(p2 >> 5) + 1], p2 & 31);
        #pragma unroll
        for (int k = 0; k < 8; k++) {
            u32 v = ((bits >> (4 * k)) & 1) | (((bits >> (4 * k + 1)) & 1) << 8) | (((bits >> (4 * k + 2)) & 1) << 16) | (((bits >> (4 * k + 3)) & 1) << 24);
            shw[8 * w + k] = v;
        }
    }
    __syncthreads();
    for (int i = 0; i < nA; i++) {                                  // small primes: all threads share the hits
        u32 q = mp[i], j = offA[i];
        for (j += threadIdx.x * q; j < TBB; j += blockDim.x * q) shb[j] = 0;
    }
    for (int i = nA + threadIdx.x; i < nmed; i += blockDim.x) {     // larger: thread per prime
        u32 q = mp[i]; u64 off = moff[i];
        u32 j;
        if (off >= tstart) { if (off - tstart >= TBB) continue; j = (u32)(off - tstart); }
        else { u32 r = (u32)(tstart - off) % q; j = r ? q - r : 0; }
        for (; j < TBB; j += q) shb[j] = 0;
    }
    __syncthreads();
    const int lane = threadIdx.x & 31, warp = threadIdx.x >> 5, nwarp = blockDim.x >> 5;
    for (u32 w = warp; w < TBB / 32; w += nwarp) {
        u32 bal = __ballot_sync(0xffffffffu, shb[32 * w + lane] != 0);
        if (lane == 0) seg[(tstart >> 5) + w] = bal;
    }
}
// Exact alternative to byte scatter: concurrent composite marks use atomics,
// including same-address marks by distinct primes. There is no write race.
__global__ void k_medium_atomic(u32* __restrict__ seg, const u32* __restrict__ pat, const u32* __restrict__ pat2,
                               u64 uB, const u32* __restrict__ mp, const u64* __restrict__ moff,
                               int nmed, int nA) {
    __shared__ u32 bits[TBB / 32];
    __shared__ u32 offA[64];
    const u32 tstart = blockIdx.x * TBB;
    const u32 o = (uB + tstart) % PAT, o2 = (uB + tstart) % PAT2;
    if (threadIdx.x < nA) {
        u32 q = mp[threadIdx.x]; u64 off = moff[threadIdx.x];
        if (off >= tstart) offA[threadIdx.x] = off - tstart >= TBB ? TBB : (u32)(off - tstart);
        else { u32 r = (u32)(tstart - off) % q; offA[threadIdx.x] = r ? q - r : 0; }
    }
    for (u32 w = threadIdx.x; w < TBB / 32; w += blockDim.x) {
        u32 p = (o + 32 * w) % PAT, p2 = (o2 + 32 * w) % PAT2;
        bits[w] = __funnelshift_r(pat[p >> 5], pat[(p >> 5) + 1], p & 31) &
                  __funnelshift_r(pat2[p2 >> 5], pat2[(p2 >> 5) + 1], p2 & 31);
    }
    __syncthreads();
    for (int i = 0; i < nA; ++i) {
        u32 q = mp[i];
        for (u32 j = offA[i] + threadIdx.x * q; j < TBB; j += blockDim.x * q)
            atomicAnd(&bits[j >> 5], ~(1u << (j & 31)));
    }
    for (int i = nA + threadIdx.x; i < nmed; i += blockDim.x) {
        u32 q = mp[i]; u64 off = moff[i]; u32 j;
        if (off >= tstart) { if (off - tstart >= TBB) continue; j = (u32)(off - tstart); }
        else { u32 r = (u32)(tstart - off) % q; j = r ? q - r : 0; }
        for (; j < TBB; j += q) atomicAnd(&bits[j >> 5], ~(1u << (j & 31)));
    }
    __syncthreads();
    for (u32 w = threadIdx.x; w < TBB / 32; w += blockDim.x) seg[(tstart >> 5) + w] = bits[w];
}
__global__ void k_large(u32* __restrict__ seg, const u32* __restrict__ lp, u64* __restrict__ loff, int nl) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= nl) return;
    u32 q = lp[i];
    u64 j = loff[i];
    for (; j < SB; j += q) atomicAnd(&seg[j >> 5], ~(1u << (j & 31)));
    loff[i] = j - SB;
}
__global__ void k_advance_med(const u32* __restrict__ mp, u64* __restrict__ moff, int nmed) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= nmed) return;
    u32 q = mp[i]; u64 off = moff[i];
    if (off >= SB) off -= SB;
    else { u64 r = (SB - off) % q; off = r ? q - r : 0; }
    moff[i] = off;
}
// ---------------- survivors ----------------
// buf = [window WB bits][segment SB bits]; n = B + 2j + 1 <-> buf bit WB + j; n - m <-> WB + j - m/2
__global__ void k_and(const u32* __restrict__ buf, u32* __restrict__ surv, const u32* __restrict__ sh2, int nsh, u32 WBw) {
    u32 w = blockIdx.x * blockDim.x + threadIdx.x;      // word of segment
    if (w >= SB / 32) return;
    u32 base = (WBw + w) * 32;                           // buf bit of n_j, j = 32w
    u32 acc = ~buf[WBw + w];                             // m = 0
    for (int s = 0; s < nsh; s++) {
        u32 p = base - sh2[s];                           // bit position of n - m
        u32 lo = buf[p >> 5], hi = buf[(p >> 5) + 1];
        acc &= ~__funnelshift_r(lo, hi, p & 31);
        if (__all_sync(0xffffffffu, acc == 0)) break;
    }
    surv[w] = acc;
}
// Coverage by at most two shifts. A[j] first contains the primes and shifts
// with exponent < K-1. On the target segment, shifting A by exponents < K
// covers every distinct pair exactly as in k_and. Repeated lower exponents
// just produce an allowed single bit; the highest exponent is never used
// twice, so no shift of size 2^K is spuriously included.
__device__ __forceinline__ u32 word_before(const u32* x, int p) {
    if (p < 0) return p > -32 ? x[0] << (-p) : 0u;
    return __funnelshift_r(x[p >> 5], x[(p >> 5) + 1], p & 31);
}
__global__ void k_grow(const u32* __restrict__ buf, u32* __restrict__ once, int K, int nwords) {
    int w = blockIdx.x * blockDim.x + threadIdx.x;
    if (w >= nwords) return;
    u32 r = buf[w];
    for (int a = 1; a < K - 1 && a <= 5; ++a)
        r |= word_before(buf, 32 * w - (1 << (a - 1)));
    for (int a = 6; a < K - 1; ++a) {
        int i = w - (1 << (a - 6));
        if (i >= 0) r |= buf[i];
    }
    once[w] = r;
}
__global__ void k_finish(const u32* __restrict__ once, u32* __restrict__ surv, int K, int WBw) {
    int w = blockIdx.x * blockDim.x + threadIdx.x;
    if (w >= SB / 32) return;
    const int j = WBw + w;
    u32 r = once[j];
    for (int a = 1; a < K && a <= 5; ++a)
        r |= word_before(once, 32 * j - (1 << (a - 1)));
    for (int a = 6; a < K; ++a)
        r |= once[j - (1 << (a - 6))];
    surv[w] = ~r;
}
__device__ unsigned long long g_pc;            // primes counted in [LO, HI)
__global__ void k_popc(const u32* __restrict__ seg) {
    u32 w = blockIdx.x * blockDim.x + threadIdx.x;
    u32 c = (w < SB / 32) ? __popc(seg[w]) : 0;
    for (int o = 16; o; o >>= 1) c += __shfl_down_sync(0xffffffffu, c, o);
    if ((threadIdx.x & 31) == 0 && c) atomicAdd(&g_pc, (unsigned long long)c);
}
__global__ void k_compact(const u32* __restrict__ surv, u64 B, u64* __restrict__ out, u32* __restrict__ cnt, u32 cap) {
    u32 w = blockIdx.x * blockDim.x + threadIdx.x;
    if (w >= SB / 32) return;
    u32 a = surv[w];
    while (a) {
        int b = __ffs(a) - 1; a &= a - 1;
        u32 k = atomicAdd(cnt, 1u);
        if (k < cap) out[k] = B + 2ULL * (32ULL * w + b) + 1;
    }
}
#define NSP 24
__constant__ u32 c_sp[NSP];
__constant__ u32 c_p2[NSP][64];               // 2^a mod sp
__global__ void k_test(const u64* __restrict__ cand, u32 nc, int K, u64* __restrict__ ex, u32* __restrict__ nex,
                       unsigned long long* __restrict__ ntests, u32 excap) {
    u32 i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= nc) return;
    u64 n = cand[i];
    u32 nr[NSP];
    for (int t = 0; t < NSP; t++) nr[t] = (u32)(n % c_sp[t]);
    int L = 63 - __clzll(n);                    // 2^L <= n
    u64 tests = 0;
    // singles m = 2^a, K <= a ; pairs m = 2^a + 2^b, 1 <= a < b, b >= K ; need m <= n - 3
    for (int b = K; b <= L; b++) {
        for (int a = 0; a < b; a++) {           // a == 0 encodes the single 2^b
            u64 m = (1ULL << b) + (a ? (1ULL << a) : 0ULL);
            if (m > n - 3) continue;
            u64 x = n - m;
            bool dead = false;
            for (int t = 0; t < NSP; t++) {
                u32 q = c_sp[t];
                u32 r = nr[t] + 2 * q - c_p2[t][b] - (a ? c_p2[t][a] : 0u);
                if (r >= q) r -= q; if (r >= q) r -= q;
                if (r == 0) { dead = (x != q); break; }
            }
            if (dead) continue;
            tests++;
            if (!sprp2(x)) continue;
            if (is_prime_det(x)) { atomicAdd(ntests, tests); return; }
        }
    }
    atomicAdd(ntests, tests);
    u32 k = atomicAdd(nex, 1u);
    if (k < excap) ex[k] = n;
}

static bool g_prof = getenv("G1PROF") != 0; static double g_t[8]; static std::chrono::steady_clock::time_point g_last;
static void PT(int i) { if (!g_prof) return; cudaDeviceSynchronize(); auto now = std::chrono::steady_clock::now();
  if (i) g_t[i] += std::chrono::duration<double>(now - g_last).count(); g_last = now; }
int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: g1 LO HI [K] [dev]\n"); return 1; }
    u64 LO = strtoull(argv[1], 0, 0), HI = strtoull(argv[2], 0, 0);
    int K = argc > 3 ? atoi(argv[3]) : 20;
    int dev = argc > 4 ? atoi(argv[4]) : 0;
    if (LO % S || HI % S || LO < (1ULL << 30) || HI <= LO || HI > (1ULL << 62) || K < 8 || K > 24) { fprintf(stderr, "bad args\n"); return 1; }
    const bool legacy_or = getenv("G1_LEGACY_OR") != nullptr;
    const bool legacy_sieve = getenv("G1_LEGACY_SIEVE") != nullptr;
    CK(cudaSetDevice(dev));
    auto t0 = std::chrono::steady_clock::now();
    const u64 M = 1ULL << K; const u32 WB = (u32)(M / 2), WBw = WB / 32;
    // primes up to sqrt(HI)
    u64 lim = 2; while (lim * lim < HI) lim++;
    std::vector<char> comp(lim + 1, 0); std::vector<u32> med, lar;
    for (u64 i = 2; i <= lim; i++) if (!comp[i]) { for (u64 j = i * i; j <= lim; j += i) comp[j] = 1;
        if (i >= 37 && i < MEDMAX) med.push_back((u32)i); else if (i >= MEDMAX) lar.push_back((u32)i); }
    // pattern over u = (x-1)/2 for primes 3..17
    std::vector<u32> pat(PAT / 32 + 4, 0);
    for (u32 u = 0; u < PAT + 64; u++) {
        bool ok = true; const u32 qs[6] = {3, 5, 7, 11, 13, 17};
        for (int t = 0; t < 6; t++) if ((u % PAT) % qs[t] == (qs[t] - 1) / 2) ok = false;
        if (ok && (u >> 5) < pat.size()) pat[u >> 5] |= 1u << (u & 31);
    }
    std::vector<u32> pat2(PAT2 / 32 + 4, 0);
    for (u32 u = 0; u < PAT2 + 64; u++) {
        bool ok = true; const u32 qs[4] = {19, 23, 29, 31};
        for (int t = 0; t < 4; t++) if ((u % PAT2) % qs[t] == (qs[t] - 1) / 2) ok = false;
        if (ok && (u >> 5) < pat2.size()) pat2[u >> 5] |= 1u << (u & 31);
    }
    // initial offsets relative to segment start B0 = LO - S  (sieve LO-S..LO first; its tail = window)
    u64 B0 = LO - S;
    auto first_off = [&](u32 q, u64 B) -> u64 {   // first j with x = B+2j+1 = 0 mod q, x >= q^2
        u64 x0 = (u64)q * q;
        if (x0 < B + 1) { u64 r = (B + 1) % q; x0 = B + 1 + (r ? q - r : 0); if (!(x0 & 1)) x0 += q; }
        return (x0 - B - 1) / 2;
    };
    std::vector<u64> moff(med.size()), loff(lar.size());
    for (size_t i = 0; i < med.size(); i++) moff[i] = first_off(med[i], B0);
    for (size_t i = 0; i < lar.size(); i++) loff[i] = first_off(lar[i], B0);
    // medium primes whose q^2 lies beyond HI never matter; offsets clamp at 2^32-1 > SB: k_medium j stays >= TB? guard below
    // small shift list: m = 2^a (1<=a<K), 2^a+2^b (1<=a<b<K); stored as m/2 in increasing m
    std::vector<u32> sh2;
    for (u64 m = 2; m < M; m += 2) { if (__builtin_popcountll(m) <= 2) sh2.push_back((u32)(m / 2)); }
    // small primes for residue filter
    std::vector<u32> sp; for (u32 q = 3; sp.size() < NSP; q += 2) { bool pr = true; for (u32 d = 3; d * d <= q; d += 2) if (q % d == 0) pr = false; if (pr) sp.push_back(q); }
    u32 p2[NSP][64]; for (int t = 0; t < NSP; t++) { u64 v = 1; for (int a = 0; a < 64; a++) { p2[t][a] = (u32)v; v = v * 2 % sp[t]; } }
    CK(cudaMemcpyToSymbol(c_sp, sp.data(), sizeof(u32) * NSP));
    CK(cudaMemcpyToSymbol(c_p2, p2, sizeof(p2)));
    u32 *d_pat2, *d_once = nullptr; u32 *d_buf, *d_surv, *d_pat, *d_mp, *d_lp, *d_sh2, *d_cnt, *d_nex; u64 *d_moff, *d_loff;
    u64 *d_cand, *d_ex; unsigned long long* d_nt;
    const u32 CAP = 1u << 26; const u32 EXCAP = 1u << 20;
    CK(cudaMalloc(&d_buf, (WB + SB) / 8 + 64)); CK(cudaMalloc(&d_surv, SB / 8));
    if (!legacy_or) CK(cudaMalloc(&d_once, (WB + SB) / 8 + 64));
    CK(cudaMalloc(&d_pat2, pat2.size() * 4)); CK(cudaMemcpy(d_pat2, pat2.data(), pat2.size() * 4, cudaMemcpyHostToDevice)); CK(cudaMalloc(&d_pat, pat.size() * 4)); CK(cudaMemcpy(d_pat, pat.data(), pat.size() * 4, cudaMemcpyHostToDevice));
    CK(cudaMalloc(&d_mp, med.size() * 4 + 4)); CK(cudaMemcpy(d_mp, med.data(), med.size() * 4, cudaMemcpyHostToDevice));
    CK(cudaMalloc(&d_moff, med.size() * 8 + 8)); CK(cudaMemcpy(d_moff, moff.data(), med.size() * 8, cudaMemcpyHostToDevice));
    CK(cudaMalloc(&d_lp, lar.size() * 4 + 4)); CK(cudaMemcpy(d_lp, lar.data(), lar.size() * 4, cudaMemcpyHostToDevice));
    CK(cudaMalloc(&d_loff, lar.size() * 8 + 8)); CK(cudaMemcpy(d_loff, loff.data(), lar.size() * 8, cudaMemcpyHostToDevice));
    CK(cudaMalloc(&d_sh2, sh2.size() * 4)); CK(cudaMemcpy(d_sh2, sh2.data(), sh2.size() * 4, cudaMemcpyHostToDevice));
    CK(cudaMalloc(&d_cnt, 4)); CK(cudaMalloc(&d_nex, 4)); CK(cudaMalloc(&d_nt, 8));
    CK(cudaMalloc(&d_cand, (u64)CAP * 8)); CK(cudaMalloc(&d_ex, (u64)EXCAP * 8));
    CK(cudaMemset(d_nt, 0, 8)); { unsigned long long z = 0; CK(cudaMemcpyToSymbol(g_pc, &z, 8)); } CK(cudaMemset(d_buf, 0, (WB + SB) / 8 + 64));
    if (legacy_sieve) CK(cudaFuncSetAttribute(k_medium, cudaFuncAttributeMaxDynamicSharedMemorySize, TBB));
    u32* segp = d_buf + WBw;
    u64 tot_surv = 0, tot_ex = 0; int pending = 0; CK(cudaMemset(d_cnt, 0, 4));
    std::vector<u64> exl;
    int nmed = (int)med.size(), nl = (int)lar.size();
    int nA = 0; while (nA < nmed && nA < 64 && med[nA] < 128) nA++;
    for (u64 B = B0; B < HI; B += S) {
        // sieve segment [B, B+S) into segp
        PT(0);
        if (legacy_sieve) k_medium<<<SB / TBB, 1024, TBB>>>(segp, d_pat, d_pat2, B / 2, d_mp, d_moff, nmed, nA);
        else k_medium_atomic<<<SB / TBB, 512>>>(segp, d_pat, d_pat2, B / 2, d_mp, d_moff, nmed, nA);
        PT(1);
        if (nl) k_large<<<(nl + 255) / 256, 256>>>(segp, d_lp, d_loff, nl); PT(2);
        k_advance_med<<<(nmed + 255) / 256, 256>>>(d_mp, d_moff, nmed);
        if (B >= LO) {
            k_popc<<<(SB / 32 + 255) / 256, 256>>>(segp);
            PT(3);
            if (legacy_or) {
                k_and<<<(SB / 32 + 255) / 256, 256>>>(d_buf, d_surv, d_sh2, (int)sh2.size(), WBw);
            } else {
                const int nwords = WBw + SB / 32;
                k_grow<<<(nwords + 255) / 256, 256>>>(d_buf, d_once, K, nwords);
                k_finish<<<(SB / 32 + 255) / 256, 256>>>(d_once, d_surv, K, WBw);
            }
            PT(4);
            k_compact<<<(SB / 32 + 255) / 256, 256>>>(d_surv, B, d_cand, d_cnt, CAP);
            pending++;
        }
        // Even a completely uncovered segment cannot wrap the 32-bit count.
        // 16 * SB < 2^32 and host rejects any batch that exceeded capacity.
        if (pending && (pending >= 16 || B + S >= HI)) {
            u32 nc; CK(cudaMemcpy(&nc, d_cnt, 4, cudaMemcpyDeviceToHost));
            if (nc > CAP) { fprintf(stderr, "CAP overflow\n"); return 3; }
            tot_surv += nc;
            CK(cudaMemset(d_nex, 0, 4));
            PT(5); if (nc) k_test<<<(nc + 127) / 128, 128>>>(d_cand, nc, K, d_ex, d_nex, d_nt, EXCAP); PT(6);
            u32 ne; CK(cudaMemcpy(&ne, d_nex, 4, cudaMemcpyDeviceToHost));
            if (ne > EXCAP) { fprintf(stderr, "EXCAP overflow\n"); return 3; }
            if (ne) { std::vector<u64> t(ne); CK(cudaMemcpy(t.data(), d_ex, ne * 8, cudaMemcpyDeviceToHost)); exl.insert(exl.end(), t.begin(), t.end()); }
            tot_ex += ne;
            CK(cudaMemset(d_cnt, 0, 4));
            pending = 0;
        }
        // window <- last WB bits of the segment
        CK(cudaMemcpy(d_buf, segp + (SB - WB) / 32, WB / 8, cudaMemcpyDeviceToDevice));
        CK(cudaGetLastError());
    }
    CK(cudaDeviceSynchronize());
    std::sort(exl.begin(), exl.end());
    for (u64 n : exl) printf("%llu\n", n);
    unsigned long long nt; CK(cudaMemcpy(&nt, d_nt, 8, cudaMemcpyDeviceToHost));
    unsigned long long pc; CK(cudaMemcpyFromSymbol(&pc, g_pc, 8));
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    fprintf(stderr, "# G1 LO=%llu HI=%llu K=%d shifts=%zu survivors_after_window=%llu tests=%llu exceptions=%llu primes=%llu time=%.1fs\n",
            LO, HI, K, sh2.size() + 1, tot_surv, nt, tot_ex, pc, secs);
    if (g_prof) fprintf(stderr, "# prof medium %.2f large %.2f and %.2f test %.2f\n", g_t[1], g_t[2], g_t[4], g_t[6]);
    return 0;
}

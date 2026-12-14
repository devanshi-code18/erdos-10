/* Exact odd-prime coverage, compatible with A07 fwd for J=1,2.
 * gcc -std=c11 -O3 -march=native -pthread fwd_fast.c -o fwd_fast
 * Usage: fwd_fast LO HI J K threads [logW [logBatch]]
 * logW: closure sub-block width in integers. logBatch: log2 of sub-blocks sharing a sieve.
 * The MR bases and Montgomery arithmetic follow A07 (see report for exactness and limits).
 */
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t u64;
typedef unsigned __int128 u128;
static u64 lo, hi, width, batch, jobs, next_job;
static u64 aguard, guard, survivors;
static unsigned J, K;
static uint32_t *bp;
static size_t nbp, out_n, out_cap;
static int profile;
static int simple_sieve;
static unsigned chunk_cut = 65536, tile_cut = 1024, cofactor_cut = 1048576;
typedef struct { u64 n; unsigned w; u64 m; } record;
static record *out;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static double costs[3];

static void die(const char *s) { fprintf(stderr, "fwd_fast: %s\n", s); exit(1); }
static void *alloc(size_t n) { void *p = malloc(n); if (!p) die("allocation failed"); return p; }
static void *alloc_words(u64 n) {
    void *p = NULL;
    if (n > SIZE_MAX / sizeof(u64) || posix_memalign(&p, 64, n * sizeof(u64))) die("bitmap allocation failed");
    return p;
}
static double now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) die("CPU clock failed");
    return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}
static u64 words(u64 nbits) { return (nbits + 63) / 64; }
static u64 mask(unsigned n) { return (UINT64_C(1) << n) - 1; }
static void clear_bit(u64 *bits, u64 k) { bits[k >> 6] &= ~(UINT64_C(1) << (k & 63)); }
static void set_bit(u64 *bits, u64 k) { bits[k >> 6] |= UINT64_C(1) << (k & 63); }

/* Exactly the A07 deterministic uint64 MR base set; all tested n < 2^62. */
static inline u64 mont_mul(u64 a, u64 b, u64 n, u64 ninv) {
    u128 t = (u128)a * b;
    u64 m = (u64)t * ninv;
    u64 r = (u64)((t + (u128)m * n) >> 64);
    return r >= n ? r - n : r;
}
#define TRIAL_PRIMES(X) \
    X(3) X(5) X(7) X(11) X(13) X(17) X(19) X(23) X(29) X(31) X(37) X(41) \
    X(43) X(47) X(53) X(59) X(61) X(67) X(71) X(73) X(79) X(83) X(89) X(97)
static int prime(u64 n) {
    if (n < 2 || !(n & 1)) return n == 2;
    if (n <= 97) {
        switch (n) {
#define IS_SMALL_PRIME(p) case p:
        TRIAL_PRIMES(IS_SMALL_PRIME) return 1;
#undef IS_SMALL_PRIME
        default: return 0;
        }
    }
    /* Constant divisors let optimizing compilers use multiply/compare. */
#define DIVIDES(p) if (n % p == 0) return 0;
    TRIAL_PRIMES(DIVIDES)
#undef DIVIDES
    if (n < 101 * 101) return 1;
    int s = __builtin_ctzll(n - 1);
    u64 d = (n - 1) >> s, inv = n;
    for (int i = 0; i < 6; ++i) inv *= 2 - n * inv;
    u64 ninv = -inv;
    u64 one = (u64)(((u128)1 << 64) % n), none = n - one;
    u64 r2 = (u64)((u128)one * one % n);
    static const u64 bases[] = {2,325,9375,28178,450775,9780504,1795265022};
    for (unsigned i = 0; i < sizeof bases / sizeof *bases; ++i) {
        u64 a = bases[i] < n ? bases[i] : bases[i] % n;
        if (!a) continue;
        u64 x = mont_mul(a, r2, n, ninv), y = one;
        for (u64 e = d; e; e >>= 1) {
            if (e & 1) y = mont_mul(y, x, n, ninv);
            x = mont_mul(x, x, n, ninv);
        }
        if (y == one || y == none) continue;
        int passed = 0;
        for (int j = 1; j < s; ++j) {
            y = mont_mul(y, y, n, ninv);
            if (y == none) { passed = 1; break; }
            if (y == one) break;
        }
        if (!passed) return 0;
    }
    return 1;
}

static void make_base(void) {
    /* Integer floor sqrt(hi - 1), deliberately not a floating point bound. */
    u64 l = 0, r = UINT64_C(1) << 31;
    while (r - l > 1) {
        u64 m = (r + l) / 2;
        if (m * m < hi) l = m; else r = m;
    }
    u64 n = (l + 1) / 2, nw = words(n);   /* odd coordinates 2*j+1 <= l */
    u64 *is = alloc_words(nw + 1);
    memset(is, 0xff, nw * sizeof *is);
    if (nw && (n & 63)) is[nw-1] &= mask((unsigned)(n & 63));
    if (n) clear_bit(is, 0);
    for (u64 p = 3; p * p <= l; p += 2) {
        u64 j = p / 2;
        if ((is[j >> 6] >> (j & 63)) & 1)
            for (u64 k = p * p / 2; k < n; k += p) clear_bit(is, k);
    }
    for (u64 i = 0; i < nw; ++i) nbp += (size_t)__builtin_popcountll(is[i]);
    bp = alloc((nbp ? nbp : 1) * sizeof *bp);
    size_t ix = 0;
    for (u64 i = 0; i < nw; ++i) {
        for (u64 x = is[i]; x; x &= x - 1)
            bp[ix++] = (uint32_t)(128 * i + 2 * (u64)__builtin_ctzll(x) + 1);
    }
    assert(ix == nbp);
    free(is);
}

typedef struct { unsigned p[5], count; u64 period, inverse; u64 *map; } wheel;
static wheel wh[] = {
    {{3,5,7,11,13},5,0,0,NULL}, {{17,19,23},3,0,0,NULL},
    {{29,31},2,0,0,NULL}, {{37,41,43},3,0,0,NULL}, {{47,53},2,0,0,NULL},
};
#define NWHEEL (sizeof wh / sizeof *wh)
#define WHEEL_MAX 53
static void init_wheels(void) {
    for (size_t i = 0; i < NWHEEL; ++i) {
        wheel *w = &wh[i];
        u64 period = 1;
        for (unsigned j = 0; j < w->count; ++j) period *= w->p[j];
        w->period = period;
        for (u64 j = 1; j < 64; ++j) if ((j * period + 1) % 64 == 0) {
            w->inverse = (j * period + 1) / 64;
            break;
        }
        assert(w->inverse && ((64 * w->inverse) % period == 1));
        w->map = alloc_words(period);
        memset(w->map, 0xff, period * sizeof(u64));
        for (unsigned j = 0; j < w->count; ++j) {
            unsigned p = w->p[j];
            for (u64 k = p / 2; k < 64 * period; k += p) clear_bit(w->map, k);
        }
    }
}

static void apply_wheel(u64 *restrict dst, u64 nw, int64_t start, const wheel *w, int first) {
    int64_t r = start % (int64_t)w->period;
    if (r < 0) r += (int64_t)w->period;
    u64 at = (u64)r * w->inverse % w->period;
    while (nw) {
        u64 take = w->period - at;
        if (take > nw) take = nw;
        const u64 *src = w->map + at;
        if (first) memcpy(dst, src, take * sizeof *dst);
        else for (u64 i = 0; i < take; ++i) dst[i] &= src[i];
        dst += take;
        nw -= take;
        at = 0;
    }
}

/* Index k is the odd integer 2*(start+k)+1.  Start striking at p^2. */
static void strike(u64 *restrict a, int64_t start, u64 len, const uint32_t *from, const uint32_t *to) {
    int64_t end = start + (int64_t)len;
    for (const uint32_t *pp = from; pp != to; ++pp) {
        u64 p = *pp;
        int64_t sq = (int64_t)(p * p / 2);
        if (sq >= end) break;
        u64 k;
        if (sq >= start) k = (u64)(sq - start);
        else {
            /* sq >= 0, so start > 0 here. Multiples have index p/2 modulo p. */
            u64 r = ((u64)start + (p + 1) / 2) % p;
            k = r ? p - r : 0;
        }
        for (; k < len; k += p) clear_bit(a, k);
    }
}

/* Dense strike over cofactors coprime to 30.  Cofactors divisible by 2 aren't
 * in the bitmap; those divisible by 3 or 5 were already cleared by wh[0]. */
static void strike_cofactor(u64 *restrict a, int64_t start, u64 len,
                            const uint32_t *from, const uint32_t *to) {
    static const unsigned keep[] = {0, 3, 5, 6, 8, 9, 11, 14};
    int64_t end = start + (int64_t)len;
    for (const uint32_t *pp = from; pp != to; ++pp) {
        u64 p = *pp, h = p / 2;
        int64_t sq = (int64_t)(p * p / 2);
        if (sq >= end) break;
        u64 t = sq >= start ? h : ((u64)start - h + p - 1) / p;
        u64 k = (u64)((int64_t)(p * t + h) - start);
        unsigned phase = (unsigned)(t % 15);
        if (phase) {
            for (unsigned u = 0; u < 8; ++u) if (keep[u] >= phase) {
                u64 j = k + (keep[u] - phase) * p;
                if (j < len) clear_bit(a, j);
            }
            k += (15 - phase) * p;
        }
        for (; k + 14 * p < len; k += 15 * p) {
            clear_bit(a, k);
            clear_bit(a, k + 3 * p);
            clear_bit(a, k + 5 * p);
            clear_bit(a, k + 6 * p);
            clear_bit(a, k + 8 * p);
            clear_bit(a, k + 9 * p);
            clear_bit(a, k + 11 * p);
            clear_bit(a, k + 14 * p);
        }
        for (unsigned u = 0; u < 8; ++u) {
            u64 j = k + keep[u] * p;
            if (j >= len) break;
            clear_bit(a, j);
        }
    }
}

static void strike_wheel(u64 *a, int64_t start, u64 len, const uint32_t *from, const uint32_t *to) {
    const uint32_t *split = from;
    while (split < to && *split < cofactor_cut) ++split;
    strike_cofactor(a, start, len, from, split);
    strike(a, start, len, split, to);
}

static void sieve(u64 *a, int64_t start, u64 nbits) {
    u64 nw = words(nbits);
    if (simple_sieve) {
        memset(a, 0xff, nw * sizeof *a);
        strike(a, start, nbits, bp, bp + nbp);
    } else {
        size_t s = 0, mid, large;
        while (s < nbp && bp[s] <= WHEEL_MAX) ++s;
        mid = s;
        while (mid < nbp && bp[mid] < tile_cut) ++mid;
        large = mid;
        while (large < nbp && bp[large] < chunk_cut) ++large;
        /* Cache-sized tiles for frequent writes, one long pass for sparse writes. */
        const u64 tile = UINT64_C(1) << 17;  /* odd bits (16 KiB) */
        const u64 block = width / 2;
        for (u64 k = 0; k < nbits; k += block) {
            u64 blen = nbits - k < block ? nbits - k : block;
            for (u64 t = 0; t < blen; t += tile) {
                u64 len = blen - t < tile ? blen - t : tile;
                int64_t v = start + (int64_t)(k + t);
                u64 *dst = a + (k + t) / 64;
                for (size_t p = 0; p < NWHEEL; ++p) apply_wheel(dst, words(len), v, &wh[p], p == 0);
                strike_wheel(dst, v, len, bp + s, bp + mid);
            }
            strike_wheel(a + k / 64, start + (int64_t)k, blen, bp + mid, bp + large);
        }
        strike_wheel(a, start, nbits, bp + large, bp + nbp);
        /* The periodic mask removes the wheel primes themselves; put them back. */
        for (size_t p = 0; p < NWHEEL; ++p) for (unsigned j = 0; j < wh[p].count; ++j) {
            int64_t k = (int64_t)(wh[p].p[j] / 2) - start;
            if (k >= 0 && (u64)k < nbits) set_bit(a, (u64)k);
        }
    }
    if (start < 1) {
        u64 negative_bits = (u64)(1 - start);
        if (negative_bits > nbits) negative_bits = nbits;
        memset(a, 0, (negative_bits / 64) * sizeof *a);
        if (negative_bits & 63) a[negative_bits / 64] &= ~mask((unsigned)(negative_bits & 63));
    }
    if (nbits & 63) a[nw-1] &= mask((unsigned)(nbits & 63));
    a[nw] = 0;  /* a gather can read the extra word at the tail */
}

static void gather_or(u64 *restrict dst, const u64 *restrict src, u64 o, u64 n) {
    src += o >> 6;
    unsigned b = (unsigned)(o & 63);
    if (!b) for (u64 i = 0; i < n; ++i) dst[i] |= src[i];
    else for (u64 i = 0; i < n; ++i) dst[i] |= (src[i] >> b) | (src[i+1] << (64 - b));
}

/* Coordinates/slides here are in odd bits (one half of the shift in integers).
 * Two stages: A = P | OR_{1 <= a <= K-2}(P << 2^(a-1)).
 * R = A | OR_{1 <= a <= K-1}(A << 2^(a-1)). Same-bit pairs are legal here:
 * their sum is a singleton still below 2^K, as A never includes the largest term.
 */
static void closure(u64 *restrict R, u64 *restrict A, const u64 *restrict P, u64 target, u64 rw) {
    if (J == 1 || K <= 2) {
        memcpy(R, P + target / 64, rw * sizeof *R);
        for (unsigned a = 1; a < K; ++a) gather_or(R, P, target - (UINT64_C(1) << (a - 1)), rw);
    } else {
        u64 start = target - aguard, aw = rw + aguard / 64;
        memcpy(A, P + start / 64, aw * sizeof *A);
        for (unsigned a = 1; a + 1 < K; ++a) gather_or(A, P, start - (UINT64_C(1) << (a - 1)), aw);
        memcpy(R, A + aguard / 64, rw * sizeof *R);
        for (unsigned a = 1; a < K; ++a) gather_or(R, A, aguard - (UINT64_C(1) << (a - 1)), rw);
    }
}

static int far_cover(u64 n) {
    for (unsigned a = K; a < 62; ++a) {
        u64 A = UINT64_C(1) << a;
        if (A + 3 > n) break;
        if (prime(n - A)) return 1;
        if (J == 2) for (unsigned b = 1; b < a; ++b) {
            u64 m = A + (UINT64_C(1) << b);
            if (m + 3 > n) break;
            if (prime(n - m)) return 1;
        }
    }
    return 0;
}

static record exact_bodd(u64 n) {
    int bits = 64 - __builtin_clzll(n);
    int max_w = __builtin_popcountll(n - 3); /* n-3 is an even witness, p=3. */
    for (int w = (int)J + 1; w <= max_w; ++w) {
        int idx[62];
        for (int i = 0; i < w; ++i) idx[i] = i + 1;
        for (;;) {
            u64 m = 0;
            for (int i = 0; i < w; ++i) m |= UINT64_C(1) << idx[i];
            if (m + 3 <= n && prime(n - m)) return (record){n, (unsigned)w, m};
            int i = w - 1;
            while (i >= 0 && idx[i] == bits - w + i) --i;
            if (i < 0) break;
            ++idx[i];
            for (int k = i + 1; k < w; ++k) idx[k] = idx[k-1] + 1;
        }
    }
    die("coverage invariant violated (no witness even though p=3)");
    return (record){0,0,0};
}

static void add_result(record r) {
    pthread_mutex_lock(&mu);
    if (out_n == out_cap) {
        if (out_cap > SIZE_MAX / 2 / sizeof *out) die("output too large");
        out_cap = out_cap ? 2 * out_cap : 64;
        record *b = realloc(out, out_cap * sizeof *out);
        if (!b) die("result allocation failed");
        out = b;
    }
    out[out_n++] = r;
    pthread_mutex_unlock(&mu);
}

static void *worker(void *unused) {
    (void)unused;
    u64 maxspan = hi - lo < width * batch ? hi - lo : width * batch;
    u64 *P = alloc_words(words(guard + maxspan / 2) + 1);
    u64 *A = alloc_words(words(aguard + (maxspan < width ? maxspan : width) / 2) + 1);
    u64 *R = alloc_words(words((maxspan < width ? maxspan : width) / 2) + 1);
    double secs[3] = {0};
    u64 surv = 0;
    for (;;) {
        u64 job = __atomic_fetch_add(&next_job, 1, __ATOMIC_RELAXED);
        if (job >= jobs) break;
        u64 B = lo + job * (width * batch);
        u64 span = hi - B < width * batch ? hi - B : width * batch;
        double t = profile ? now() : 0;
        sieve(P, (int64_t)(B / 2) - (int64_t)guard, guard + span / 2);
        if (profile) secs[0] += now() - t;
        for (u64 delta = 0; delta < span; delta += width) {
            u64 len = span - delta < width ? span - delta : width;
            u64 rw = words(len / 2);
            if (!rw) break;
            t = profile ? now() : 0;
            closure(R, A, P, guard + delta / 2, rw);
            if (profile) secs[1] += now() - t;
            t = profile ? now() : 0;
            for (u64 i = 0; i < rw; ++i) {
                u64 z = ~R[i];
                if (i + 1 == rw && ((len / 2) & 63)) z &= mask((unsigned)((len / 2) & 63));
                if (!B && !delta && !i) z &= ~UINT64_C(1);  /* n=1 is not in the domain */
                while (z) {
                    u64 n = B + delta + 1 + 128 * i + 2 * (u64)__builtin_ctzll(z);
                    z &= z - 1;
                    ++surv;
                    if (!far_cover(n)) add_result(exact_bodd(n));
                }
            }
            if (profile) secs[2] += now() - t;
        }
    }
    pthread_mutex_lock(&mu);
    survivors += surv;
    for (unsigned i = 0; i < 3; ++i) costs[i] += secs[i];
    pthread_mutex_unlock(&mu);
    free(P); free(A); free(R);
    return NULL;
}

static int compare(const void *a, const void *b) {
    u64 x = ((const record *)a)->n, y = ((const record *)b)->n;
    return (x > y) - (x < y);
}
static u64 number(const char *s) {
    char *end;
    if (!s || *s < '0' || *s > '9') die("expected unsigned integer");
    errno = 0;
    unsigned long long x = strtoull(s, &end, 0);
    if (errno || *end) die("invalid unsigned integer");
    return (u64)x;
}
int main(int argc, char **argv) {
    if (argc < 6 || argc > 8) die("usage: fwd_fast LO HI J K threads [logW [logBatch]]");
    lo = number(argv[1]); hi = number(argv[2]);
    u64 j = number(argv[3]), k = number(argv[4]), threads = number(argv[5]);
    u64 logw = argc >= 7 ? number(argv[6]) : 23;
    u64 logb = argc >= 8 ? number(argv[7]) : (logw <= 26 ? 4 : logw <= 30 ? 30 - logw : 0);
    if (lo % 128 || hi <= lo || hi >= (UINT64_C(1) << 62) || (j != 1 && j != 2) || !k || k > 30 ||
        !threads || threads > 512 || logw < 7 || logw > 30 || logb > 23 || logw + logb > 30)
        die("require LO multiple of 128, LO<HI<2^62, J=1 or 2, K=1..30, threads=1..512, logW>=7, logBatch>=0, logW+logBatch<=30");
    J = (unsigned)j; K = (unsigned)k;
    width = UINT64_C(1) << logw; batch = UINT64_C(1) << logb;
    profile = getenv("FWD_PROFILE") != NULL;
    simple_sieve = getenv("FWD_SIMPLE_SIEVE") != NULL;
    const char *cc = getenv("FWD_CHUNK_CUT");
    const char *tc = getenv("FWD_TILE_CUT");
    const char *dc = getenv("FWD_COFACTOR_CUT");
    u64 cv = cc ? number(cc) : chunk_cut, tv = tc ? number(tc) : tile_cut;
    u64 dv = dc ? number(dc) : cofactor_cut;
    if (tv <= WHEEL_MAX || cv < tv || cv > UINT32_MAX || dv > UINT32_MAX) die("invalid sieve cutoffs");
    chunk_cut = (unsigned)cv; tile_cut = (unsigned)tv; cofactor_cut = (unsigned)dv;
    u64 max_single = K > 1 ? UINT64_C(1) << (K - 2) : 0;
    if (J == 2 && K > 2) aguard = 64 * words(max_single);
    guard = J == 2 && K > 2 ? aguard + 64 * words(max_single / 2) : 64 * words(max_single);
    u64 span = width * batch;
    jobs = (hi - lo + span - 1) / span;
    if (threads > jobs) threads = jobs;
    double t = profile ? now() : 0;
    make_base();
    if (!simple_sieve) init_wheels();
    double init = profile ? now() - t : 0;
    pthread_t p[512];
    for (u64 i = 0; i + 1 < threads; ++i) if (pthread_create(p + i, NULL, worker, NULL)) die("pthread_create failed");
    worker(NULL);
    for (u64 i = 0; i + 1 < threads; ++i) if (pthread_join(p[i], NULL)) die("pthread_join failed");
    if (out_n) qsort(out, out_n, sizeof *out, compare);
    for (size_t i = 0; i < out_n; ++i) printf("%" PRIu64 " %u %" PRIu64 "\n", out[i].n, out[i].w, out[i].m);
    if (fflush(stdout) || ferror(stdout)) die("result write failed");
    unsigned shifts = 1 + K - 1 + (J == 2 ? (K - 1) * (K > 1 ? K - 2 : 0) / 2 : 0);
    fprintf(stderr, "# LO=%" PRIu64 " HI=%" PRIu64 " J=%u K=%u shifts=%u survivors_after_window=%" PRIu64 " exceptions=%zu\n",
            lo, hi, J, K, shifts, survivors, out_n);
    if (profile) fprintf(stderr, "# cpu_s init=%.6f sieve=%.6f closure=%.6f far_and_output=%.6f base_primes=%zu\n",
                         init, costs[0], costs[1], costs[2], nbp);
    free(bp); free(out);
    if (!simple_sieve) for (size_t i = 0; i < NWHEEL; ++i) free(wh[i].map);
    return 0;
}

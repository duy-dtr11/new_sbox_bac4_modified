/*
 * keccak_benchmark.c - Keccak-f[1600] (24 rounds) and SHA3-style hashing,
 * three variants that differ ONLY in the nonlinear layer:
 *   [0] original chi                      (FIPS 202)
 *   [1] S_m, direct ANF (2.44)-(2.48)     (naive: 10 AND + 7 XOR per lane, 85 ops per plane)
 *   [2] S_m, reduced form (2.50) / Algorithm 2.1 (9 ops per lane, 45 per plane)
 * theta, rho, pi, iota, round constants, rates and padding are identical.
 * Variants [1] and [2] are experimental and are NOT SHA3.
 *
 * Windows: QueryThreadCycleTime (thread cycle counter, TSC-based on modern CPUs).
 * Linux x86-64: RDTSCP (invariant-TSC reference ticks). Report the counter used.
 *
 * Build (GCC/MinGW): gcc -O3 -std=c11 -Wall -Wextra keccak_benchmark.c -o keccak_bench
 * Build (MSVC):      cl /O2 /std:c11 /W4 /TC keccak_benchmark.c /Fe:keccak_bench.exe
 * Usage: keccak_bench [permutations_per_trial] [odd_trials] [message_bytes] [hashes_per_trial]
 * Defaults: 100000 11 1048576 8
 */
#ifndef _WIN32
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0600
#endif
#include <windows.h>
#else
#if !defined(__x86_64__) && !defined(__i386__)
#error "The non-Windows counter in this benchmark requires x86/x86-64 RDTSCP."
#endif
#include <sched.h>
#include <x86intrin.h>
#endif

#if defined(_MSC_VER)
#define NOINLINE __declspec(noinline)
#define FORCE_INLINE __forceinline
#else
#define NOINLINE __attribute__((noinline))
#define FORCE_INLINE inline __attribute__((always_inline))
#endif

typedef uint64_t u64;
typedef void (*perm_fn)(u64 state[25]);
static volatile u64 benchmark_sink = 0;

static FORCE_INLINE u64 rotl64(u64 x, unsigned int n) {
    n &= 63;
    return n ? (x << n) | (x >> (64 - n)) : x;
}

static const u64 RC[24] = {
    UINT64_C(0x0000000000000001), UINT64_C(0x0000000000008082),
    UINT64_C(0x800000000000808a), UINT64_C(0x8000000080008000),
    UINT64_C(0x000000000000808b), UINT64_C(0x0000000080000001),
    UINT64_C(0x8000000080008081), UINT64_C(0x8000000000008009),
    UINT64_C(0x000000000000008a), UINT64_C(0x0000000000000088),
    UINT64_C(0x0000000080008009), UINT64_C(0x000000008000000a),
    UINT64_C(0x000000008000808b), UINT64_C(0x800000000000008b),
    UINT64_C(0x8000000000008089), UINT64_C(0x8000000000008003),
    UINT64_C(0x8000000000008002), UINT64_C(0x8000000000000080),
    UINT64_C(0x000000000000800a), UINT64_C(0x800000008000000a),
    UINT64_C(0x8000000080008081), UINT64_C(0x8000000000008080),
    UINT64_C(0x0000000080000001), UINT64_C(0x8000000080008008)
};

/* The SAME theta, rho, and pi implementation is used by both permutations. */
static FORCE_INLINE void theta_rho_pi(u64 st[25]) {
    u64 C0 = st[0] ^ st[5] ^ st[10] ^ st[15] ^ st[20];
    u64 C1 = st[1] ^ st[6] ^ st[11] ^ st[16] ^ st[21];
    u64 C2 = st[2] ^ st[7] ^ st[12] ^ st[17] ^ st[22];
    u64 C3 = st[3] ^ st[8] ^ st[13] ^ st[18] ^ st[23];
    u64 C4 = st[4] ^ st[9] ^ st[14] ^ st[19] ^ st[24];
    u64 D0 = C4 ^ rotl64(C1, 1);
    u64 D1 = C0 ^ rotl64(C2, 1);
    u64 D2 = C1 ^ rotl64(C3, 1);
    u64 D3 = C2 ^ rotl64(C4, 1);
    u64 D4 = C3 ^ rotl64(C0, 1);

    st[0] ^= D0; st[5] ^= D0; st[10] ^= D0; st[15] ^= D0; st[20] ^= D0;
    st[1] ^= D1; st[6] ^= D1; st[11] ^= D1; st[16] ^= D1; st[21] ^= D1;
    st[2] ^= D2; st[7] ^= D2; st[12] ^= D2; st[17] ^= D2; st[22] ^= D2;
    st[3] ^= D3; st[8] ^= D3; st[13] ^= D3; st[18] ^= D3; st[23] ^= D3;
    st[4] ^= D4; st[9] ^= D4; st[14] ^= D4; st[19] ^= D4; st[24] ^= D4;

    u64 t = st[1], tmp;
    tmp = st[10]; st[10] = rotl64(t, 1); t = tmp;
    tmp = st[7];  st[7]  = rotl64(t, 3); t = tmp;
    tmp = st[11]; st[11] = rotl64(t, 6); t = tmp;
    tmp = st[17]; st[17] = rotl64(t, 10); t = tmp;
    tmp = st[18]; st[18] = rotl64(t, 15); t = tmp;
    tmp = st[3];  st[3]  = rotl64(t, 21); t = tmp;
    tmp = st[5];  st[5]  = rotl64(t, 28); t = tmp;
    tmp = st[16]; st[16] = rotl64(t, 36); t = tmp;
    tmp = st[8];  st[8]  = rotl64(t, 45); t = tmp;
    tmp = st[21]; st[21] = rotl64(t, 55); t = tmp;
    tmp = st[24]; st[24] = rotl64(t, 2);  t = tmp;
    tmp = st[4];  st[4]  = rotl64(t, 14); t = tmp;
    tmp = st[15]; st[15] = rotl64(t, 27); t = tmp;
    tmp = st[23]; st[23] = rotl64(t, 41); t = tmp;
    tmp = st[19]; st[19] = rotl64(t, 56); t = tmp;
    tmp = st[13]; st[13] = rotl64(t, 8); t = tmp;
    tmp = st[12]; st[12] = rotl64(t, 25); t = tmp;
    tmp = st[2];  st[2]  = rotl64(t, 43); t = tmp;
    tmp = st[20]; st[20] = rotl64(t, 62); t = tmp;
    tmp = st[14]; st[14] = rotl64(t, 18); t = tmp;
    tmp = st[22]; st[22] = rotl64(t, 39); t = tmp;
    tmp = st[9];  st[9]  = rotl64(t, 61); t = tmp;
    tmp = st[6];  st[6]  = rotl64(t, 20); t = tmp;
    st[1] = rotl64(t, 44);
}


#define NVAR 3
static const char *VAR_NAME[NVAR] = {"chi (goc)", "S_m ANF truc tiep", "S_m rut gon (TT 2.1)"};

static NOINLINE void keccak_f_original(u64 st[25]) {
    for (int round = 0; round < 24; ++round) {
        theta_rho_pi(st);
        for (int j = 0; j < 25; j += 5) {
            u64 x0 = st[j], x1 = st[j+1], x2 = st[j+2], x3 = st[j+3], x4 = st[j+4];
            st[j]   = x0 ^ ((~x1) & x2);
            st[j+1] = x1 ^ ((~x2) & x3);
            st[j+2] = x2 ^ ((~x3) & x4);
            st[j+3] = x3 ^ ((~x4) & x0);
            st[j+4] = x4 ^ ((~x0) & x1);
        }
        st[0] ^= RC[round];
    }
}

/* S_m written directly from the ANF (2.44)-(2.48). */
static NOINLINE void keccak_f_sm_anf(u64 st[25]) {
    for (int round = 0; round < 24; ++round) {
        theta_rho_pi(st);
        for (int j = 0; j < 25; j += 5) {
            u64 x0 = st[j], x1 = st[j+1], x2 = st[j+2], x3 = st[j+3], x4 = st[j+4];
            const u64 ONE = UINT64_MAX;
            u64 y0 = ONE ^ x4 ^ (x0 & x1) ^ (x0 & x3) ^ (x0 & x4)
                ^ (x0 & x1 & x3) ^ (x1 & x2 & x4) ^ (x0 & x1 & x2 & x3);
            u64 y1 = ONE ^ x0 ^ (x0 & x1) ^ (x1 & x2) ^ (x1 & x4)
                ^ (x0 & x2 & x3) ^ (x1 & x2 & x4) ^ (x1 & x2 & x3 & x4);
            u64 y2 = ONE ^ x1 ^ (x0 & x2) ^ (x1 & x2) ^ (x2 & x3)
                ^ (x0 & x2 & x3) ^ (x1 & x3 & x4) ^ (x0 & x2 & x3 & x4);
            u64 y3 = ONE ^ x2 ^ (x1 & x3) ^ (x2 & x3) ^ (x3 & x4)
                ^ (x0 & x2 & x4) ^ (x1 & x3 & x4) ^ (x0 & x1 & x3 & x4);
            u64 y4 = ONE ^ x3 ^ (x0 & x4) ^ (x2 & x4) ^ (x3 & x4)
                ^ (x0 & x1 & x3) ^ (x0 & x2 & x4) ^ (x0 & x1 & x2 & x4);
            st[j] = y0; st[j+1] = y1; st[j+2] = y2; st[j+3] = y3; st[j+4] = y4;
        }
        st[0] ^= RC[round];
    }
}

/* S_m in the reduced form (2.50), Algorithm 2.1:
   E[x] = (u0 & ((u1 | u3) ^ u4 ^ (t & u3))) ^ (~u4 | t),  t = u1 & u2,
   u_k = D[x+k mod 5]. 3 AND + 2 OR + 3 XOR + 1 NOT per lane. */
#define SM_LANE(u0,u1,u2,u3,u4) \
    ((u0 & ((u1 | u3) ^ u4 ^ ((u1 & u2) & u3))) ^ ((~u4) | (u1 & u2)))
static NOINLINE void keccak_f_sm_opt(u64 st[25]) {
    for (int round = 0; round < 24; ++round) {
        theta_rho_pi(st);
        for (int j = 0; j < 25; j += 5) {
            u64 a0 = st[j], a1 = st[j+1], a2 = st[j+2], a3 = st[j+3], a4 = st[j+4];
            st[j]   = SM_LANE(a0, a1, a2, a3, a4);
            st[j+1] = SM_LANE(a1, a2, a3, a4, a0);
            st[j+2] = SM_LANE(a2, a3, a4, a0, a1);
            st[j+3] = SM_LANE(a3, a4, a0, a1, a2);
            st[j+4] = SM_LANE(a4, a0, a1, a2, a3);
        }
        st[0] ^= RC[round];
    }
}

static const perm_fn PERM_VARIANTS[NVAR] = {keccak_f_original, keccak_f_sm_anf, keccak_f_sm_opt};

/* Lookup tables (x0 = least significant bit), Table 2.6 and Table 2.23. */
static const uint8_t CHI_LUT[32] = {
    0x00,0x09,0x12,0x0B,0x05,0x0C,0x16,0x0F,0x0A,0x03,0x18,0x01,0x0D,0x04,0x1E,0x07,
    0x14,0x15,0x06,0x17,0x11,0x10,0x02,0x13,0x1A,0x1B,0x08,0x19,0x1D,0x1C,0x0E,0x1F};
static const uint8_t SM_LUT[32] = {
    0x1F,0x1D,0x1B,0x1A,0x17,0x11,0x15,0x10,0x0F,0x0C,0x03,0x12,0x0B,0x0A,0x01,0x13,
    0x1E,0x0D,0x18,0x08,0x06,0x09,0x05,0x19,0x16,0x04,0x14,0x1C,0x02,0x0E,0x07,0x00};

/* Independent LUT-based reference permutation (no ANF code shared). */
static void reference_permutation(u64 st[25], const uint8_t lut[32]) {
    static const unsigned rho[25] = {
         0, 1,62,28,27, 36,44, 6,55,20, 3,10,43,25,39,
        41,45,15,21, 8, 18, 2,61,56,14 };
    for (unsigned round = 0; round < 24; ++round) {
        u64 c[5], b[25], next[25] = {0};
        for (unsigned x=0; x<5; ++x) c[x] = st[x]^st[x+5]^st[x+10]^st[x+15]^st[x+20];
        for (unsigned y=0; y<5; ++y) for (unsigned x=0; x<5; ++x)
            st[x+5*y] ^= c[(x+4)%5] ^ rotl64(c[(x+1)%5], 1);
        for (unsigned y=0; y<5; ++y) for (unsigned x=0; x<5; ++x)
            b[y+5*((2*x+3*y)%5)] = rotl64(st[x+5*y], rho[x+5*y]);
        for (unsigned y=0; y<5; ++y) for (unsigned z=0; z<64; ++z) {
            unsigned v = 0, w;
            for (unsigned x=0; x<5; ++x) v |= (unsigned)((b[x+5*y] >> z) & 1u) << x;
            w = lut[v];
            for (unsigned x=0; x<5; ++x) next[x+5*y] |= (u64)((w>>x)&1u) << z;
        }
        memcpy(st, next, sizeof(next));
        st[0] ^= RC[round];
    }
}

static u64 splitmix64(u64 *s) {
    u64 z = (*s += UINT64_C(0x9e3779b97f4a7c15));
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}
static void init_state(u64 st[25], u64 seed) { for (unsigned i=0; i<25; ++i) st[i] = splitmix64(&seed); }

static FORCE_INLINE u64 load64_le(const uint8_t *p) {
    u64 x = 0; for (unsigned i=0; i<8; ++i) x |= (u64)p[i] << (8*i); return x;
}
static NOINLINE void sha3_hash(const uint8_t *message, size_t length, size_t rate,
                               size_t outlen, perm_fn permute, uint8_t out[64]) {
    u64 st[25] = {0};
    const size_t lanes = rate / 8;
    while (length >= rate) {
        for (size_t lane=0; lane<lanes; ++lane) st[lane] ^= load64_le(message + 8*lane);
        permute(st); message += rate; length -= rate;
    }
    uint8_t last[168] = {0};
    memcpy(last, message, length);
    last[length] ^= 0x06; last[rate - 1] ^= 0x80;
    for (size_t lane=0; lane<lanes; ++lane) st[lane] ^= load64_le(last + 8*lane);
    permute(st);
    for (size_t i=0; i<outlen; ++i) out[i] = (uint8_t)(st[i/8] >> (8*(i%8)));
}
static int hex_eq(const uint8_t *d, const char *hex, size_t n) {
    static const char dg[] = "0123456789abcdef";
    for (size_t i=0; i<n; ++i) if (dg[d[i]>>4] != hex[2*i] || dg[d[i]&15] != hex[2*i+1]) return 0;
    return 1;
}

static int self_test(void) {
    uint8_t dg[64];
    sha3_hash((const uint8_t *)"", 0, 136, 32, keccak_f_original, dg);
    if (!hex_eq(dg, "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a", 32)) { puts("FAIL SHA3-256('')"); return 0; }
    sha3_hash((const uint8_t *)"abc", 3, 136, 32, keccak_f_original, dg);
    if (!hex_eq(dg, "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532", 32)) { puts("FAIL SHA3-256('abc')"); return 0; }
    sha3_hash((const uint8_t *)"", 0, 72, 64, keccak_f_original, dg);
    if (!hex_eq(dg, "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a615b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26", 64)) { puts("FAIL SHA3-512('')"); return 0; }
    for (int v=0; v<NVAR; ++v) {
        const uint8_t *lut = v ? SM_LUT : CHI_LUT;
        for (unsigned sample=0; sample<4; ++sample) {
            u64 fast[25], ref[25];
            if (sample == 0) memset(fast, 0, sizeof(fast));
            else if (sample == 1) memset(fast, 0xff, sizeof(fast));
            else init_state(fast, UINT64_C(0x4b656363616b2026) + sample);
            memcpy(ref, fast, sizeof(ref));
            PERM_VARIANTS[v](fast); reference_permutation(ref, lut);
            if (memcmp(fast, ref, sizeof(ref))) { printf("FAIL: %s != LUT reference\n", VAR_NAME[v]); return 0; }
        }
    }
    u64 z[25] = {0};
    keccak_f_sm_opt(z);
    printf("[self-test] SHA3 vectors OK; 3 variants match LUT-based reference (Bang 2.4, 2.14)\n");
    printf("[KAT] S_m-permutation(0^1600), lane 0..1 = %016" PRIx64 " %016" PRIx64 "\n", z[0], z[1]);
    return 1;
}
#ifdef _WIN32
static DWORD_PTR old_affinity = 0;
static int pin_thread(void) {
    DWORD_PTR process_mask, system_mask;
    if (!GetProcessAffinityMask(GetCurrentProcess(), &process_mask, &system_mask)
        || process_mask == 0) return 0;
    DWORD_PTR cpu = process_mask & (~process_mask + (DWORD_PTR)1);
    old_affinity = SetThreadAffinityMask(GetCurrentThread(), cpu);
    return old_affinity != 0;
}
static void restore_affinity(void) {
    if (old_affinity) SetThreadAffinityMask(GetCurrentThread(), old_affinity);
}
static int counter_read(u64 *ticks, unsigned *cpu) {
    ULONG64 t;
    (void)cpu;
    if (!QueryThreadCycleTime(GetCurrentThread(), &t)) return 0;
    *ticks = (u64)t;
    return 1;
}
static const char *counter_unit(void) { return "CPU cycles/permutation (C/p)"; }
#else
static cpu_set_t old_affinity;
static int restore_affinity_needed = 0;
static int pin_thread(void) {
    cpu_set_t available, one;
    if (sched_getaffinity(0, sizeof(available), &available) != 0) return 0;
    for (int i=0; i<CPU_SETSIZE; ++i) {
        if (CPU_ISSET(i, &available)) {
            CPU_ZERO(&one);
            CPU_SET(i, &one);
            if (sched_setaffinity(0, sizeof(one), &one) != 0) return 0;
            old_affinity = available;
            restore_affinity_needed = 1;
            return 1;
        }
    }
    return 0;
}
static void restore_affinity(void) {
    if (restore_affinity_needed)
        sched_setaffinity(0, sizeof(old_affinity), &old_affinity);
}
static int counter_read(u64 *ticks, unsigned *cpu) {
    _mm_lfence();
    *ticks = __rdtscp(cpu);
    _mm_lfence();
    return 1;
}
static const char *counter_unit(void) { return "TSC reference ticks/permutation (TSC/p)"; }
#endif


static NOINLINE int measure_perm(perm_fn fn, u64 seed, u64 count, double *cost) {
    u64 st[25], start, end, checksum = 0; unsigned c0 = 0, c1 = 0;
    init_state(st, seed);
    if (!counter_read(&start, &c0)) return 0;
    for (u64 i=0; i<count; ++i) fn(st);
    if (!counter_read(&end, &c1)) return 0;
#ifndef _WIN32
    if (c0 != c1) return 0;
#endif
    if (end <= start) return 0;
    for (unsigned i=0; i<25; ++i) checksum ^= rotl64(st[i], i);
    benchmark_sink ^= checksum;
    *cost = (double)(end-start) / (double)count;
    return 1;
}
static NOINLINE int measure_hash(perm_fn fn, uint8_t *msg, size_t len, size_t rate, size_t outlen,
                                 u64 seed, u64 reps, double *cost) {
    u64 start, end, checksum = 0; unsigned c0 = 0, c1 = 0; uint8_t dg[64];
    if (!counter_read(&start, &c0)) return 0;
    for (u64 i=0; i<reps; ++i) {
        msg[0] = (uint8_t)(seed + i);
        sha3_hash(msg, len, rate, outlen, fn, dg);
        checksum ^= (u64)dg[(size_t)(i % outlen)] << (8*(i % 8));
    }
    if (!counter_read(&end, &c1)) return 0;
#ifndef _WIN32
    if (c0 != c1) return 0;
#endif
    if (end <= start) return 0;
    benchmark_sink ^= checksum;
    *cost = (double)(end-start) / (double)reps;
    return 1;
}
static int dcmp(const void *a, const void *b) { double x=*(const double*)a, y=*(const double*)b; return (x>y)-(x<y); }
static int parse_u64(const char *s, u64 lo, u64 hi, u64 *v) {
    char *e; unsigned long long p;
    if (!s[0] || s[0]=='-') return 0;
    errno = 0; p = strtoull(s, &e, 10);
    if (errno || *e || p < lo || p > hi) return 0;
    *v = (u64)p;
    return 1;
}
#if defined(__x86_64__) || defined(_M_X64) || defined(__i386__) || defined(_M_IX86)
#if defined(_MSC_VER)
#include <intrin.h>
static void cpu_brand(char out[49]) { int r[4]; memset(out,0,49); __cpuid(r,0x80000000);
    if ((unsigned)r[0] < 0x80000004u) { strcpy(out,"unknown"); return; }
    for (int i=0;i<3;++i){ __cpuid(r,0x80000002+i); memcpy(out+16*i,r,16);} }
#else
#include <cpuid.h>
static void cpu_brand(char out[49]) { unsigned r[4]; memset(out,0,49);
    if (__get_cpuid_max(0x80000000u,0) < 0x80000004u) { strcpy(out,"unknown"); return; }
    for (unsigned i=0;i<3;++i){ __get_cpuid(0x80000002u+i,&r[0],&r[1],&r[2],&r[3]); memcpy(out+16*i,r,16);} }
#endif
#else
static void cpu_brand(char out[49]) { strcpy(out, "unknown"); }
#endif

/* summarize: median of cost per variant, and median/min/max of per-trial ratio vs [0] */
static void summarize(const char *title, double s[NVAR][51], unsigned trials, double unit_div, const char *unit) {
    double tmp[51], ratio[51];
    printf("%s\n", title);
    printf("  %-24s %14s %12s %12s %12s\n", "Bien the", unit, "+% (trung vi)", "+% min", "+% max");
    for (int v=0; v<NVAR; ++v) {
        memcpy(tmp, s[v], trials*sizeof(double)); qsort(tmp, trials, sizeof(double), dcmp);
        double med = tmp[trials/2] / unit_div;
        if (v == 0) { printf("  %-24s %14.3f %12s %12s %12s\n", VAR_NAME[v], med, "-", "-", "-"); continue; }
        for (unsigned t=0; t<trials; ++t) ratio[t] = (s[v][t]/s[0][t] - 1.0) * 100.0;
        qsort(ratio, trials, sizeof(double), dcmp);
        printf("  %-24s %14.3f %11.2f%% %11.2f%% %11.2f%%\n", VAR_NAME[v], med, ratio[trials/2], ratio[0], ratio[trials-1]);
    }
}

int main(int argc, char **argv) {
    u64 count = 100000, ptr = 11, psize = 1048576, hashes = 8;
    if (argc > 5 || (argc > 1 && !parse_u64(argv[1], 1000, 100000000, &count)) ||
        (argc > 2 && !parse_u64(argv[2], 3, 51, &ptr)) ||
        (argc > 3 && !parse_u64(argv[3], 1, 16777216, &psize)) ||
        (argc > 4 && !parse_u64(argv[4], 1, 1000000, &hashes)) || (ptr % 2) == 0) {
        fprintf(stderr, "Usage: %s [perms_per_trial] [odd_trials 3..51] [message_bytes] [hashes_per_trial]\n", argv[0]);
        return 2;
    }
    char brand[49]; cpu_brand(brand);
    printf("[env] CPU: %s\n", brand);
#if defined(__VERSION__)
    printf("[env] compiler: %s\n", __VERSION__);
#elif defined(_MSC_VER)
    printf("[env] compiler: MSVC %d\n", _MSC_VER);
#endif
    if (!self_test()) return 1;
    int pinned = pin_thread();
    unsigned trials = (unsigned)ptr;
    static double perm[NVAR][51], hash[2][NVAR][51];
    u64 w[25]; init_state(w, UINT64_C(0x20261010));
    for (int v=0; v<NVAR; ++v) for (unsigned i=0; i<3000; ++i) PERM_VARIANTS[v](w);
    benchmark_sink ^= w[0];
    printf("[counter] %s; affinity %s; %" PRIu64 " permutations/trial; %u trials; rotating order\n",
           counter_unit(), pinned ? "pinned" : "not set", count, trials);
    for (unsigned t=0; t<trials; ++t) {
        u64 seed = UINT64_C(0x9a42f10d00d5b0a1) ^ (u64)t;
        for (int k=0; k<NVAR; ++k) {
            int v = (int)((t + (unsigned)k) % NVAR);
            if (!measure_perm(PERM_VARIANTS[v], seed, count, &perm[v][t])) {
                fprintf(stderr, "Counter failed or CPU migration detected; run again.\n"); restore_affinity(); return 1; }
        }
        printf("  trial %2u: %10.2f %10.2f %10.2f\n", t+1, perm[0][t], perm[1][t], perm[2][t]);
    }
    summarize("[ket qua] Hoan vi Keccak-f[1600] 24 vong (don vi/phep hoan vi)", perm, trials, 1.0, "trung vi");

    size_t msize = (size_t)psize;
    uint8_t *msg = (uint8_t *)malloc(msize);
    if (!msg) { fprintf(stderr, "Out of memory\n"); restore_affinity(); return 1; }
    u64 ms = UINT64_C(0x534841332d62656e);
    for (size_t i=0; i<msize; ++i) msg[i] = (uint8_t)splitmix64(&ms);
    const size_t rates[2] = {136, 72}, outl[2] = {32, 64};
    for (unsigned t=0; t<trials; ++t)
        for (unsigned m=0; m<2; ++m)
            for (int k=0; k<NVAR; ++k) {
                int v = (int)((t + (unsigned)k) % NVAR);
                u64 seed = UINT64_C(0x9a42f10d00d5b0a1) ^ (u64)t;
                if (!measure_hash(PERM_VARIANTS[v], msg, msize, rates[m], outl[m], seed, hashes, &hash[m][v][t])) {
                    fprintf(stderr, "Counter failed or CPU migration detected; run again.\n");
                    free(msg); restore_affinity(); return 1; }
            }
    char title[160];
    snprintf(title, sizeof title, "[ket qua] Bam SHA3-256 (r=1088), thong diep %zu byte (don vi/byte)", msize);
    summarize(title, hash[0], trials, (double)msize, "trung vi");
    snprintf(title, sizeof title, "[ket qua] Bam SHA3-512 (r=576), thong diep %zu byte (don vi/byte)", msize);
    summarize(title, hash[1], trials, (double)msize, "trung vi");
    printf("Checksum = %016" PRIx64 "\n", (u64)benchmark_sink);
    free(msg); restore_affinity();
    return 0;
}

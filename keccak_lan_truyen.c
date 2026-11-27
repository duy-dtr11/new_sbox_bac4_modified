/*
 * keccak_lan_truyen.c - Muc 3.3: su phu thuoc bit, hieu ung thac do va tieu chuan SAC
 * cua Keccak-p[1600, r] (r vong cuoi, chi so vong 24-r..23), hai cau hinh chi khac lop phi tuyen:
 *   chi : lop chi goc (FIPS 202)        S_m : lop S_m (2.50) / Thuat toan 2.1
 * Voi M trang thai ngau nhien x va moi bit i = 0..1599 (lane i/64, vi tri z = i % 64), tinh
 *   Delta_r(x,i) = F_r(x) xor F_r(x xor e_i)       (1.34)
 *   H_r = wt(Delta_r), A_r = H_r/1600              (1.35), (1.36)
 *   p_ij(r) = ty le mau co bit ra j doi            (1.39)
 *   N_j(r)  = so i co p_ij > 0 (can duoi cua (1.41))
 * Build: gcc -O3 -std=c11 -Wall -Wextra keccak_lan_truyen.c -o keccak_lan_truyen -lm
 * Chay : keccak_lan_truyen [M = 1000] [so vong thac do = 8] [so vong SAC = 4] [seed = 2026]
 */
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(_MSC_VER)
#include <intrin.h>
#define FORCE_INLINE __forceinline
static FORCE_INLINE int ctz64(uint64_t x) { unsigned long z; _BitScanForward64(&z, x); return (int)z; }
#else
#define FORCE_INLINE inline __attribute__((always_inline))
static FORCE_INLINE int ctz64(uint64_t x) { return __builtin_ctzll(x); }
#endif
typedef uint64_t u64;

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

#define SM_LANE(u0,u1,u2,u3,u4) \
    ((u0 & ((u1 | u3) ^ u4 ^ ((u1 & u2) & u3))) ^ ((~u4) | (u1 & u2)))

/* vong co chi so r: theta, rho, pi, lop phi tuyen (chi hoac S_m), iota */
static void mot_vong(u64 st[25], int r, int sm) {
    theta_rho_pi(st);
    for (int j = 0; j < 25; j += 5) {
        u64 a0 = st[j], a1 = st[j+1], a2 = st[j+2], a3 = st[j+3], a4 = st[j+4];
        if (sm) {
            st[j]   = SM_LANE(a0, a1, a2, a3, a4); st[j+1] = SM_LANE(a1, a2, a3, a4, a0);
            st[j+2] = SM_LANE(a2, a3, a4, a0, a1); st[j+3] = SM_LANE(a3, a4, a0, a1, a2);
            st[j+4] = SM_LANE(a4, a0, a1, a2, a3);
        } else {
            st[j]   = a0 ^ ((~a1) & a2); st[j+1] = a1 ^ ((~a2) & a3);
            st[j+2] = a2 ^ ((~a3) & a4); st[j+3] = a3 ^ ((~a4) & a0);
            st[j+4] = a4 ^ ((~a0) & a1);
        }
    }
    st[0] ^= RC[r];
}

static u64 splitmix64(u64 *s) {
    u64 z = (*s += UINT64_C(0x9e3779b97f4a7c15));
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}
static int popc(u64 x) { int c = 0; while (x) { x &= x - 1; ++c; } return c; }

static double pmf_nhi_thuc(int M, int K) {          /* P[K], K ~ Bin(M, 1/2) */
    return exp(lgamma(M + 1.0) - lgamma(K + 1.0) - lgamma(M - K + 1.0) - M * log(2.0));
}
/* xac suat |p - 1/2| > k*sigma, sigma = 0.5/sqrt(M), khi moi p = 1/2 */
static double ty_le_vuot(int M, double k) {
    double s = 0, lim = k * sqrt((double)M) / 2.0;
    for (int K = 0; K <= M; ++K) if (fabs(K - M / 2.0) > lim) s += pmf_nhi_thuc(M, K);
    return s;
}
/* ky vong |p - 1/2| khi moi p = 1/2 */
static double ky_vong_lech(int M) {
    double s = 0;
    for (int K = 0; K <= M; ++K) s += pmf_nhi_thuc(M, K) * fabs(K - M / 2.0) / M;
    return s;
}

/* 24 vong tren trang thai 0 phai ra dung KAT (lane 0 cua chi; lane 0, 1 cua S_m) */
static int tu_kiem_tra(void) {
    u64 a[25] = {0}, b[25] = {0};
    for (int r = 0; r < 24; ++r) { mot_vong(a, r, 0); mot_vong(b, r, 1); }
    return a[0] == UINT64_C(0xf1258f7940e1dde7) && b[0] == UINT64_C(0x3529ffa4be16b1f1)
        && b[1] == UINT64_C(0x99da84b385c8360f);
}

int main(int argc, char **argv) {
    int M = argc > 1 ? atoi(argv[1]) : 1000, RA = argc > 2 ? atoi(argv[2]) : 8;
    int RS = argc > 3 ? atoi(argv[3]) : 4;
    u64 seed0 = argc > 4 ? strtoull(argv[4], 0, 10) : 2026;
    if (M < 10 || M > 65535 || RA < 1 || RA > 24 || RS < 0 || RS > RA) {
        fprintf(stderr, "tham so: M trong [10, 65535], 1 <= so vong thac do <= 24, 0 <= so vong SAC <= so vong thac do\n");
        return 2;
    }
    if (!tu_kiem_tra()) { fprintf(stderr, "tu kiem tra KHONG DAT\n"); return 1; }
    printf("Tu kiem tra: DAT. M = %d trang thai ngau nhien (seed %" PRIu64 "), moi trang thai dao lan luot 1600 bit"
           " -> %d phep thu moi r.\n", M, seed0, M * 1600);

    const double sig = 0.5 / sqrt((double)M), q3 = ty_le_vuot(M, 3.0), lech0 = ky_vong_lech(M);
    static const char *TEN[2] = {"chi", "S_m"};
    uint16_t *cnt = RS ? calloc((size_t)RS * 1600 * 1600, sizeof(uint16_t)) : NULL;
    if (RS && !cnt) { fprintf(stderr, "khong du bo nho\n"); return 1; }

    for (int cf = 0; cf < 2; ++cf) {
        double sH[25] = {0}, sH2[25] = {0}; int mn[25], mx[25];
        for (int r = 0; r <= RA; ++r) { mn[r] = 1601; mx[r] = -1; }
        if (RS) memset(cnt, 0, (size_t)RS * 1600 * 1600 * sizeof(uint16_t));
        u64 seed = seed0;
        for (int t = 0; t < M; ++t) {
            u64 x[25];
            for (int l = 0; l < 25; ++l) x[l] = splitmix64(&seed);
            for (int r = 1; r <= RA; ++r) {                 /* Keccak-p[1600, r]: vong 24-r .. 23 */
                u64 base[25]; memcpy(base, x, sizeof x);
                for (int k = 24 - r; k < 24; ++k) mot_vong(base, k, cf);
                for (int i = 0; i < 1600; ++i) {
                    u64 y[25]; memcpy(y, x, sizeof y); y[i >> 6] ^= (u64)1 << (i & 63);
                    for (int k = 24 - r; k < 24; ++k) mot_vong(y, k, cf);
                    int H = 0;
                    for (int l = 0; l < 25; ++l) {
                        u64 d = y[l] ^ base[l]; H += popc(d);
                        if (r <= RS) {
                            uint16_t *c = cnt + ((size_t)(r - 1) * 1600 + i) * 1600 + l * 64;
                            while (d) { c[ctz64(d)]++; d &= d - 1; }
                        }
                    }
                    sH[r] += H; sH2[r] += (double)H * H;
                    if (H < mn[r]) mn[r] = H;
                    if (H > mx[r]) mx[r] = H;
                }
            }
        }

        printf("\n===== %s =====\n", TEN[cf]);
        long full[25] = {0}, z0[25] = {0}, z1[25] = {0}, over[25] = {0};
        double sdev[25] = {0}, mdev[25] = {0}; int nmin[25], nmax[25];
        for (int r = 1; r <= RS; ++r) {
            nmin[r] = 1601; nmax[r] = -1;
            for (int j = 0; j < 1600; ++j) {
                int nj = 0;
                for (int i = 0; i < 1600; ++i) {
                    int c = cnt[((size_t)(r - 1) * 1600 + i) * 1600 + j];
                    double dv = fabs((double)c / M - 0.5);
                    if (c) ++nj; else ++z0[r];
                    if (c == M) ++z1[r];
                    sdev[r] += dv;
                    if (dv > mdev[r]) mdev[r] = dv;
                    if (dv > 3 * sig) ++over[r];
                }
                if (nj == 1600) ++full[r];
                if (nj < nmin[r]) nmin[r] = nj;
                if (nj > nmax[r]) nmax[r] = nj;
            }
        }
        if (RS) {
            printf("[1] Phu thuoc bit: can duoi N_j(r) = so bit vao i co p_ij > 0, tren 1600 bit ra j\n");
            printf("  %3s | %7s | %7s | %13s\n", "r", "N_j min", "N_j max", "so j co N=1600");
            puts("  ----+---------+---------+---------------");
            for (int r = 1; r <= RS; ++r)
                printf("  %3d | %7d | %7d | %14ld\n", r, nmin[r], nmax[r], full[r]);
            printf("\n");
        }
        printf("[2] Thac do: A_r = H_r / 1600, H_r = so bit ra doi khi dao 1 bit vao\n");
        printf("  %3s | %8s | %7s | %6s | %5s | %5s\n", "r", "A tb", "H tb", "sd H", "H min", "H max");
        puts("  ----+----------+---------+--------+-------+------");
        const double T = (double)M * 1600;
        for (int r = 1; r <= RA; ++r) {
            double m = sH[r] / T, sd = sqrt(sH2[r] / T - m * m);
            printf("  %3d | %8.6f | %7.2f | %6.2f | %5d | %5d\n", r, m / 1600, m, sd, mn[r], mx[r]);
        }
        printf("  Chuan neu bit ra doi ngau nhien: A = 0.5, sd H = %.1f\n", sqrt(1600.0) / 2);
        if (RS) {
            printf("\n[3] SAC: p_ij = ty le mau ma bit ra j doi khi dao bit vao i (2560000 cap (i, j))\n");
            printf("  %3s | %9s | %9s | %9s | %10s | %13s\n", "r", "cap p=0", "cap p=1", "tb|p-1/2|", "max|p-1/2|", "ty le >3sigma");
            puts("  ----+-----------+-----------+-----------+------------+--------------");
            for (int r = 1; r <= RS; ++r)
                printf("  %3d | %9ld | %9ld | %9.5f | %10.5f | %12.4f%%\n", r, z0[r], z1[r],
                       sdev[r] / 2560000.0, mdev[r], 100.0 * over[r] / 2560000.0);
            printf("  Chuan neu moi p = 1/2: tb|p-1/2| = %.5f, ty le >3sigma = %.4f%%\n", lech0, 100 * q3);
        }
    }
    free(cnt);
    return 0;
}
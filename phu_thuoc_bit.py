"""
phu_thuoc_bit.py - Muc 3.3.1: su phu thuoc bit cua Keccak-p[1600, r] voi lop phi tuyen chi va S_m.
Tinh N_j(1) chinh xac, can tren cau truc cua N_j(r) va ky vong cua H_1.
Bit i cua trang thai: lane i // 64 (chi so x + 5y), vi tri z = i % 64.
Hang 5 bit: X = sum(x_k * 2^k), x_k = D[k, y, z].
Chay: python3 phu_thuoc_bit.py [so vong can tren = 4]
"""
import sys

# ---- S-hop: sinh tu ANF, doi chieu voi Bang 2.14 ----
def tu_anf(terms):
    out = []
    for X in range(32):
        x = [(X >> k) & 1 for k in range(5)]
        Y = 0
        for i in range(5):
            v = 0
            for t in terms:
                m = 1
                for k in t: m &= x[(k + i) % 5]
                v ^= m
            Y |= v << i
        out.append(Y)
    return out

SBOX = {
    "chi": tu_anf([(0,), (2,), (1, 2)]),                                              # (2.19)
    "S_m": tu_anf([(), (4,), (0, 1), (0, 3), (0, 4), (0, 1, 3), (1, 2, 4), (0, 1, 2, 3)]),  # (2.41)
}
BANG_2_14 = [0x1F,0x1D,0x1B,0x1A,0x17,0x11,0x15,0x10,0x0F,0x0C,0x03,0x12,0x0B,0x0A,0x01,0x13,
             0x1E,0x0D,0x18,0x08,0x06,0x09,0x05,0x19,0x16,0x04,0x14,0x1C,0x02,0x0E,0x07,0x00]
assert SBOX["S_m"] == BANG_2_14, "ANF (2.41) khong sinh dung Bang 2.14"

# ---- Ham vong theo FIPS 202 ----
M64 = (1 << 64) - 1
ROT = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]  # ROT[x][y]
RC = [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B,
      0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088,
      0x0000000080008009, 0x000000008000000A, 0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
      0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
      0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
rotl = lambda v, n: ((v << n) | (v >> (64 - n))) & M64 if n else v

def lop_L(A):                            # pi o rho o theta, A[x + 5y]
    C = [A[x] ^ A[x + 5] ^ A[x + 10] ^ A[x + 15] ^ A[x + 20] for x in range(5)]
    D = [C[(x - 1) % 5] ^ rotl(C[(x + 1) % 5], 1) for x in range(5)]
    T = [A[i] ^ D[i % 5] for i in range(25)]
    B = [0] * 25
    for x in range(5):
        for y in range(5):
            B[y + 5 * ((2 * x + 3 * y) % 5)] = rotl(T[x + 5 * y], ROT[x][y])
    return B

def lop_phi_tuyen(B, tab):
    E = [0] * 25
    for y in range(5):
        for z in range(64):
            Y = tab[sum(((B[k + 5 * y] >> z) & 1) << k for k in range(5))]
            for k in range(5): E[k + 5 * y] |= ((Y >> k) & 1) << z
    return E

def vong(A, ir, tab):
    E = lop_phi_tuyen(lop_L(A), tab)
    E[0] ^= RC[ir]
    return E

# ---- Tu kiem tra: 24 vong tren trang thai 0 phai cho dung KAT ----
KAT = {"chi": (0xF1258F7940E1DDE7, None), "S_m": (0x3529FFA4BE16B1F1, 0x99DA84B385C8360F)}
print("Tu kiem tra (24 vong tren trang thai 0):")
for ten, tab in SBOX.items():
    A = [0] * 25
    for ir in range(24): A = vong(A, ir, tab)
    ok = A[0] == KAT[ten][0] and KAT[ten][1] in (None, A[1])
    print(f"  {ten}: lane 0 = {A[0]:016x} -> {'DAT' if ok else 'KHONG DAT'}")
    assert ok

# ---- Anh cua tung bit vao qua L: anh[i] = [((y, z), Delta_hang)], pre[p] = cac bit vao i ma L(e_i) co bit p ----
anh = []
pre = [[] for _ in range(1600)]
for i in range(1600):
    e = [0] * 25; e[i >> 6] = 1 << (i & 63)
    B = lop_L(e); hang = {}
    for l in range(25):
        v = B[l]
        while v:
            z = (v & -v).bit_length() - 1; v &= v - 1
            hang[(l // 5, z)] = hang.get((l // 5, z), 0) | (1 << (l % 5))
            pre[64 * l + z].append(i)
    anh.append(list(hang.items()))
assert all(len(a) == 11 and all(d & (d - 1) == 0 for _, d in a) for a in anh)
print("Moi bit vao lam doi 11 bit tren 11 hang khac nhau (moi hang 1 bit) truoc lop phi tuyen")

# ---- Phan tich theo tung S-hop ----
def bien_thuc_su(tab):
    # NZ[d][x]: dao ham ham toa do y_x theo huong d khac 0 tai it nhat mot dau vao (3.2)
    NZ = [[any(((tab[X] ^ tab[X ^ d]) >> x) & 1 for X in range(32)) for x in range(5)] for d in range(32)]
    return NZ, [[k for k in range(5) if NZ[1 << k][x]] for x in range(5)]

def mot_vong(NZ):
    dep = [0] * 1600                     # dep[j]: tap bit vao ma bit ra j phu thuoc (bitmask)
    anh_huong = []
    for i in range(1600):
        c = 0
        for (y, z), d in anh[i]:
            for x in range(5):
                if NZ[d][x]:
                    dep[64 * (x + 5 * y) + z] |= 1 << i; c += 1
        anh_huong.append(c)
    return [bin(s).count("1") for s in dep], anh_huong

def can_tren(bien, R):
    # Hop tap phu thuoc qua tung vong; ket qua la can tren cua N_j(r) (3.3)
    cur = [1 << j for j in range(1600)]
    out = []
    for _ in range(R):
        nxt = [0] * 1600
        for y in range(5):
            for z in range(64):
                hang = []
                for k in range(5):
                    s = 0
                    for q in pre[64 * (k + 5 * y) + z]: s |= cur[q]
                    hang.append(s)
                for x in range(5):
                    s = 0
                    for k in bien[x]: s |= hang[k]
                    nxt[64 * (x + 5 * y) + z] = s
        cur = nxt
        cnt = [bin(s).count("1") for s in cur]
        out.append((min(cnt), max(cnt), sum(c == 1600 for c in cnt)))
    return out

def ky_vong_H1(tab):
    # E[wt(S(X) ^ S(X ^ Delta))] cong tren cac hang bi tac dong, X deu
    gia_tri = {round(sum(sum(bin(tab[X] ^ tab[X ^ d]).count("1") for X in range(32)) / 32 for _, d in a), 9)
               for a in anh}
    assert len(gia_tri) == 1
    return gia_tri.pop()

def khoang(v):
    return str(min(v)) if min(v) == max(v) else f"{min(v)}..{max(v)}"

R = int(sys.argv[1]) if len(sys.argv) > 1 else 4
for ten, tab in SBOX.items():
    NZ, bien = bien_thuc_su(tab)
    Nj, ah = mot_vong(NZ)
    print(f"\n== {ten} ==")
    print(f"So bien thuc su trong moi ham toa do: {khoang([len(b) for b in bien])}")
    print(f"N_j(1) = {khoang(Nj)}; so bit ra chiu anh huong cua moi bit vao = {khoang(ah)}; "
          f"so cap (i, j) phu thuoc = {sum(Nj)} ({sum(Nj) / 1600 ** 2:.4%})")
    print("Can tren cua N_j(r):  r | nho nhat | lon nhat | so bit ra co can tren = 1600")
    for r, (a, b, c) in enumerate(can_tren(bien, R), 1):
        print(f"                      {r} | {a:8d} | {b:8d} | {c:8d}")
    print(f"Ky vong cua H_1 (x deu) = {ky_vong_H1(tab)}")
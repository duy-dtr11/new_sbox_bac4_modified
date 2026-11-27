"""
phu_thuoc_bit_r_vong.py - Mục 3.3.1: sự phụ thuộc bit của Keccak-p[1600, r] với lớp phi tuyến χ và Sₘ.
Phương pháp truyền tập: mỗi bit trạng thái mang tập các bit vào mà nó phụ thuộc; θ, ρπ và lớp phi tuyến
hợp các tập lại, ι bỏ qua (chỉ XOR hằng số). r = 1 cho N_j(1) chính xác; r ≥ 2 chỉ cho cận trên của N_j(r).
Bit (x, y, z) có chỉ số (5x + y)·64 + z.
Chạy: python3 phu_thuoc_bit_r_vong.py [số vòng tối đa = 4]
"""
import sys

W = 64

SBOX_ORIG = [                      # χ, Bảng 2.4
    0x00,0x09,0x12,0x0b,0x05,0x0c,0x16,0x0f,0x0a,0x03,0x18,0x01,0x0d,0x04,0x1e,0x07,
    0x14,0x15,0x06,0x17,0x11,0x10,0x02,0x13,0x1a,0x1b,0x08,0x19,0x1d,0x1c,0x0e,0x1f
]
SBOX4 = [                          # Sₘ, Bảng 2.14
    0x1f,0x1d,0x1b,0x1a,0x17,0x11,0x15,0x10,0x0f,0x0c,0x03,0x12,0x0b,0x0a,0x01,0x13,
    0x1e,0x0d,0x18,0x08,0x06,0x09,0x05,0x19,0x16,0x04,0x14,0x1c,0x02,0x0e,0x07,0x00
]
RO = [[0,36,3,41,18],[1,44,10,45,2],[62,6,43,15,61],[28,55,25,21,56],[27,20,39,8,14]]   # RO[x][y], Bảng 2.3

def chi_tu_cong_thuc(X):
    x = [(X >> k) & 1 for k in range(5)]
    return sum((x[i] ^ ((x[(i + 1) % 5] ^ 1) & x[(i + 2) % 5])) << i for i in range(5))
assert SBOX_ORIG == [chi_tu_cong_thuc(X) for X in range(32)], "SBOX_ORIG khác χ theo (2.19)"
assert sorted(SBOX_ORIG) == list(range(32)) and sorted(SBOX4) == list(range(32)), "bảng tra không song ánh"

def sbox_dep(sbox):
    # dep[ob]: các bit vào mà bit ra ob thực sự phụ thuộc (đạo hàm theo e_ib khác 0)
    return [{ib for ib in range(5) if any(((sbox[x] ^ sbox[x ^ (1 << ib)]) >> ob) & 1 for x in range(32))}
            for ob in range(5)]

def theta(s):
    C = {(x, z): frozenset().union(*(s[x, y, z] for y in range(5))) for x in range(5) for z in range(W)}
    return {(x, y, z): s[x, y, z] | C[(x - 1) % 5, z] | C[(x + 1) % 5, (z - 1) % W]
            for x in range(5) for y in range(5) for z in range(W)}

def rho_pi(s):
    return {(y, (2 * x + 3 * y) % 5, z): s[x, y, (z - RO[x][y]) % W]
            for x in range(5) for y in range(5) for z in range(W)}

def phi_tuyen(s, sd):
    return {(ob, y, z): frozenset().union(*(s[ib, y, z] for ib in sd[ob]))
            for y in range(5) for z in range(W) for ob in range(5)}

R = int(sys.argv[1]) if len(sys.argv) > 1 else 4
for ten, sbox in (("χ", SBOX_ORIG), ("Sₘ", SBOX4)):
    sd = sbox_dep(sbox)
    print(f"\n== {ten} ==  số biến mỗi hàm tọa độ: {sorted({len(d) for d in sd})}")
    print("  r | nhỏ nhất | lớn nhất | số bit ra = 1600 | loại")
    s = {(x, y, z): frozenset([(5 * x + y) * W + z]) for x in range(5) for y in range(5) for z in range(W)}
    for r in range(1, R + 1):
        t = theta(s)
        if r == 1: assert {len(v) for v in t.values()} == {11}
        s = phi_tuyen(rho_pi(t), sd)
        n = [len(v) for v in s.values()]
        print(f"  {r} | {min(n):8d} | {max(n):8d} | {sum(c == 1600 for c in n):16d} | "
              f"{'chính xác' if r == 1 else 'cận trên'}")
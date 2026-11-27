"""Pure-Python model of Keccak-f[b] (theta, rho, pi, S-box, iota) with a
pluggable 5-bit row S-box, following the KeccakTools conventions.
Used (1) to cross-check KeccakTools and (2) as the reference for the linear
layer used by trailsearch.py."""
RHO = [[0]*5 for _ in range(5)]
x, y = 1, 0
for t in range(24):
    RHO[x][y] = ((t+1)*(t+2)//2)
    x, y = y, (2*x+3*y) % 5

def rc_bit(t):
    if t % 255 == 0: return 1
    R = 1
    for _ in range(t % 255):
        R <<= 1
        if R & 0x100: R ^= 0x171
    return R & 1

def round_constant(i, ell):
    rc = 0
    for j in range(ell+1):
        if rc_bit(j + 7*i): rc |= 1 << ((1 << j) - 1)
    return rc

CHI = [sum(((v>>i)&1 ^ ((((v>>((i+1)%5))&1)^1) & ((v>>((i+2)%5))&1))) << i for i in range(5)) for v in range(32)]

def S_new(v):
    x = [(v>>i)&1 for i in range(5)]; y = 0
    for i in range(5):
        a = lambda k: x[(i+k) % 5]
        b = 1^a(0)^a(1)^(a(0)&a(1))^(a(0)&a(2))^(a(2)&a(4))^(a(0)&a(2)&a(4))^(a(0)&a(3)&a(4))
        y |= b << i
    return y
NEW = [S_new(v) for v in range(32)]   # S-hộp bậc 3 của cấu hình cũ (giữ lại để so sánh)

# ---- S_m: S-hộp bậc 4 của đồ án (Bảng 2.14), quy ước x0 là bit thấp ----
# y0 = 1 + x4 + x0x1 + x0x3 + x0x4 + x0x1x3 + x1x2x4 + x0x1x2x3,
# y_i nhận được bằng cách dịch chỉ số x_j -> x_{j+i} (mod 5).
def S_m(v):
    x = [(v >> i) & 1 for i in range(5)]; y = 0
    for i in range(5):
        a = lambda k: x[(i + k) % 5]
        b = (1 ^ a(4) ^ (a(0) & a(1)) ^ (a(0) & a(3)) ^ (a(0) & a(4)) ^ (a(0) & a(1) & a(3))
             ^ (a(1) & a(2) & a(4)) ^ (a(0) & a(1) & a(2) & a(3)))
        y |= b << i
    return y
SM = [S_m(v) for v in range(32)]
SM_LUT = [0x1F,0x1D,0x1B,0x1A,0x17,0x11,0x15,0x10,0x0F,0x0C,0x03,0x12,0x0B,0x0A,0x01,0x13,
          0x1E,0x0D,0x18,0x08,0x06,0x09,0x05,0x19,0x16,0x04,0x14,0x1C,0x02,0x0E,0x07,0x00]
assert SM == SM_LUT, "ANF của S_m không khớp bảng tra trong đồ án / Keccak-f.h"

# ---- S_inv: nghịch đảo Nyberg x^30 trên GF(2^5), p = a^5 + a^2 + 1, cơ sở chuẩn tắc beta = a + 1 ----
SINV = [0x00,0x13,0x07,0x16,0x0E,0x1E,0x0D,0x02,0x1C,0x17,0x1D,0x11,0x1A,0x06,0x04,0x12,
        0x19,0x0B,0x0F,0x01,0x1B,0x18,0x03,0x09,0x15,0x10,0x0C,0x14,0x08,0x0A,0x05,0x1F]

# Tên S-hộp dùng trên dòng lệnh của mọi công cụ
SBOXES = {"chi": CHI, "sm": SM, "sinv": SINV, "new": NEW}
for _n, _t in SBOXES.items():
    assert sorted(_t) == list(range(32)), f"{_n} không phải song ánh"

class KeccakModel:
    def __init__(self, width, sbox):
        self.w = width // 25
        self.ell = self.w.bit_length() - 1
        self.mask = (1 << self.w) - 1
        self.sbox = sbox
    def rol(self, v, r):
        r %= self.w
        return ((v << r) | (v >> (self.w - r))) & self.mask if r else v
    def theta(self, A):
        C = [A[x][0]^A[x][1]^A[x][2]^A[x][3]^A[x][4] for x in range(5)]
        D = [C[(x-1) % 5] ^ self.rol(C[(x+1) % 5], 1) for x in range(5)]
        return [[A[x][y] ^ D[x] for y in range(5)] for x in range(5)]
    def rho(self, A):
        return [[self.rol(A[x][y], RHO[x][y]) for y in range(5)] for x in range(5)]
    def pi(self, A):
        B = [[0]*5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                B[y][(2*x+3*y) % 5] = A[x][y]
        return B
    def chi(self, A):
        B = [[0]*5 for _ in range(5)]
        for y in range(5):
            for z in range(self.w):
                row = sum(((A[x][y] >> z) & 1) << x for x in range(5))
                out = self.sbox[row]
                for x in range(5):
                    B[x][y] |= ((out >> x) & 1) << z
        return B
    def round(self, A, i):
        A = self.chi(self.pi(self.rho(self.theta(A))))
        A[0][0] ^= round_constant(i, self.ell) & self.mask
        return A
    def from_bytes(self, data):
        bits = int.from_bytes(bytes(data), 'little')
        return [[(bits >> ((x+5*y)*self.w)) & self.mask for y in range(5)] for x in range(5)]
    def to_bytes(self, A):
        bits = 0
        for x in range(5):
            for y in range(5):
                bits |= A[x][y] << ((x+5*y)*self.w)
        return bits.to_bytes((25*self.w+7)//8, 'little')

if __name__ == "__main__":
    import sys
    sbox = {"orig": CHI, "mod": NEW, **SBOXES}[sys.argv[1]]
    for line in open(sys.argv[2]):
        w, nr, hexout = line.split(); w = int(w); nr = int(nr)
        m = KeccakModel(w, sbox)
        s = [(i*37+11) & 0xFF for i in range(200)][:(w+7)//8]
        if w % 8: s[w//8] &= (1 << (w % 8)) - 1
        A = m.from_bytes(s)
        for r in range(nr): A = m.round(A, r)
        got = m.to_bytes(A).hex()
        print(w, nr, "MATCH" if got == hexout else "MISMATCH")

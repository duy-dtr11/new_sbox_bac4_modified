import argparse, time
import numpy as np
from keccak_model import RHO, round_constant, SBOXES


def anf_monomials(lut):
    """ANF của từng bit đầu ra: danh sách đơn thức (mặt nạ biến) cho mỗi y_i."""
    out = []
    for i in range(5):
        f = [(lut[x] >> i) & 1 for x in range(32)]
        for j in range(5):
            for x in range(32):
                if x >> j & 1:
                    f[x] ^= f[x ^ (1 << j)]
        out.append([m for m in range(32) if f[m]])
    return out


class KeccakNP:
    """Keccak-f[b] trên nhiều trạng thái cùng lúc: A[x][y] là mảng numpy (N,) các lane."""
    def __init__(self, width, sbox):
        self.w = width // 25
        self.dt = {1: np.uint8, 2: np.uint8, 4: np.uint8, 8: np.uint8,
                   16: np.uint16, 32: np.uint32, 64: np.uint64}[self.w]
        self.mask = (1 << self.w) - 1
        self.ell = self.w.bit_length() - 1
        self.anf = anf_monomials(sbox)

    def rol(self, v, r):
        r %= self.w
        if r == 0:
            return v
        m = self.dt(self.mask)
        return ((v << self.dt(r)) | (v >> self.dt(self.w - r))) & m

    def round(self, A, i):
        C = [A[x][0] ^ A[x][1] ^ A[x][2] ^ A[x][3] ^ A[x][4] for x in range(5)]
        D = [C[(x - 1) % 5] ^ self.rol(C[(x + 1) % 5], 1) for x in range(5)]
        A = [[A[x][y] ^ D[x] for y in range(5)] for x in range(5)]           # theta
        B = [[None] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                B[y][(2 * x + 3 * y) % 5] = self.rol(A[x][y], RHO[x][y])    # rho, pi
        ones = self.dt(self.mask)
        out = [[None] * 5 for _ in range(5)]
        for y in range(5):                                                   # S-box trên hàng
            a = [B[x][y] for x in range(5)]
            for bi in range(5):
                acc = None
                for m in self.anf[bi]:
                    if m == 0:
                        t = np.full_like(a[0], ones)
                    else:
                        t = None
                        for j in range(5):
                            if m >> j & 1:
                                t = a[j] if t is None else (t & a[j])
                    acc = t if acc is None else (acc ^ t)
                out[bi][y] = acc if acc is not None else np.zeros_like(a[0])
        out[0][0] = out[0][0] ^ self.dt(round_constant(i, self.ell) & self.mask)  # iota
        return out


def cube_sum(K, rounds, cube, base, N):
    """Tổng XOR của Keccak-f^rounds trên cube.
    cube = danh sách biến; mỗi biến là list các bit (lane_index, z) bị lật CÙNG LÚC
    (1 bit với cube thường, 2 bit cùng cột với cube trong CP-kernel)."""
    k = np.arange(N, dtype=np.uint64)
    A = [[None] * 5 for _ in range(5)]
    for x in range(5):
        for y in range(5):
            lane = np.full(N, base[x + 5 * y], dtype=K.dt)
            for j, var in enumerate(cube):
                for (L, z) in var:
                    if L == x + 5 * y:
                        bit = ((k >> np.uint64(j)) & np.uint64(1)).astype(K.dt)
                        lane ^= bit << K.dt(z)
            A[x][y] = lane
    for i in range(24 - rounds, 24):                 # Keccak-p[1600, r]: r vòng cuối (Mục 2.1.2)
        A = K.round(A, i)
    return [int(np.bitwise_xor.reduce(A[x][y])) for y in range(5) for x in range(5)]


def tu_kiem_tra(sboxes):
    """24 vòng trên trạng thái 0 phải cho đúng lane 0 đã biết (χ) và KAT của S_m (Bảng 3.3)."""
    kat = {"chi": 0xf1258f7940e1dde7, "sm": 0x3529ffa4be16b1f1}
    ok = True
    for s in sboxes:
        K = KeccakNP(1600, SBOXES[s])
        A = [[np.zeros(1, dtype=np.uint64) for _ in range(5)] for _ in range(5)]
        for i in range(24):
            A = K.round(A, i)
        v = int(A[0][0][0])
        if s in kat:
            ok &= (v == kat[s])
        print(f"[tu kiem tra] {s}: 24 vong tren 0^1600, lane 0 = {v:016x}"
              + (f" (ky vong {kat[s]:016x})" if s in kat else ""))
    print("[tu kiem tra] " + ("DAT" if ok else "KHONG DAT") + "\n")
    return ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--width", type=int, default=1600)
    ap.add_argument("--rate", type=int, default=1088, help="số bit đầu kẻ tấn công kiểm soát")
    ap.add_argument("--rounds", type=int, nargs="+", default=[1, 2, 3])
    ap.add_argument("--kmin", type=int, default=2)
    ap.add_argument("--kmax", type=int, default=12)
    ap.add_argument("--trials", type=int, default=20)
    ap.add_argument("--sboxes", nargs="+", default=["chi", "sm"])
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--kernel", action="store_true",
                    help="cube trong CP-kernel: mỗi biến lật 2 bit cùng cột (x,z) ở hai hàng y khác nhau "
                         "trong phần rate, nên vòng đầu theta không khuếch tán (cách các tấn công cube thực tế chọn)")
    a = ap.parse_args()
    w = a.width // 25
    if a.width == 1600 and not tu_kiem_tra(a.sboxes):
        return
    rng = np.random.default_rng(a.seed)
    print(f"Keccak-p[{a.width}, r] = r vong cuoi cua Keccak-f[{a.width}] (chi so vong 24-r..23), seed = {a.seed}, rate = {a.rate} bit, {a.trials} cube ngẫu nhiên cho mỗi ô"
          + (", cube trong CP-kernel" if a.kernel else ", cube thường") + "\n")
    nlanes = a.rate // w
    cols = [(x, z) for x in range(5) for z in range(w)
            if sum(1 for y in range(5) if x + 5 * y < nlanes) >= 2]
    print("Mỗi ô: (số cube có tổng = 0 trên CẢ trạng thái / số cube thử) / (tỉ lệ bit đầu ra có tổng = 0)\n")
    for r in a.rounds:
        print(f"=== {r} vòng ===")
        print(f"  {'k':>3} | " + " | ".join(f"{s:^22}" for s in a.sboxes))
        for k in range(a.kmin, a.kmax + 1):
            N = 1 << k
            cells = []
            # dùng CÙNG các cube và trạng thái nền cho mọi S-hộp để so sánh công bằng
            setups = []
            for _ in range(a.trials):
                if a.kernel:
                    pick = rng.choice(len(cols), size=k, replace=False)
                    cube = []
                    for c in pick:
                        x, z = cols[int(c)]
                        ys = [y for y in range(5) if x + 5 * y < nlanes]
                        y1, y2 = rng.choice(ys, size=2, replace=False)
                        cube.append([(x + 5 * int(y1), z), (x + 5 * int(y2), z)])
                else:
                    pos = rng.choice(a.rate, size=k, replace=False)
                    cube = [[(int(p) // w, int(p) % w)] for p in pos]
                base = [0] * 25
                for L in range(a.rate // w):
                    base[L] = int(rng.integers(0, 1 << w, dtype=np.uint64)) if w == 64 else int(rng.integers(0, 1 << w))
                for var in cube:
                    for (L, z) in var:
                        base[L] &= ~(1 << z) & ((1 << w) - 1)
                setups.append((cube, base))
            for s in a.sboxes:
                K = KeccakNP(a.width, SBOXES[s])
                full0 = 0; bits0 = 0
                t0 = time.time()
                for cube, base in setups:
                    sums = cube_sum(K, r, cube, base, N)
                    nz = sum(bin(v).count("1") for v in sums)
                    full0 += (nz == 0)
                    bits0 += a.width - nz
                cells.append(f"{full0:>3d}/{a.trials:<3d} / {bits0 / (a.trials * a.width):6.1%}")
            print(f"  {k:>3} | " + " | ".join(f"{c:^22}" for c in cells), flush=True)
        print()


if __name__ == "__main__":
    main()
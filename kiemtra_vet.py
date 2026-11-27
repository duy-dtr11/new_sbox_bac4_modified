"""Kiểm tra độc lập một vệt vi sai trong log của sat_trailsearch.py / chay3vong.py.

Dùng:  python3 kiemtra_vet.py runs/DC3_chi_1600_active_KN.txt [--sbox chi]

Đọc vệt CUỐI CÙNG in trong log (các dòng "round r: N active rows" và
"(y=.., z=..): in diff 0x.. -> out diff 0x.."), rồi kiểm tra lại bằng code riêng:
  1. mỗi chuyển tiếp (a -> b) của từng hàng có DDT > 0 với S-hộp đã chọn;
  2. lớp tuyến tính: pi(rho(theta(trạng thái sau S-hộp vòng r))) = trạng thái trước S-hộp vòng r+1;
  3. in số hàng hoạt động từng vòng và trọng số vi sai thực (-log2 xác suất).
"""
import re, sys, math, argparse
from keccak_model import KeccakModel, SBOXES

ap = argparse.ArgumentParser()
ap.add_argument("log")
ap.add_argument("--sbox", default="chi", choices=sorted(SBOXES))
ap.add_argument("--width", type=int, default=1600)
a = ap.parse_args()

S = SBOXES[a.sbox]
ddt = {}
for x in range(32):
    for d in range(32):
        k = (d, S[x] ^ S[x ^ d]); ddt[k] = ddt.get(k, 0) + 1

# lấy vệt cuối cùng trong log
blocks, cur = [], None
ROW = re.compile(r"\(y=(\d+), z=\s*(\d+)\): in \w+ 0x([0-9a-f]+) -> out \w+ 0x([0-9a-f]+)")
for line in open(a.log, encoding="utf8"):
    m = re.match(r"\s*round (\d+): (\d+) active rows", line)
    if m:
        if m.group(1) == "0":
            cur = []; blocks.append(cur)
        cur.append([]); continue
    m = ROW.search(line)
    if m and cur is not None:
        cur[-1].append(tuple(int(m.group(i)) for i in (1, 2)) + (int(m.group(3), 16), int(m.group(4), 16)))
if not blocks:
    sys.exit("Không tìm thấy vệt nào trong log (log chưa có dòng 'round 0: ...').")
full = blocks[-1]

mdl = KeccakModel(a.width, S); W = mdl.w
def lanes(rows, which):          # which=2: đầu vào S-hộp, 3: đầu ra S-hộp
    L = [[0] * 5 for _ in range(5)]
    for (y, z, din, dout) in rows:
        v = din if which == 2 else dout
        for x in range(5):
            if v >> x & 1: L[x][y] |= 1 << z
    return L

ok = True; total = 0.0
for r, rows in enumerate(full):
    w = 0.0
    for (y, z, din, dout) in rows:
        c = ddt.get((din, dout), 0)
        if din == 0 or c == 0:
            print(f"  LỖI vòng {r}, hàng (y={y}, z={z}): 0x{din:02x}->0x{dout:02x} có DDT = 0"); ok = False
        else:
            w += 5 - math.log2(c)
    total += w
    print(f"vòng {r}: {len(rows):3d} hàng hoạt động, trọng số {w:g}")
for r in range(len(full) - 1):
    if mdl.pi(mdl.rho(mdl.theta(lanes(full[r], 3)))) != lanes(full[r + 1], 2):
        print(f"  LỖI: lớp tuyến tính giữa vòng {r} và {r+1} không khớp"); ok = False
print(f"TỔNG: {sum(len(r) for r in full)} S-hộp hoạt động, trọng số vi sai {total:g}")
print("KẾT LUẬN:", "vệt HỢP LỆ (DDT và theta-rho-pi đều khớp)" if ok else "vệt KHÔNG hợp lệ")

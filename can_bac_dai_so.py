"""
can_bac_dai_so.py - Muc 3.3.3: can tren bac dai so cua Keccak-f[1600] va hoan vi nguoc theo so vong.
Truy hoi (theo Chuong 2, cong thuc (2.25), va can hien nhien deg(G o F) <= deg(F) * deg(G)):
    d_0 = 1,  d_{r+1} = min( deg(S) * d_r ,  floor(1600 - (1600 - d_r) / gamma(S)) ,  1599 )
voi S la lop phi tuyen (chieu thuan) hoac nghich dao cua no (chieu nguoc). Cac lop theta, rho, pi, iota
la affine nen khong lam thay doi bac. deg va gamma lay tu Bang 3.6 (PEIGEN).
Chay: python3 can_bac_dai_so.py [so vong toi da = 24]
"""
import sys
from fractions import Fraction
N = 1600
CAU_HINH = [  # ten, bac, gamma (Bang 3.6)
    ("chi",      2, Fraction(3)), ("chi^-1",   3, Fraction(2)),
    ("S_m",      4, Fraction(4)), ("S_m^-1",   4, Fraction(4)),
]
R = int(sys.argv[1]) if len(sys.argv) > 1 else 24
def can(deg, gam, R):
    d, out = 1, []
    for _ in range(R):
        bcd = N - (N - d) / gam                 # (2.25), tinh dung bang phan so
        d = min(deg * d, int(bcd) if bcd.denominator == 1 else bcd.numerator // bcd.denominator, N - 1)
        out.append(d)
    return out
bang = {ten: can(deg, gam, R) for ten, deg, gam in CAU_HINH}
print(" r | " + " | ".join(f"{t:>7s}" for t, _, _ in CAU_HINH))
for r in range(R):
    print(f"{r+1:2d} | " + " | ".join(f"{bang[t][r]:7d}" for t, _, _ in CAU_HINH))
print("So vong lon nhat ma can tren con nho hon 1599 (<= 1598):")
for t, _, _ in CAU_HINH:
    r_max = max([r + 1 for r in range(R) if bang[t][r] <= N - 2], default=0)
    print(f"  {t:7s}: {r_max}")
# Bo phan biet tong bang khong tu giua ra (Muc 2.3.1): voi P = R^(r1+r2), can khong gian con affine V
# (o trang thai sau r1 vong) co dim V > can bac cua R^(-r1) va > can bac cua R^(r2), dim V <= 1599.
print("Bo phan biet tong bang khong tu giua ra theo cac can tren (dim V nho nhat = max(can) + 1 <= 1599):")
print("  so vong | chi: (r1, r2) -> dim V | S_m: (r1, r2) -> dim V")
for tong in range(2, R + 1):
    cot = []
    for thuan, nguoc in (("chi", "chi^-1"), ("S_m", "S_m^-1")):
        tot = None
        for r1 in range(1, tong):
            r2 = tong - r1
            if r1 > R or r2 > R: continue
            dimV = max(bang[nguoc][r1 - 1], bang[thuan][r2 - 1]) + 1
            if dimV <= N - 1 and (tot is None or dimV < tot[2]): tot = (r1, r2, dimV)
        cot.append(f"({tot[0]:2d}, {tot[1]:2d}) -> {tot[2]:4d}" if tot else "    khong co     ")
    print(f"    {tong:2d}    | {cot[0]} | {cot[1]}")

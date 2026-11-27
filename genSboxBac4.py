"""
Tìm kiếm S-box 5-bit bậc 4, ANF dịch vòng, tốt hơn S-hộp của SpongeHash [21]
(N. V. Long, L. D. Đức, "Đề xuất S-hộp có tính chất mật mã tốt cho hoán vị của hàm băm Keccak")

Chuẩn so sánh (S-hộp của SpongeHash):
    ANF y0 = 1 + x1 + x0x2 + x1x2 + x3x4 + x1x2x3x4
    NL=10, Delta=4, AC=24, BCT=10, FP=0

Mục tiêu tìm:
    NL >= 10, Delta <= 4, AC < 24, BCT < 10, FP = 0

Phương pháp:
    - ANF dịch vòng: chỉ cần xác định y0, y1..y4 tự sinh bằng dịch chỉ số +i mod 5
    - Duyệt tất cả tổ hợp hạng tử với đúng k hạng (k = 7 hoặc 8)
    - Có đúng 1 hạng bậc 4 (để bậc đại số = 4), các hạng còn lại có bậc <= 3
    - Lọc tầng: song ánh → NL+Delta → FP → AC+BCT
    - Thử tất cả biến đổi S'(x) = S(x XOR a) XOR b để đạt FP=0

Kết quả đã tìm được:
    y0 = 1+x4+x0x1+x0x3+x0x4+x0x1x3+x1x2x4+x0x1x2x3
    NL=10, Delta=4, AC=16, BCT=6, FP=0
"""

from itertools import combinations
import time

# ─────────────────────────────────────────────────────────────────────────────
# CÀI ĐẶT — chỉnh ở đây
# ─────────────────────────────────────────────────────────────────────────────
SO_HANG  = 8          # số hạng ANF mỗi tọa độ (thử 7 hoặc 8)
NL_MIN   = 10         # nonlinearity tối thiểu
DELTA_MAX = 4         # differential uniformity tối đa
AC_TARGET = 24        # chỉ lưu kết quả có AC  < giá trị này
BCT_TARGET = 10       # chỉ lưu kết quả có BCT < giá trị này
# ─────────────────────────────────────────────────────────────────────────────


def build_sbox(terms, n=5):
    """Xây S-box từ ANF y0, dịch vòng mod n ra y1..yn-1."""
    sbox = []
    for x in range(1 << n):
        y = 0
        for coord in range(n):
            bit = 0
            for term in terms:
                v = 1
                for idx in term:
                    v &= (x >> ((idx + coord) % n)) & 1
                bit ^= v
            y |= (bit << coord)
        sbox.append(y)
    return sbox


def check_nl_delta(sbox):
    """Tính NL và Delta. Trả về sớm nếu NL < NL_MIN."""
    N = 32
    max_corr = 0
    for a in range(1, N):
        for b in range(1, N):
            c = abs(sum(
                (-1) ** (bin(a & x).count('1') ^ bin(b & sbox[x]).count('1'))
                for x in range(N)
            ))
            if c > max_corr:
                max_corr = c
                if max_corr > N - 2 * NL_MIN:   # thoát sớm nếu NL chắc chắn < NL_MIN
                    return None, None
    nl = (N - max_corr) // 2

    max_d = 0
    for da in range(1, N):
        cnt = {}
        for x in range(N):
            db = sbox[x] ^ sbox[x ^ da]
            cnt[db] = cnt.get(db, 0) + 1
        m = max(cnt.values())
        if m > max_d:
            max_d = m
            if max_d > DELTA_MAX:    # thoát sớm
                return nl, max_d
    return nl, max_d


def check_ac_bct(sbox):
    """Tính AC max và BCT max."""
    N = 32
    # AC
    max_ac = 0
    for a in range(1, N):
        for b in range(1, N):
            ac = abs(sum(
                (-1) ** (bin(b & (sbox[x] ^ sbox[x ^ a])).count('1') % 2)
                for x in range(N)
            ))
            if ac > max_ac:
                max_ac = ac
    # BCT
    inv_s = [0] * N
    for i in range(N):
        inv_s[sbox[i]] = i
    max_bct = 0
    for da in range(1, N):
        for db in range(1, N):
            c = sum(
                1 for x in range(N)
                if (inv_s[sbox[x] ^ db] ^ inv_s[sbox[x ^ da] ^ db]) == da
            )
            if c > max_bct:
                max_bct = c
    return max_ac, max_bct


def find_fp_fix(sbox_base):
    """
    Thử tất cả S'(x) = S(x XOR a) XOR b để đạt FP = 0.
    Trả về (sbox_fixed, a, b) tốt nhất (AC+BCT nhỏ nhất), hoặc None.
    Lưu ý: XOR đầu vào/đầu ra KHÔNG thay đổi NL, Delta.
    """
    N = 32
    best = None
    for a in range(N):
        for b in range(N):
            s = [sbox_base[x ^ a] ^ b for x in range(N)]
            if len(set(s)) != N:
                continue
            if sum(1 for i in range(N) if s[i] == i) != 0:
                continue
            # Tính AC+BCT để chọn biến đổi tốt nhất
            ac, bct = check_ac_bct(s)
            if best is None or (ac + bct) < (best[3] + best[4]):
                best = (s, a, b, ac, bct)
    return best   # (sbox_fixed, a, b, ac, bct) hoặc None


def anf_str(terms):
    """Chuyển list hạng tử sang chuỗi ANF dễ đọc."""
    parts = []
    for t in sorted(terms, key=len):
        if t == ():
            parts.append('1')
        else:
            parts.append('x' + 'x'.join(str(i) for i in t))
    return ' + '.join(parts)


# ─────────────────────────────────────────────────────────────────────────────
# Chuẩn bị không gian tìm kiếm
# ─────────────────────────────────────────────────────────────────────────────
all_mono   = [()] + [(i,) for i in range(5)]
all_mono  += list(combinations(range(5), 2))
all_mono  += list(combinations(range(5), 3))
all_mono  += list(combinations(range(5), 4))

deg4_mono  = [m for m in all_mono if len(m) == 4]   # C(5,4) = 5 hạng
other_mono = [m for m in all_mono if len(m) < 4]    # 26 hạng còn lại

n_other_needed = SO_HANG - 1   # 1 hạng bậc 4 cố định, còn lại từ other_mono
total = len(deg4_mono) * len(list(combinations(other_mono, n_other_needed)))

print("=" * 65)
print(f"  TÌM S-BOX BẬC 4 TỐT HƠN S-HỘP SPONGEHASH — {SO_HANG} HẠNG")
print("=" * 65)
print(f"  Mục tiêu : NL>={NL_MIN}, Δ<={DELTA_MAX}, AC<{AC_TARGET}, BCT<{BCT_TARGET}, FP=0")
print(f"  SpongeHash: NL=10, Δ=4, AC=24, BCT=10, FP=0")
print(f"  Tổng     : {total:,} cấu hình cần xét")
print(f"  Ước tính : ~{total*0.015/3600:.1f} giờ (Python thuần)")
print("=" * 65)

# ─────────────────────────────────────────────────────────────────────────────
# Vòng lặp chính
# ─────────────────────────────────────────────────────────────────────────────
results = []
count = count_bij = count_nl = 0
t_start = time.time()

for d4 in deg4_mono:
    for others in combinations(other_mono, n_other_needed):
        count += 1

        # Tiến độ mỗi 10,000 cấu hình
        if count % 10_000 == 0:
            elapsed = time.time() - t_start
            rate    = count / elapsed
            remain  = (total - count) / rate
            print(f"  [{count:>9,}/{total:,}]  tốc độ={rate:.0f}/s  "
                  f"còn lại~{remain/60:.0f} phút  tìm được={len(results)}")

        terms  = list(others) + [d4]
        sbox_b = build_sbox(terms)

        # Bước 1: song ánh
        if len(set(sbox_b)) != 32:
            continue
        count_bij += 1

        # Bước 2: NL + Delta
        nl, delta = check_nl_delta(sbox_b)
        if nl is None or nl < NL_MIN or delta > DELTA_MAX:
            continue
        count_nl += 1

        # Bước 3: thử fix FP=0 và tính AC, BCT
        result = find_fp_fix(sbox_b)
        if result is None:
            continue

        sbox_fixed, a, b, ac, bct = result

        # Bước 4: lọc kết quả tốt hơn SpongeHash
        if ac >= AC_TARGET and bct >= BCT_TARGET:
            continue

        # Lưu kết quả
        anf = anf_str(terms)
        entry = {
            'nl': nl, 'delta': delta, 'ac': ac, 'bct': bct,
            'fp': 0,  'fix_a': a, 'fix_b': b,
            'anf': anf, 'lut': sbox_fixed,
            'beats': []
        }
        if ac  < AC_TARGET:  entry['beats'].append(f"AC {AC_TARGET}→{ac}")
        if bct < BCT_TARGET: entry['beats'].append(f"BCT {BCT_TARGET}→{bct}")

        results.append(entry)
        print(f"\n  ✓ NL={nl} Δ={delta} AC={ac} BCT={bct} FP=0")
        print(f"    ANF: y0 = {anf}")
        print(f"    Tốt hơn SpongeHash: {', '.join(entry['beats'])}")
        if a or b:
            print(f"    Fix FP: S'(x) = S(x⊕0x{a:02x})⊕0x{b:02x}")
        print(f"    LUT = {sbox_fixed}\n")

# ─────────────────────────────────────────────────────────────────────────────
# Tổng kết
# ─────────────────────────────────────────────────────────────────────────────
elapsed = time.time() - t_start
print("\n" + "=" * 65)
print("  KẾT QUẢ TỔNG KẾT")
print("=" * 65)
print(f"  Tổng cấu hình đã xét : {count:,}")
print(f"  Song ánh             : {count_bij:,}  ({100*count_bij/count:.1f}%)")
print(f"  Qua NL+Δ             : {count_nl:,}  ({100*count_nl/max(count_bij,1):.1f}% của song ánh)")
print(f"  Tốt hơn SpongeHash   : {len(results)}")
print(f"  Thời gian            : {elapsed/60:.1f} phút")

if results:
    # Sắp xếp: AC+BCT thấp nhất trước
    results.sort(key=lambda r: (r['ac'] + r['bct'], r['ac'], r['bct']))
    print(f"\n  TOP 5 ỨNG VIÊN TỐT NHẤT:")
    print(f"  {'ANF y0':55} | NL | Δ | AC | BCT | Tốt hơn SpongeHash")
    print("  " + "-" * 90)
    for r in results[:5]:
        fix = f" [fix a={r['fix_a']:02x},b={r['fix_b']:02x}]" if (r['fix_a'] or r['fix_b']) else ""
        print(f"  {r['anf']:55} | {r['nl']:2} | {r['delta']:1} | {r['ac']:2} | "
              f"{r['bct']:3} | {', '.join(r['beats'])}{fix}")

    print(f"\n  ỨNG VIÊN ĐỀ XUẤT (AC+BCT thấp nhất):")
    best = results[0]
    print(f"  y0 = {best['anf']}")
    print(f"  NL={best['nl']}, Δ={best['delta']}, AC={best['ac']}, BCT={best['bct']}, FP={best['fp']}")
    fix = f"S'(x)=S(x⊕0x{best['fix_a']:02x})⊕0x{best['fix_b']:02x}" if (best['fix_a'] or best['fix_b']) else "không cần"
    print(f"  Fix FP: {fix}")
    print(f"  LUT = {best['lut']}")
else:
    print(f"\n  Không tìm được ứng viên nào với {SO_HANG} hạng.")
    print(f"  Thử tăng SO_HANG lên {SO_HANG+1}.")
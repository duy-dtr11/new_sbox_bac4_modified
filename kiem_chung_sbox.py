import argparse, importlib.util, os, random, re

# ---- Bang tra goc, chep tu Bang 2.6 (chi) va Bang 2.23 (S_m) ----
CHI_TAB = [0x00,0x09,0x12,0x0B,0x05,0x0C,0x16,0x0F,0x0A,0x03,0x18,0x01,0x0D,0x04,0x1E,0x07,
           0x14,0x15,0x06,0x17,0x11,0x10,0x02,0x13,0x1A,0x1B,0x08,0x19,0x1D,0x1C,0x0E,0x1F]
SM_TAB  = [0x1F,0x1D,0x1B,0x1A,0x17,0x11,0x15,0x10,0x0F,0x0C,0x03,0x12,0x0B,0x0A,0x01,0x13,
           0x1E,0x0D,0x18,0x08,0x06,0x09,0x05,0x19,0x16,0x04,0x14,0x1C,0x02,0x0E,0x07,0x00]
GOC = {"chi": CHI_TAB, "S_m": SM_TAB}

hexs = lambda lut: "".join(f"{v:02x}" for v in lut)
res = []


def check(name, ok):
    print(f"  [{'OK ' if ok else 'SAI'}] {name}")
    res.append(ok)


def khac_nhau(lut, goc):
    """Danh sach cac o khac nhau giua mot ban chep va bang goc."""
    return [f"X={X:02X}: {lut[X]:02X} != {goc[X]:02X}" for X in range(32) if lut[X] != goc[X]]


# ---- [0] Bang goc ----
print("[0] Bang tra goc (Bang 2.6, Bang 2.23)")
for ten, t in GOC.items():
    check(f"{ten}: du 32 gia tri, la song anh", len(t) == 32 and sorted(t) == list(range(32)))

# ---- [1] Dau vao PEIGEN ----
def kiem_peigen(path):
    print(f"[1] Dau vao PEIGEN: {path}")
    print("  Chuoi dung (X = 0..31):")
    for ten, t in GOC.items():
        print(f"    {ten:4s}: {hexs(t)}")
    dong = [l.strip() for l in open(path, encoding="utf-8", errors="replace") if l.strip()]
    if not dong:
        check("file co it nhat mot S-hop", False); return
    tim_thay = set()
    for l in dong:
        ten, _, s = l.rpartition(",")
        s = re.sub(r"\s", "", s).lower()
        if len(s) != 64 or not re.fullmatch(r"[0-9a-f]+", s):
            check(f"'{ten}': chuoi phai co dung 64 ky tu hex (dang co {len(s)})", False); continue
        lut = [int(s[2*i:2*i+2], 16) for i in range(32)]
        khop = [k for k, t in GOC.items() if lut == t]
        if khop:
            tim_thay.update(khop)
            check(f"'{ten}' trung voi bang tra cua {khop[0]}", True)
        else:
            gan = min(GOC, key=lambda k: len(khac_nhau(lut, GOC[k])))
            d = khac_nhau(lut, GOC[gan])
            check(f"'{ten}' KHONG trung chi hay S_m (gan nhat {gan}, sai {len(d)} o: {', '.join(d[:4])}"
                  f"{' ...' if len(d) > 4 else ''})", False)
    for k in GOC:
        if k not in tim_thay:
            print(f"  [!! ] File khong co dong nao la {k}")

# ---- [2] Cong cu SAT ----
def kiem_sat(d):
    p = os.path.join(os.path.expanduser(d), "keccak_model.py")
    print(f"[2] Cong cu SAT: {p}")
    if not os.path.isfile(p):
        check("tim thay keccak_model.py", False); return
    spec = importlib.util.spec_from_file_location("keccak_model", p)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
    for ten_sat, ten in (("chi", "chi"), ("sm", "S_m")):
        lut = list(m.SBOXES.get(ten_sat, []))
        d_ = khac_nhau(lut, GOC[ten]) if len(lut) == 32 else ["khong co du 32 gia tri"]
        check(f"SBOXES['{ten_sat}'] trung voi bang tra cua {ten}"
              + ("" if not d_ else f" (sai: {', '.join(d_[:4])})"), not d_)

# ---- [3] Cai dat theo lane ----
M64 = (1 << 64) - 1
def lop_lane(a, sm):
    out = []
    for x in range(5):
        u = [a[(x + k) % 5] for k in range(5)]
        if sm:                                   # Thuat toan 2.1, cong thuc (2.68)
            t = u[1] & u[2]
            out.append(((u[0] & ((u[1] | u[3]) ^ u[4] ^ (t & u[3]))) ^ ((~u[4] & M64) | t)) & M64)
        else:                                    # chi: A[x] ^ (~A[x+1] & A[x+2])
            out.append(u[0] ^ ((~u[1] & M64) & u[2]))
    return out

def kiem_lane(so_plane=20000, seed=2026):
    print(f"[3] Cai dat theo lane ({so_plane} plane ngau nhien x 64 hang = {so_plane*64} hang)")
    rnd = random.Random(seed)
    for ten, sm in (("chi", False), ("S_m (Thuat toan 2.1)", True)):
        lut, ok = GOC["S_m" if sm else "chi"], True
        for _ in range(so_plane):
            a = [rnd.getrandbits(64) for _ in range(5)]
            e = lop_lane(a, sm)
            for z in range(64):
                X = sum(((a[x] >> z) & 1) << x for x in range(5))
                Y = sum(((e[x] >> z) & 1) << x for x in range(5))
                if lut[X] != Y: ok = False; break
            if not ok: break
        check(f"{ten}: moi hang deu khop bang tra", ok)


ap = argparse.ArgumentParser()
ap.add_argument("--peigen", help="file dau vao PEIGEN (moi dong: ten,chuoi_hex)")
ap.add_argument("--sat-dir", help="thu muc chua keccak_model.py (vd ~/tools_sm)")
a = ap.parse_args()
if a.peigen: kiem_peigen(a.peigen)
else: print("[1] Bo qua (khong co --peigen). Chuoi dung: chi =", hexs(CHI_TAB), "; S_m =", hexs(SM_TAB))
if a.sat_dir: kiem_sat(a.sat_dir)
else: print("[2] Bo qua (khong co --sat-dir)")
kiem_lane()
print("KET QUA:", "TAT CA DAT" if all(res) else "CO KIEM TRA KHONG DAT")

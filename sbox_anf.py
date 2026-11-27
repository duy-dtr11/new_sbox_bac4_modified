"""In ANF, kiểm tra tính dịch vòng của một S-hộp và bảng nghịch đảo của nó.
Dùng: python3 sbox_anf.py [sm|chi|sinv|new]   (mặc định sm)"""
import sys
from keccak_model import SBOXES
name = sys.argv[1] if len(sys.argv) > 1 else "sm"
T = SBOXES[name]
Ti = [0]*32
for v in range(32): Ti[T[v]] = v
def anf(f):  # f: list of 32 bits -> list of monomial masks
    c = f[:]
    for i in range(5):
        for m in range(32):
            if m >> i & 1: c[m] ^= c[m ^ (1 << i)]
    return [m for m in range(32) if c[m]]
def rot(v, k): return ((v >> k) | (v << (5 - k))) & 31
for nm, tab in ((name, T), (name + "^-1", Ti)):
    ok = all(tab[rot(v, 1)] == rot(tab[v], 1) for v in range(32))
    print(nm, "rot-invariant:", ok)
    mons = anf([tab[v] & 1 for v in range(32)])
    print(" bit0 ANF:", " ^ ".join("1" if m == 0 else "".join(f"x{i}" for i in range(5) if m >> i & 1) for m in mons))
print(name + "^-1 table", [hex(v) for v in Ti])

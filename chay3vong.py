#!/usr/bin/env python3
"""
Chạy tìm vết 3 vòng cho Keccak-f[b] với S-hộp đã chọn, chia 4 trường hợp CP-kernel
(KK, KN, NK, NN) chạy song song, và TỰ BÁO KHI XONG.

    python3 chay3vong.py DC            # vi sai, f[1600], S_m
    python3 chay3vong.py LC            # tuyến tính
    python3 chay3vong.py DC --width 400 --sbox chi --jobs 2
    python3 chay3vong.py DC --objective active        # số S-hộp hoạt động nhỏ nhất (Mục 3.4.1)

Cách hoạt động
  * Mỗi trường hợp ghi log vào runs/<MODE>3_<sbox>_<width>_<case>.txt.
  * Cực tiểu 3 vòng = nhỏ nhất của 4 trường hợp. Khi một trường hợp đã xong với giá trị v,
    các trường hợp còn lại chỉ cần chứng minh "không có vết nào <= v - 1 đơn vị"; ngay khi
    một trường hợp đạt điều đó, nó được DỪNG (đánh dấu "ĐỦ") vì không thể cho kết quả nhỏ hơn.
  * Khi mọi trường hợp đã XONG hoặc ĐỦ, chương trình in khung "DA XONG" kèm kết quả cuối.
  * Tắt máy giữa chừng không sao: chạy lại đúng lệnh, mỗi trường hợp tiếp tục từ cận UNSAT
    cuối cùng trong log (mỗi UNSAT là một chứng minh).
"""
import argparse, os, re, subprocess, sys, time

CASES = ["KK", "KN", "NK", "NN"]
LB = {("DC", "sm"): "1:3,2:12", ("LC", "sm"): "1:2.8,2:11.2",
      ("DC", "chi"): "1:2,2:8", ("LC", "chi"): "1:2,2:8"}


def parse(path):
    """Đọc log: (đã xong?, min_weight, exact_weight, cận UNSAT lớn nhất, scale, đủ?)"""
    if not os.path.exists(path):
        return dict(done=False, minw=None, exact=None, unsat=None, scale=None, enough=False)
    s = open(path, encoding="utf-8", errors="replace").read()
    m = re.search(r"RESULT .*min_weight=([0-9.]+)", s)
    ex = re.search(r"exact_weight=([0-9.]+)", s)
    un = [float(x) for x in re.findall(r"weight <= ([0-9.]+): UNSAT", s)]
    sc = re.findall(r"scale=([0-9]+)", s)
    over = re.search(r"min_weight > ([0-9.]+)", s)        # không có vết nào <= tmax
    if over:
        un.append(float(over.group(1)))
    return dict(done=bool(m), minw=float(m.group(1)) if m else None,
                exact=float(ex.group(1)) if ex else (float(m.group(1)) if m else None),
                unsat=max(un) if un else None, scale=int(sc[-1]) if sc else None,
                enough=("ĐỦ:" in s) or bool(over))


def summary(mode, sbox, width, logs, objective="weight"):
    st = {c: parse(logs[c]) for c in CASES}
    fin = [v for v in st.values() if v["done"]]
    best_lo = min((v["minw"] for v in fin), default=None)
    best_hi = min((v["exact"] for v in fin), default=None)
    lines = [f"Tiến độ {mode} 3 vòng, Keccak-f[{width}], sbox={sbox}"
             + (" (số S-hộp hoạt động)" if objective == "active" else "")]
    for c in CASES:
        v = st[c]
        if v["done"]:
            extra = f"  (exact {v['exact']:.4f})" if v["exact"] != v["minw"] else ""
            lines.append(f"  {c}: XONG   min_weight = {v['minw']:g}{extra}")
        elif v["enough"]:
            lines.append(f"  {c}: ĐỦ     đã chứng minh > {v['unsat']:g} (không thể nhỏ hơn kết quả tốt nhất)")
        elif v["unsat"] is not None:
            lines.append(f"  {c}: chưa xong, đã chứng minh > {v['unsat']:g}")
        else:
            lines.append(f"  {c}: chưa có kết quả")
    all_ok = all(v["done"] or v["enough"] for v in st.values()) and fin
    if all_ok:
        if best_lo == best_hi:
            lines.append(f"  ==> KẾT QUẢ CUỐI: {'số S-hộp hoạt động' if objective == 'active' else 'trọng số'} nhỏ nhất = {best_lo:g}")
        else:
            lines.append(f"  ==> KẾT QUẢ CUỐI: trọng số nhỏ nhất nằm trong [{best_lo:g}, {best_hi:.4f}]")
    else:
        lo = [v["minw"] if v["done"] else v["unsat"] for v in st.values()]
        lo_s = f"{min(lo):g}" if all(x is not None for x in lo) else "?"
        lines.append(f"  ==> Chưa xong. Cực tiểu hiện nằm trong khoảng ({lo_s}, "
                     f"{'?' if best_hi is None else f'{best_hi:g}'}]")
    return st, bool(all_ok), "\n".join(lines)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["DC", "LC"])
    ap.add_argument("--sbox", default="sm")
    ap.add_argument("--width", type=int, default=1600)
    ap.add_argument("--jobs", type=int, default=4, help="số trường hợp chạy cùng lúc (<= số nhân CPU)")
    ap.add_argument("--status", action="store_true", help="chỉ in tiến độ rồi thoát")
    ap.add_argument("--objective", choices=["weight", "active"], default="weight",
                    help="weight = trọng số vệt nhỏ nhất; active = số S-hộp hoạt động nhỏ nhất")
    ap.add_argument("--lb", default=None, help="ghi đè cận đã biết cho ít vòng hơn, ví dụ 1:1,2:4")
    a = ap.parse_args()
    os.makedirs("runs", exist_ok=True)
    suf = "_active" if a.objective == "active" else ""
    logs = {c: f"runs/{a.mode}3_{a.sbox}_{a.width}{suf}_{c}.txt" for c in CASES}
    if a.status:
        print(summary(a.mode, a.sbox, a.width, logs, a.objective)[2]); return
    # Chế độ đếm S-hộp: 1 vòng >= 1, 2 vòng >= 4 (chạy --rounds 2 --objective active để chứng minh trước)
    lb = a.lb if a.lb is not None else ("1:1,2:4" if a.objective == "active" else LB.get((a.mode, a.sbox), ""))
    procs = {}
    launches = {c: 0 for c in CASES}

    def launch(c):
        launches[c] += 1
        if launches[c] > 3:
            print(f"[{c}] LỖI: tiến trình dừng bất thường 3 lần, xem {logs[c]}", flush=True)
            sys.exit(1)
        v = parse(logs[c])
        cmd = [sys.executable, "sat_trailsearch.py", "--sbox", a.sbox, "--width", str(a.width),
               "--rounds", "3", "--mode", a.mode, "--kernel-case", c, "--objective", a.objective]
        if lb:
            cmd += ["--lb", lb]
        if v["unsat"] is not None:
            unit = 1 / (v["scale"] or 1)
            cmd += ["--start", f"{v['unsat'] + unit:.6g}"]
            print(f"[{c}] chạy tiếp từ sau cận {v['unsat']:g}", flush=True)
        else:
            print(f"[{c}] khởi chạy", flush=True)
        procs[c] = subprocess.Popen(cmd, stdout=open(logs[c], "a"), stderr=subprocess.STDOUT)

    last_print = 0
    while True:
        st, all_ok, text = summary(a.mode, a.sbox, a.width, logs, a.objective)
        fin = [v for v in st.values() if v["done"]]
        best = min((v["minw"] for v in fin), default=None)
        for c in CASES:
            v = st[c]
            p = procs.get(c)
            running = p is not None and p.poll() is None
            if v["done"] or v["enough"]:
                continue
            unit = 1 / (v["scale"] or 1)
            if best is not None and v["unsat"] is not None and v["unsat"] >= best - unit - 1e-9:
                if running:
                    p.terminate(); p.wait()
                with open(logs[c], "a") as f:
                    f.write(f"# ĐỦ: đã chứng minh > {v['unsat']:g}, không thể nhỏ hơn {best:g}\n")
                continue
            if not running and sum(1 for q in procs.values() if q.poll() is None) < a.jobs:
                launch(c)
        st, all_ok, text = summary(a.mode, a.sbox, a.width, logs, a.objective)
        if all_ok:
            for p in procs.values():
                if p.poll() is None:
                    p.terminate()
            print("\n" + "=" * 60)
            print(f"   DA XONG {a.mode} 3 vong (sbox={a.sbox}, f[{a.width}]{', so S-hop hoat dong' if a.objective == 'active' else ''}) - co the tat may")
            print("=" * 60)
            print(text, flush=True)
            return
        if time.time() - last_print > 600:          # in tiến độ mỗi 10 phút
            print(time.strftime("[%H:%M] ") + text.replace("\n", "\n        "), flush=True)
            last_print = time.time()
        time.sleep(10)


if __name__ == "__main__":
    main()

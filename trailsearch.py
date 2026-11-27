#!/usr/bin/env python3
"""
Minimum-weight differential / linear trail search for Keccak-f[b] with an
arbitrary 5-bit row S-box (here: the modified S-box replacing chi).

Exact CP-SAT model (Google OR-tools):
  * every row transition (input pattern, output pattern) is constrained to the
    exact DDT (DC) or LAT (LC) of the S-box, with its exact weight
    (DC: w = 5 - log2(DDT[a][b]);  LC: w = 2*(5 - log2|LAT[u][v]|) = -log2(c^2)),
    i.e. the same weight definitions as KeccakTools (computeDifferentialWeight /
    computeLinearWeight in Keccak-fDCLC.cpp);
  * the linear layer lambda = pi o rho o theta (DC) or its transpose (LC) is
    modelled exactly and cross-checked against keccak_model.py (which itself
    is verified bit-for-bit against KeccakTools).
  * an r-round trail = r S-box layers separated by r-1 linear layers.
    Weight = sum of the weights of all row transitions (first round and last
    round included, i.e. the full trail weight, not a "trail core").
When the solver reports OPTIMAL, the value is the exact minimum weight.

Usage:
  python3 trailsearch.py --width 1600 --rounds 3 --mode DC [--sbox chi|sm|sinv|new]
"""
import argparse, math, sys, time, random
from ortools.sat.python import cp_model
from keccak_model import KeccakModel, CHI, NEW, RHO, SBOXES


def _int_weight(w):
    """Mô hình CP-SAT này chỉ đúng với trọng số nguyên. LAT của S_m có |c| = 12
    (trọng số ~2.83), nên với LC + sm hãy dùng sat_trailsearch.py (hỗ trợ --scale)."""
    if abs(w - round(w)) > 1e-9:
        raise SystemExit("Trọng số không nguyên (%.4f): dùng sat_trailsearch.py cho S-hộp này." % w)
    return int(round(w))


def ddt_weights(S):
    """dict (a,b) -> weight for every possible nonzero transition, a != 0."""
    cnt = {}
    for a in range(32):
        for x in range(32):
            b = S[x] ^ S[x ^ a]
            cnt[(a, b)] = cnt.get((a, b), 0) + 1
    return {k: _int_weight(5 - math.log2(c)) for k, c in cnt.items()}


def lat_weights(S):
    """dict (u_in, v_out) -> weight -log2(c^2), only nonzero correlations."""
    res = {}
    for u in range(32):
        for v in range(32):
            c = sum((-1) ** ((bin(u & x).count('1') + bin(v & S[x]).count('1')) & 1) for x in range(32))
            if c != 0:
                res[(u, v)] = _int_weight(2 * (5 - math.log2(abs(c))))
    return res


class TrailModel:
    def __init__(self, width, rounds, mode, sbox):
        self.W = width // 25          # lane size
        self.R = rounds
        self.mode = mode
        self.S = sbox
        self.m = cp_model.CpModel()
        W = self.W
        # pos(x,y,z) -> where the bit goes through rho then pi
        self.perm = {}
        for x in range(5):
            for y in range(5):
                for z in range(W):
                    nz = (z + RHO[x][y]) % W
                    nx, ny = y, (2 * x + 3 * y) % 5
                    self.perm[(x, y, z)] = (nx, ny, nz)
        self.inv_perm = {v: k for k, v in self.perm.items()}

    def state(self, name):
        W = self.W
        return {(x, y, z): self.m.NewBoolVar(f"{name}_{x}_{y}_{z}")
                for x in range(5) for y in range(5) for z in range(W)}

    def xor_eq(self, out, ins):
        # out == XOR(ins)
        self.m.AddBoolXOr(list(ins) + [out.Not()])

    def lambda_dc(self, b, a, tag):
        """a = pi(rho(theta(b)))"""
        W = self.W
        C = {(x, z): self.m.NewBoolVar(f"C{tag}_{x}_{z}") for x in range(5) for z in range(W)}
        for x in range(5):
            for z in range(W):
                self.xor_eq(C[(x, z)], [b[(x, y, z)] for y in range(5)])
        for x in range(5):
            for y in range(5):
                for z in range(W):
                    tgt = a[self.perm[(x, y, z)]]
                    self.xor_eq(tgt, [b[(x, y, z)], C[((x - 1) % 5, z)], C[((x + 1) % 5, (z - 1) % W)]])

    def lambda_lc(self, u_next, v, tag):
        """v = lambda^T(u_next) = theta^T(rho^T(pi^T(u_next)))"""
        W = self.W
        # w = (pi o rho)^{-1} applied to u_next: w[p] = u_next[perm[p]]
        w = {p: u_next[self.perm[p]] for p in self.perm}
        C = {(x, z): self.m.NewBoolVar(f"C{tag}_{x}_{z}") for x in range(5) for z in range(W)}
        for x in range(5):
            for z in range(W):
                self.xor_eq(C[(x, z)], [w[(x, y, z)] for y in range(5)])
        for x in range(5):
            for y in range(5):
                for z in range(W):
                    self.xor_eq(v[(x, y, z)], [w[(x, y, z)], C[((x + 1) % 5, z)], C[((x - 1) % 5, (z + 1) % W)]])

    def build(self):
        W, R = self.W, self.R
        table = ddt_weights(self.S) if self.mode == "DC" else lat_weights(self.S)
        weights_set = sorted(set(w for (a, b), w in table.items() if a or b))
        self.ins = [self.state(f"in{r}") for r in range(R)]
        self.outs = [self.state(f"out{r}") for r in range(R)]
        for r in range(R - 1):
            if self.mode == "DC":
                self.lambda_dc(self.outs[r], self.ins[r + 1], r)
            else:
                self.lambda_lc(self.ins[r + 1], self.outs[r], r)
        # S-box transitions
        tuples = []
        for (a, b), w in table.items():
            ind = [1 if w == ww and (a or b) else 0 for ww in weights_set]
            tuples.append([(a >> i) & 1 for i in range(5)] + [(b >> i) & 1 for i in range(5)] + ind)
        obj = []
        self.rowweights = []
        for r in range(R):
            for y in range(5):
                for z in range(W):
                    ind = [self.m.NewBoolVar(f"w{r}_{y}_{z}_{ww}") for ww in weights_set]
                    vars_ = [self.ins[r][(x, y, z)] for x in range(5)] + [self.outs[r][(x, y, z)] for x in range(5)] + ind
                    self.m.AddAllowedAssignments(vars_, tuples)
                    self.m.AddAtMostOne(ind)
                    obj += [ww * v for ww, v in zip(weights_set, ind)]
                    self.rowweights.append((r, y, z, ind))
        self.m.AddBoolOr(list(self.ins[0].values()))      # nontrivial trail
        self.weights_set = weights_set
        self.obj = sum(obj)
        self.m.Minimize(self.obj)
        # translation symmetry along z: any trail can be shifted so that an
        # active row of the first round sits at z = 0
        sl = []
        for x in range(5):
            for y in range(5):
                sl.append(self.ins[0][(x, y, 0)])
        self.m.AddBoolOr(sl)

    def solve(self, timeout, workers, upper=None, log=False):
        if upper is not None:
            self.m.Add(self.obj <= upper)
        s = cp_model.CpSolver()
        s.parameters.max_time_in_seconds = timeout
        s.parameters.num_search_workers = workers
        s.parameters.log_search_progress = log
        t = time.time()
        st = s.Solve(self.m)
        el = time.time() - t
        res = {"status": s.StatusName(st), "time": el}
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            res["weight"] = int(s.ObjectiveValue())
            res["bound"] = int(math.ceil(s.BestObjectiveBound() - 1e-6))
            res["trail"] = self.extract(s)
        else:
            res["bound"] = int(math.ceil(s.BestObjectiveBound() - 1e-6)) if st != cp_model.INFEASIBLE else None
        return res

    def extract(self, s):
        W = self.W
        rounds = []
        for r in range(self.R):
            rows = []
            for y in range(5):
                for z in range(W):
                    a = sum(s.Value(self.ins[r][(x, y, z)]) << x for x in range(5))
                    b = sum(s.Value(self.outs[r][(x, y, z)]) << x for x in range(5))
                    if a or b:
                        rows.append((y, z, a, b))
            rounds.append(rows)
        return rounds


def lanes_of(rows, W):
    """rows [(y,z,row)] -> 25 lanes int indexed [x][y]"""
    A = [[0] * 5 for _ in range(5)]
    for (y, z, v) in rows:
        for x in range(5):
            if (v >> x) & 1:
                A[x][y] |= 1 << z
    return A


def verify_trail(trail, width, mode, sbox):
    """Independent check of a trail with keccak_model.py (no CP-SAT code reused)."""
    m = KeccakModel(width, sbox)
    W = m.w
    table = ddt_weights(sbox) if mode == "DC" else lat_weights(sbox)
    total = 0
    for r, rows in enumerate(trail):
        for (y, z, a, b) in rows:
            assert (a, b) in table, "invalid row transition"
            total += table[(a, b)]
    # linear layers
    for r in range(len(trail) - 1):
        b = lanes_of([(y, z, bb) for (y, z, aa, bb) in trail[r]], W)
        a = lanes_of([(y, z, aa) for (y, z, aa, bb) in trail[r + 1]], W)
        if mode == "DC":
            got = m.pi(m.rho(m.theta(b)))
            assert got == a, "DC linear layer mismatch"
        else:
            # <L x, u> == <x, v>  for random x  (v = L^T u)
            for _ in range(64):
                X = [[random.getrandbits(W) for _ in range(5)] for _ in range(5)]
                LX = m.pi(m.rho(m.theta(X)))
                lhs = sum(bin(LX[i][j] & a[i][j]).count('1') for i in range(5) for j in range(5)) & 1
                rhs = sum(bin(X[i][j] & b[i][j]).count('1') for i in range(5) for j in range(5)) & 1
                assert lhs == rhs, "LC transpose mismatch"
    return total


def fmt_trail(trail, mode):
    lines = []
    nm = ("diff in", "diff out") if mode == "DC" else ("mask in", "mask out")
    for r, rows in enumerate(trail):
        lines.append(f"  round {r}: {len(rows)} active rows")
        for (y, z, a, b) in rows:
            lines.append(f"    row (y={y}, z={z}): {nm[0]} {a:02x} -> {nm[1]} {b:02x}")
    return "\n".join(lines)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--width", type=int, default=1600)
    ap.add_argument("--rounds", type=int, default=2)
    ap.add_argument("--mode", choices=["DC", "LC"], default="DC")
    ap.add_argument("--sbox", choices=sorted(SBOXES), default="sm")
    ap.add_argument("--timeout", type=float, default=3600)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--upper", type=int, default=None)
    ap.add_argument("--log", action="store_true")
    args = ap.parse_args()
    S = SBOXES[args.sbox]
    tm = TrailModel(args.width, args.rounds, args.mode, S)
    tm.build()
    res = tm.solve(args.timeout, args.workers, args.upper, args.log)
    print(f"b={args.width} rounds={args.rounds} mode={args.mode} sbox={args.sbox} "
          f"status={res['status']} weight={res.get('weight')} lower_bound={res.get('bound')} time={res['time']:.1f}s")
    if "trail" in res:
        w = verify_trail(res["trail"], args.width, args.mode, S)
        print(f"  independent check: trail valid, weight {w}")
        print(fmt_trail(res["trail"], args.mode))
    sys.stdout.flush()

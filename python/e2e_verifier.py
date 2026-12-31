"""Pure-stdlib verifier for end-to-end Hadamard SLP price tables and witnesses.

1. Parses bit-packed integer tables directly from lean/*Prices.lean and verifies
   exact parity with data/e2e_prices.json.
2. Rebuilds all 6 state domains and transition sets from first principles and
   checks every leaf, merge, split, and root inequality in exact Python int.
3. Verifies all 16 SLP witnesses (8 main + 8 historical baselines) via BOTH
   forward integer vector evaluation AND reverse path expansion.
4. Runs 16 destructive negative controls confirming genuine rejection.
"""
import copy
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
DATA = ROOT / "data"
WIT = ROOT / "witnesses"


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def parse_packed_2(path, fn_name, bits):
    text = path.read_text()
    pat = re.compile(r"^\s*\|\s*(\d+),\s*(\d+)\s*=>\s*(\d+)\s*$", re.M)
    in_fn = False
    rows = {}
    for line in text.splitlines():
        if line.startswith(f"def {fn_name} "):
            in_fn = True
            continue
        if in_fn:
            if line.startswith("def ") or line.startswith("end "):
                break
            m = pat.match(line)
            if m:
                rows[(int(m.group(1)), int(m.group(2)))] = int(m.group(3))
    mask = (1 << bits) - 1

    def lookup(w, k, b):
        if w <= 1:
            return 0
        return (rows.get((w, b), 0) >> (bits * (k - 1))) & mask

    return lookup


def parse_packed_3(path, fn_name, bits, zero_first_is_zero=False):
    text = path.read_text()
    pat = re.compile(r"^\s*\|\s*(\d+),\s*(\d+),\s*(\d+)\s*=>\s*(\d+)\s*$", re.M)
    in_fn = False
    rows = {}
    for line in text.splitlines():
        if line.startswith(f"def {fn_name} "):
            in_fn = True
            continue
        if in_fn:
            if line.startswith("def ") or line.startswith("end "):
                break
            m = pat.match(line)
            if m:
                rows[(int(m.group(1)), int(m.group(2)), int(m.group(3)))] = int(m.group(4))
    mask = (1 << bits) - 1

    def lookup(a, k, b, c):
        if zero_first_is_zero and a == 0:
            return 0
        if not zero_first_is_zero and a <= 1:
            return 0
        return (rows.get((a, b, c), 0) >> (bits * (k - 1))) & mask

    return lookup


def forbidden_cap(n, forbidden_pairs):
    def cap(w):
        if w <= 1:
            return n
        ans = n
        for r, c in forbidden_pairs:
            if w >= c:
                ans = min(ans, r - 1)
            if w >= r:
                ans = min(ans, c - 1)
        return max(1, ans)

    return cap


def verify_standard_e(name, n, max_e, forbidden_pairs, price_fn, unit, target_lb, json_entries, max_row_e=1):
    cap = forbidden_cap(n, forbidden_pairs)
    max_w = n + 2 * max_row_e
    max_k = cap(2) + max_e
    states = set()
    for w in range(1, max_w + 1):
        for k in range(1, max_k + 1):
            for b in range(min(max_e, k, w) + 1):
                if w == 1 or (k <= cap(w) + b and (k == 1 or w <= cap(k) + b)):
                    states.add((w, k, b))
    jmap = {(r[0], r[1], r[2]): r[3] for r in json_entries}
    require(set(jmap.keys()) == states, f"{name}: domain mismatch ({len(jmap)} vs {len(states)})")
    for w, k, b in states:
        v = price_fn(w, k, b)
        require(v == jmap[(w, k, b)], f"{name}: lean/json mismatch at {(w, k, b)}")
        require(v >= 0, f"{name}: negative price")
        if w == 1:
            require(v == 0, f"{name}: nonzero leaf at {(w, k, b)}")
    merges = splits = 0
    for w, k, b in sorted(states):
        if w == 1:
            continue
        p = price_fn(w, k, b)
        for a in range(1, w):
            for e in range(b + 1):
                if (a, k, e) in states and (w - a, k, b - e) in states:
                    splits += 1
                    require(p <= unit + price_fn(a, k, e) + price_fn(w - a, k, b - e),
                            f"{name}: split failed {(w, k, b)}")
        for i in range(1, k):
            for e in range(b + 1):
                if (w, i, e) in states and (w, k - i, b - e) in states:
                    merges += 1
                    require(price_fn(w, i, e) + price_fn(w, k - i, b - e) <= p,
                            f"{name}: merge failed {(w, k, b)}")
    for e_sum in range(max_e + 1):
        tot = (n - e_sum) * price_fn(n, 1, 0) + e_sum * price_fn(n + 2, 1, 1)
        require(tot > (target_lb - 1) * unit, f"{name}: root failed for e={e_sum}: {tot}")
    return {
        "states": len(states),
        "splits": splits,
        "merges": merges,
        "unit": unit,
        "clean_root": price_fn(n, 1, 0),
        "dirty_root": price_fn(n + 2, 1, 1),
        "min_lb": target_lb,
    }


def verify_samecol(price_fn, unit, json_entries):
    cap = forbidden_cap(20, [(11, 2), (6, 3), (5, 4)])
    states = set()
    for w in range(1, 23):
        for k in range(1, 13):
            for b in range(3):
                for dup in range(3):
                    if w == 1:
                        if dup == 0 and b <= k:
                            states.add((w, k, b, 0))
                        continue
                    if b > k:
                        continue
                    if dup == 0:
                        if k <= cap(w) + b and (k == 1 or w <= cap(k) + b):
                            states.add((w, k, b, 0))
                    else:
                        if k <= 2 and 1 + dup <= w and (dup != 2 or k <= b) and (k != 2 or w <= 11 + dup):
                            states.add((w, k, b, dup))
    jmap = {(r[0], r[1], r[2], r[3]): r[4] for r in json_entries}
    require(set(jmap.keys()) == states, f"samecol: domain mismatch {len(jmap)} vs {len(states)}")
    for st in states:
        v = price_fn(*st)
        require(v == jmap[st], f"samecol: lean/json mismatch at {st}")
        require(v >= 0, "samecol: negative")
        if st[0] == 1:
            require(v == 0, "samecol: nonzero leaf")
    dup_splits = {0: [(0, 0)], 1: [(1, 0), (0, 1), (0, 0)], 2: [(2, 0), (0, 2), (1, 0), (0, 1)]}
    merges = splits = 0
    for w, k, b, dup in sorted(states):
        if w == 1:
            continue
        p = price_fn(w, k, b, dup)
        for a in range(1, w):
            for e in range(b + 1):
                for d1, d2 in dup_splits[dup]:
                    if (a, k, e, d1) in states and (w - a, k, b - e, d2) in states:
                        splits += 1
                        require(p <= unit + price_fn(a, k, e, d1) + price_fn(w - a, k, b - e, d2),
                                f"samecol split fail {(w, k, b, dup)}")
        for i in range(1, k):
            for e in range(b + 1):
                if (w, i, e, dup) in states and (w, k - i, b - e, dup) in states:
                    merges += 1
                    require(price_fn(w, i, e, dup) + price_fn(w, k - i, b - e, dup) <= p,
                            f"samecol merge fail {(w, k, b, dup)}")
    for e_sum in (0, 1, 2):
        tot = (20 - e_sum) * price_fn(20, 1, 0, 0) + e_sum * price_fn(22, 1, 1, 2)
        require(tot > 99 * unit, f"samecol root fail e={e_sum}: {tot}")
    return {
        "states": len(states),
        "splits": splits,
        "merges": merges,
        "unit": unit,
        "clean_root": price_fn(20, 1, 0, 0),
        "dirty_root": price_fn(22, 1, 1, 2),
        "tot_e2": 18 * price_fn(20, 1, 0, 0) + 2 * price_fn(22, 1, 1, 2),
        "min_lb": 100,
    }


def verify_singlecell(name, price_fn, unit, forbid_pure, json_entries):
    cap = forbidden_cap(20, [(11, 2), (6, 3), (5, 4)])
    leaf = (0, 0, 0, 0)
    states = {leaf}
    for wo in range(1, 20):
        for k in range(1, 13):
            for cp in range(3):
                for cn in range(2):
                    if wo == 1 and cp == 0 and cn == 0:
                        continue
                    if k == 1:
                        states.add((wo, 1, cp, cn))
                    elif cp + cn <= 1:
                        w = wo + cp + cn
                        if k <= cap(w) + cn and w <= cap(k) + cn:
                            states.add((wo, k, cp, cn))
    jmap = {(r[0], r[1], r[2], r[3]): r[4] for r in json_entries}
    require(set(jmap.keys()) == states, f"{name}: domain mismatch {len(jmap)} vs {len(states)}")
    for st in states:
        v = price_fn(*st)
        require(v == jmap[st], f"{name}: lean/json mismatch at {st}")
        require(v >= 0, f"{name}: negative")
    require(price_fn(0, 1, 0, 0) == 0 and price_fn(1, 1, 0, 0) == 0, f"{name}: leaf nonzero")

    def norm(wo, k, cp, cn):
        if wo == 0:
            return leaf
        if wo == 1 and cp == 0 and cn == 0:
            return leaf
        return (wo, k, cp, cn)

    cp_k1 = {0: [(0, 0)], 1: [(1, 0), (0, 1)], 2: [(2, 0), (0, 2), (1, 1), (2, 1), (1, 2), (2, 2)]}
    cn_k1 = {0: [(0, 0)], 1: [(1, 0), (0, 1), (1, 1)]}
    merges = splits = 0
    for wo, k, cp, cn in sorted(states):
        if wo == 0:
            continue
        p = price_fn(wo, k, cp, cn)
        for wo1 in range(wo + 1):
            wo2 = wo - wo1
            if k == 1:
                p_opts = cp_k1[cp]
                n_opts = cn_k1[cn]
            else:
                p_opts = [(p1, cp - p1) for p1 in range(cp + 1)]
                n_opts = [(n1, cn - n1) for n1 in range(cn + 1)]
            for p1, p2 in p_opts:
                for n1, n2 in n_opts:
                    if wo1 + p1 + n1 == 0 or wo2 + p2 + n2 == 0:
                        continue
                    if forbid_pure:
                        if wo1 == 0 and not ((p1 == 1 and n1 == 0 and n2 == cn) or (p1 == 0 and n1 == 1 and p2 == cp)):
                            continue
                        if wo2 == 0 and not ((p2 == 1 and n2 == 0 and n1 == cn) or (p2 == 0 and n2 == 1 and p1 == cp)):
                            continue
                    c1 = norm(wo1, k, p1, n1)
                    c2 = norm(wo2, k, p2, n2)
                    if c1 in states and c2 in states:
                        splits += 1
                        require(p <= unit + price_fn(*c1) + price_fn(*c2), f"{name}: split fail {(wo, k, cp, cn)}")
        if k >= 2:
            for k1 in range(1, k):
                k2 = k - k1
                if (cp, cn) == (0, 0):
                    m_opts = [((0, 0), (0, 0))]
                elif (cp, cn) == (1, 0):
                    m_opts = [((1, 0), (1, 0))]
                else:
                    m_opts = [((1, 0), (0, 1)), ((0, 1), (1, 0))]
                for (p1, n1), (p2, n2) in m_opts:
                    if (wo, k1, p1, n1) in states and (wo, k2, p2, n2) in states:
                        merges += 1
                        require(price_fn(wo, k1, p1, n1) + price_fn(wo, k2, p2, n2) <= p,
                                f"{name}: merge fail {(wo, k, cp, cn)}")
    tot = 19 * price_fn(19, 1, 1, 0) + price_fn(19, 1, 2, 1)
    if forbid_pure:
        require(tot > 100 * unit, f"{name}: root fail {tot} <= {100 * unit}")
    else:
        require(tot + unit > 100 * unit, f"{name}: root+pure fail {tot + unit} <= {100 * unit}")
    return {
        "states": len(states),
        "splits": splits,
        "merges": merges,
        "unit": unit,
        "clean_root": price_fn(19, 1, 1, 0),
        "dirty_root": price_fn(19, 1, 2, 1),
        "tot": tot,
        "min_lb": 101,
    }


def check_hadamard(M):
    n = len(M)
    require(n > 0 and all(len(row) == n for row in M), "matrix shape")
    for i in range(n):
        for j in range(n):
            require(type(M[i][j]) is int and M[i][j] in (-1, 1), "non +/-1 entry")
    for i in range(n):
        for k in range(n):
            dot = sum(M[i][j] * M[k][j] for j in range(n))
            require(dot == (n if i == k else 0), f"row orthogonality {(i, k)}")
    for j in range(n):
        for k in range(n):
            dot = sum(M[i][j] * M[i][k] for i in range(n))
            require(dot == (n if j == k else 0), f"col orthogonality {(j, k)}")


def verify_slp(matrix, gates, outputs, op_first=False):
    check_hadamard(matrix)
    n = len(matrix)
    require(type(gates) is list and type(outputs) is list and len(outputs) == n, "slp shape")
    wires = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    depths = [0] * n
    norm_gates = []
    for idx, g in enumerate(gates):
        require(type(g) is list and len(g) == 3, f"gate {idx} shape")
        if op_first:
            op, a, b = g
        else:
            a, op, b = g
        require(type(a) is int and type(b) is int and op in ("+", "-"), f"gate {idx} format")
        require(0 <= a < len(wires) and 0 <= b < len(wires), f"gate {idx} ref")
        norm_gates.append((a, op, b))
        if op == "+":
            wires.append([wires[a][j] + wires[b][j] for j in range(n)])
        else:
            wires.append([wires[a][j] - wires[b][j] for j in range(n)])
        depths.append(max(depths[a], depths[b]) + 1)
    for i, o in enumerate(outputs):
        require(type(o) is int and 0 <= o < len(wires), f"output {i} ref")
        require(wires[o] == matrix[i], f"forward row {i} mismatch")

    memo = {}

    def rev_counts(node):
        if node in memo:
            return memo[node]
        if node < n:
            vec = [[0, 0] for _ in range(n)]
            vec[node][0] = 1
            memo[node] = vec
            return vec
        a, op, b = norm_gates[node - n]
        va, vb = rev_counts(a), rev_counts(b)
        if op == "+":
            vec = [[va[j][0] + vb[j][0], va[j][1] + vb[j][1]] for j in range(n)]
        else:
            vec = [[va[j][0] + vb[j][1], va[j][1] + vb[j][0]] for j in range(n)]
        memo[node] = vec
        return vec

    errors = []
    row_err = [0] * n
    col_err = [0] * n
    for i, o in enumerate(outputs):
        rc = rev_counts(o)
        for j in range(n):
            pos, neg = rc[j]
            require(pos - neg == matrix[i][j], f"reverse row {i} col {j} mismatch")
            wrong = neg if matrix[i][j] == 1 else pos
            if wrong > 0:
                errors.append((i, j, wrong))
                row_err[i] += wrong
                col_err[j] += wrong
    return {
        "n": n,
        "gates": len(norm_gates),
        "depth": max(depths[o] for o in outputs),
        "total_E": sum(w for _, _, w in errors),
        "max_row_E": max(row_err),
        "max_col_E": max(col_err),
        "errors": errors,
    }


def load_sign_txt(path):
    return [
        [1 if c == "+" else -1 for c in line.strip()]
        for line in path.read_text().splitlines()
        if line.strip()
    ]


def build_paley36_matrix():
    def chi(x):
        x %= 17
        return 0 if x == 0 else (1 if pow(x, 8, 17) == 1 else -1)

    C = [[0] * 18 for _ in range(18)]
    for i in range(1, 18):
        C[0][i] = C[i][0] = 1
    for i in range(17):
        for j in range(17):
            C[i + 1][j + 1] = chi(j - i)
    F = [[1, 1], [1, -1]]
    D = [[1, -1], [-1, -1]]
    H = [[0] * 36 for _ in range(36)]
    for i in range(18):
        for j in range(18):
            for a in range(2):
                for b in range(2):
                    H[2 * i + a][2 * j + b] = C[i][j] * F[a][b] + (D[a][b] if i == j else 0)
    return H


def run_all():
    prices_json = json.loads((DATA / "e2e_prices.json").read_text())
    p_scat = parse_packed_2(LEAN / "H20ScatteredPrices.lean", "packed", 10)
    p_sc = parse_packed_3(LEAN / "H20SameColPrices.lean", "packed", 8, zero_first_is_zero=False)
    p_cellA = parse_packed_3(LEAN / "H20SingleCellPrices.lean", "packedA", 8, zero_first_is_zero=True)
    p_cellB = parse_packed_3(LEAN / "H20SingleCellPrices.lean", "packedB", 8, zero_first_is_zero=True)
    p_h28 = parse_packed_2(LEAN / "H28Prices.lean", "packed", 12)
    p_h36 = parse_packed_2(LEAN / "H36Prices.lean", "packed", 12)

    tables = {
        "h20_scattered": verify_standard_e("h20_scattered", 20, 2, [(11, 2), (6, 3), (5, 4)], p_scat, 60, 100, prices_json["h20_scattered"]["entries"]),
        "h20_samecol": verify_samecol(p_sc, 12, prices_json["h20_samecol"]["entries"]),
        "h20_singlecell_A": verify_singlecell("h20_singlecell_A", p_cellA, 24, False, prices_json["h20_singlecell_A"]["entries"]),
        "h20_singlecell_B": verify_singlecell("h20_singlecell_B", p_cellB, 12, True, prices_json["h20_singlecell_B"]["entries"]),
        "h28_e1": verify_standard_e("h28_e1", 28, 1, [(15, 2), (8, 3), (7, 4), (5, 5)], p_h28, 240, 157, prices_json["h28_e1"]["entries"]),
        "h36_e1": verify_standard_e("h36_e1", 36, 1, [(19, 2), (10, 3), (9, 4), (7, 5)], p_h36, 360, 213, prices_json["h36_e1"]["entries"]),
    }

    expected = {
        "h20_100_e0.json": (20, 100, 0, []),
        "h20_104_samecol.json": (20, 104, 2, [(0, 0, 1), (1, 0, 1)]),
        "h20_104_samerow.json": (20, 104, 2, [(0, 0, 1), (0, 1, 1)]),
        "h20_102_cell_m1.json": (20, 102, 1, [(0, 0, 1)]),
        "h20_104_cell_m2.json": (20, 104, 2, [(0, 0, 2)]),
        "h20_106_cell_m3.json": (20, 106, 3, [(0, 0, 3)]),
        "dao28_48bf_178.json": (28, 178, 0, []),
        "paley36_64bf_248.json": (36, 248, 0, []),
    }
    witness_reports = {}
    for fname, (n, g_exp, e_exp, errs_exp) in expected.items():
        d = json.loads((WIT / fname).read_text())
        st = verify_slp(d["matrix"], d["gates"], d["outputs"], op_first=False)
        require(st["n"] == n and st["gates"] == g_exp and st["total_E"] == e_exp, f"witness mismatch {fname}: {st}")
        require(st["errors"] == errs_exp, f"errors mismatch {fname}: {st['errors']}")
        witness_reports[fname] = st

    w100 = json.loads((WIT / "h20_100_e0.json").read_text())
    H20 = load_sign_txt(DATA / "dao20_matrix.txt")
    H20T = [list(col) for col in zip(*H20)]
    H28 = load_sign_txt(DATA / "dao28_matrix.txt")
    H36 = build_paley36_matrix()
    hist = {}
    for fname, mat, g_exp, d_exp, op_first in [
        ("hist_h20_f100.json", H20, 100, 5, True),
        ("hist_h20_t100.json", H20T, 100, 5, True),
        ("hist_h20_100.json", None, 100, None, False),
        ("hist_h20_102.json", None, 102, None, False),
        ("hist_h20_104.json", None, 104, None, False),
        ("hist_dao28_178_d6.json", H28, 178, 6, True),
        ("hist_dao28_180_d5.json", H28, 180, 5, True),
        ("hist_paley36_248_d6.json", H36, 248, 6, True),
    ]:
        d = json.loads((WIT / fname).read_text())
        m = d["matrix"] if mat is None else mat
        glist = d["gates"] if "gates" in d else d["ops"]
        st = verify_slp(m, glist, d["outputs"], op_first=op_first)
        require(st["gates"] == g_exp and st["total_E"] in (0, 1, 2), f"hist fail {fname}")
        if d_exp is not None:
            require(st["depth"] == d_exp, f"hist depth fail {fname}")
        hist[fname] = st

    # Check reflection butterfly fixed-point exclusions
    d28 = json.loads((WIT / "dao28_48bf_178.json").read_text())
    bf28 = {(min(a, b), max(a, b)) for a, _, b in d28["gates"][:24]}
    require((6, 20) not in bf28 and (13, 27) not in bf28 and len(bf28) == 12, "dao28 fixed-point butterfly check")
    p36 = json.loads((WIT / "paley36_64bf_248.json").read_text())
    bf36 = {(min(a, b), max(a, b)) for a, _, b in p36["gates"][:32]}
    require((0, 2) not in bf36 and (1, 3) not in bf36 and len(bf36) == 16, "paley36 fixed-point butterfly check")

    # 16 destructive negative controls
    neg_rejected = []

    def expect_fail(tag, fn):
        try:
            fn()
        except ValueError:
            neg_rejected.append(tag)
            return
        raise RuntimeError(f"negative control {tag} FAILED to reject!")

    expect_fail("e2e: scat_unit_59", lambda: verify_standard_e("x", 20, 2, [(11, 2), (6, 3), (5, 4)], p_scat, 59, 100, prices_json["h20_scattered"]["entries"]))
    expect_fail("e2e: scat_lb_101", lambda: verify_standard_e("x", 20, 2, [(11, 2), (6, 3), (5, 4)], p_scat, 60, 101, prices_json["h20_scattered"]["entries"]))
    expect_fail("e2e: samecol_unit_11", lambda: verify_samecol(p_sc, 11, prices_json["h20_samecol"]["entries"]))
    e_sc_bad = copy.deepcopy(prices_json["h20_samecol"]["entries"])
    e_sc_bad[-1][-1] += 1
    expect_fail("e2e: samecol_json_tamper", lambda: verify_samecol(p_sc, 12, e_sc_bad))
    expect_fail("e2e: samecol_leaf_nonzero", lambda: verify_samecol(lambda w, k, b, d: 1 if w == 1 else p_sc(w, k, b, d), 12, prices_json["h20_samecol"]["entries"]))
    expect_fail("e2e: cellA_unit_23", lambda: verify_singlecell("x", p_cellA, 23, False, prices_json["h20_singlecell_A"]["entries"]))
    expect_fail("e2e: cellB_unit_11", lambda: verify_singlecell("x", p_cellB, 11, True, prices_json["h20_singlecell_B"]["entries"]))
    expect_fail("e2e: cellB_allow_pure_gate", lambda: verify_singlecell("x", p_cellB, 12, False, prices_json["h20_singlecell_B"]["entries"]))
    expect_fail("e2e: h28_unit_239", lambda: verify_standard_e("x", 28, 1, [(15, 2), (8, 3), (7, 4), (5, 5)], p_h28, 239, 157, prices_json["h28_e1"]["entries"]))
    expect_fail("e2e: h36_unit_359", lambda: verify_standard_e("x", 36, 1, [(19, 2), (10, 3), (9, 4), (7, 5)], p_h36, 359, 213, prices_json["h36_e1"]["entries"]))

    def neg_sign():
        g = copy.deepcopy(w100["gates"]); g[0][1] = "-"
        verify_slp(w100["matrix"], g, w100["outputs"])

    def neg_entry():
        m = copy.deepcopy(w100["matrix"]); m[0][0] = -m[0][0]
        verify_slp(m, w100["gates"], w100["outputs"])

    def neg_fwd_ref():
        g = copy.deepcopy(w100["gates"]); g[0][0] = 20
        verify_slp(w100["matrix"], g, w100["outputs"])

    def neg_out_swap():
        o = copy.deepcopy(w100["outputs"]); o[0], o[1] = o[1], o[0]
        verify_slp(w100["matrix"], w100["gates"], o)

    def neg_hidden_mul():
        g = copy.deepcopy(w100["gates"]); g[0][1] = "*"
        verify_slp(w100["matrix"], g, w100["outputs"])

    def neg_non_had():
        m = copy.deepcopy(w100["matrix"]); m[0] = m[1][:]
        verify_slp(m, w100["gates"], w100["outputs"])

    expect_fail("e2e: wit_sign_flip", neg_sign)
    expect_fail("e2e: wit_entry_corrupt", neg_entry)
    expect_fail("e2e: wit_forward_ref", neg_fwd_ref)
    expect_fail("e2e: wit_output_swap", neg_out_swap)
    expect_fail("e2e: wit_hidden_mul", neg_hidden_mul)
    expect_fail("e2e: wit_non_hadamard", neg_non_had)

    return {
        "tables": tables,
        "witness_count": len(witness_reports),
        "historical_count": len(hist),
        "negative_controls": neg_rejected,
    }


if __name__ == "__main__":
    print(json.dumps(run_all(), indent=2))

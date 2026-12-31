"""Pure-stdlib verifier for full two-sided butterfly pairing bounds (H28 & H36).

Compiles cpp/cut.cc in a temporary directory and cross-checks two independent
complete enumerations (row-first C++17 DFS vs column-first Python parity DFS):
- Dao H28: 21 feasible pairings matching the 7x3 reflection family (178 / 180 d5).
- Paley II H36: 2,907 feasible pairings, 4 signed symmetries + transpose spanning
  forest ([[295, 153], [0, 2448], [8, 306]]), dual rectangle catalogs and cell
  packing certificates (cut 0 -> >= 249, cut 8 -> >= 248, cut 295 -> >= 248).
- Stage checks on the three historical equality programs.
- 5 destructive negative controls.
"""
from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
CPP = ROOT / "cpp"
WIT = ROOT / "witnesses"


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def load_dao28():
    return [
        [1 if c == "+" else -1 for c in line.strip()]
        for line in (DATA / "dao28_matrix.txt").read_text().splitlines()
        if line.strip()
    ]


def build_paley36():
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


def run_cpp_cut(exe, matrix):
    n = len(matrix)
    inp = f"{n}\n" + "\n".join(" ".join(str(x) for x in row) for row in matrix) + "\n"
    cp = subprocess.run([str(exe)], input=inp, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=60)
    require(cp.returncode == 0, f"cut.cc failed rc={cp.returncode}: {cp.stderr[:200]}")
    visits, odd, completions, total, stop = map(int, cp.stderr.strip().split())
    require(stop == 0, "cut.cc hit cap/stop")
    pairs = []
    half = n // 2
    for line in cp.stdout.splitlines():
        nums = list(map(int, line.split()))
        require(len(nums) == 2 * n, "cut.cc output width")
        rows = sorted([sorted([nums[2 * k], nums[2 * k + 1]]) for k in range(half)])
        cols = sorted([sorted([nums[n + 2 * k], nums[n + 2 * k + 1]]) for k in range(half)])
        pairs.append([rows, cols])
    pairs.sort()
    require(len(pairs) == total, "cut.cc count mismatch")
    return pairs, visits, completions


def matchings(bins):
    if not bins:
        yield ()
        return
    a, *rest = bins[0]
    for j, b in enumerate(rest):
        pieces = (rest[:j] + rest[j + 1:],) if len(rest) > 1 else ()
        for m in matchings(pieces + bins[1:]):
            yield ((a, b),) + m


def twin_enum(matrix):
    n = len(matrix)
    codes = [sum((v == -1) << i for i, v in enumerate(col)) for col in zip(*matrix)]
    stats = Counter()
    answers = []

    def take(rem, gs, pairs):
        stats["nodes"] += 1
        if not rem:
            bins = tuple(tuple(j for j in range(n) if t >> j & 1) for t in gs)
            for rows in matchings(bins):
                answers.append([[list(e) for e in sorted(rows)], [list(e) for e in sorted(pairs)]])
            return
        by = {}
        for c in rem:
            bitset = codes[c]
            tag = tuple((bitset & t).bit_count() % 2 for t in gs)
            by.setdefault(tag, []).append(c)
        if any(len(v) % 2 for v in by.values()):
            stats["odd"] += 1
            return
        a, *choices = min(by.values(), key=lambda v: (len(v), -v[-1]))
        for b in choices:
            m = codes[a] ^ codes[b]
            bins = [t for g in gs for t in (g & m, g & ~m) if t]
            require(all(t.bit_count() % 2 == 0 for t in bins), "odd bin")
            take(tuple(v for v in rem if v != a and v != b), bins, pairs + [tuple(sorted((a, b)))])

    take(tuple(range(n)), [(1 << n) - 1], [])
    return sorted(answers), stats["nodes"]


def matching_check(p, n):
    require(
        len(p) == n // 2
        and sorted(x for t in p for x in t) == list(range(n))
        and all(len(t) == 2 and t[0] < t[1] for t in p)
        and sorted(p) == p,
        "perfect matching",
    )


def transform(m, p):
    n = len(m)
    rows, cols = p
    matching_check(rows, n)
    matching_check(cols, n)
    mid = [[0] * n for _ in range(n)]
    for i, (a, b) in enumerate(rows):
        for j, (c, d) in enumerate(cols):
            x, y, z, u = m[a][c], m[a][d], m[b][c], m[b][d]
            require(x * u == y * z, "rank")
            mid[2 * i + (x != z)][2 * j + (x != y)] = x
    require(all(sum(map(abs, row)) == n // 4 for row in mid), "weight")
    return mid


def partition(w):
    n = len(w)
    cols = [{j for j, x in enumerate(row) if x} for row in w]
    left = set(range(n))
    groups = []
    while left:
        todo = [min(left)]
        seen = set()
        while todo:
            i = todo.pop()
            if i in left:
                left.remove(i)
                seen.add(i)
                todo.extend(j for j in left if cols[i] & cols[j])
        support = set.union(*(cols[i] for i in seen))
        require(len(seen) == len(support), "unbalanced block")
        groups.append([[w[i][j] for j in sorted(support)] for i in sorted(seen)])
    return sorted(groups, key=len)


def reflection28(c, r, d):
    def pairs(q):
        def other(i):
            b, x = divmod(i, 7)
            return (b ^ q) * 7 + x if x == c else 7 * b + (2 * c - x) % 7

        return [[k, other(k)] for k in range(28) if k < other(k)]

    return [pairs(r), pairs(d)]


def check28(pairs):
    expected = [reflection28(c, r, d) for c in range(7) for r, d in ((1, 2), (2, 3), (3, 1))]
    require(sorted(pairs) == sorted(expected), "reflection list")
    return len(pairs)


def ref_cut_36():
    p = [[0, 2], [1, 3]] + [[i, 38 - i + 2 * (i % 2)] for i in range(4, 20)]
    return [p, p]


def actions36():
    def signed(permutation, sign, flip=False):
        return [(2 * permutation(i // 2) + ((i % 2) ^ int(flip)), sign(i // 2, i % 2)) for i in range(36)]

    keep = lambda x: x
    one = lambda x, t: 1
    move = lambda x: 1 + x % 17 if x else 0
    scale = lambda x: 1 + (3 * (x - 1)) % 17 if x else 0
    inv = lambda x: 1 - x if x < 2 else 1 + pow(x - 1, -1, 17)
    chi = lambda x, t: 1 if x < 2 or pow(x - 1, 8, 17) == 1 else -1
    bit = lambda x, t: 1 - 2 * t
    return [
        (signed(move, one), signed(move, one)),
        (signed(inv, chi), signed(inv, chi)),
        (signed(scale, lambda x, t: bit(x, t) if x else -bit(x, t)), signed(scale, lambda x, t: -1 if x else 1, True)),
        (signed(keep, bit, True), signed(keep, lambda x, t: 2 * t - 1, True)),
    ]


def check_symmetry36(m):
    ops = actions36()
    for perm in ops:
        for side in perm:
            require(sorted(x for x, _ in side) == list(range(36)) and all(s in (-1, 1) for _, s in side), "bijection")
        for i, (x, a) in enumerate(perm[0]):
            for j, (y, b) in enumerate(perm[1]):
                require(m[i][j] == a * b * m[x][y], "matrix symmetry")
    require(m == list(map(list, zip(*m))), "symmetric")
    return len(ops)


def pkey(p):
    return tuple(tuple(tuple(edge) for edge in matching) for matching in p)


def transport(p, action, ops):
    if action == 4:
        return pkey(p[::-1])
    return tuple(
        tuple(sorted(tuple(sorted((perm[i][0], perm[j][0]))) for i, j in side))
        for side, perm in zip(p, ops[action])
    )


def build_forest(pairs, first, ops):
    lookup = {pkey(p): i for i, p in enumerate(pairs)}
    records = []
    roots = []
    covered = set()
    for root in [lookup[pkey(first)], *range(len(pairs))]:
        if root in covered:
            continue
        order = [root]
        covered.add(root)
        records.append([root, -1, -1])
        for u in order:
            for h in range(5):
                v = lookup[transport(pairs[u], h, ops)]
                if v not in covered:
                    records.append([v, u, h])
                    covered.add(v)
                    order.append(v)
        roots.append([root, len(order)])
    return {"steps": records, "classes": roots}


def validate_forest(pairs, cert, ops):
    seen = {}
    for i, p, a in cert["steps"]:
        require(i not in seen and 0 <= i < len(pairs), "index")
        if p == -1 and a == -1:
            seen[i] = i
        elif p in seen and a in range(5) and pkey(pairs[i]) == transport(pairs[p], a, ops):
            seen[i] = seen[p]
        else:
            raise ValueError("transport")
    groups = [[i, c] for i, c in Counter(seen.values()).items()]
    require(len(seen) == len(pairs) and groups == cert["classes"], "coverage")
    return groups


def catalogue_gen(w):
    n = len(w)
    items = {}
    for trans, t in enumerate((w, list(zip(*w)))):
        def line(i, cols):
            return sum(1 << (n * j + i if trans else i * n + j) for j in cols)

        for i, h in combinations(range(n), 2):
            for sig in (-1, 1):
                cols = [j for j in range(n) if t[i][j] * t[h][j] == sig]
                require(len(cols) <= 4, "wide")
                for size in range(2, len(cols) + 1):
                    for group in combinations(cols, size):
                        main = line(i, group) | line(h, group)

                        def emit(mask, val):
                            require(mask not in items or items[mask] == val, "ambiguous")
                            items[mask] = val

                        emit(main, size - 1)
                        if size < 3:
                            continue
                        opts = []
                        for a, b in combinations(group, 2):
                            hits = [j for j in range(n) if j not in (i, h) and t[j][a] * t[j][b] == t[i][a] * t[i][b]]
                            require(size != 4 or len(hits) <= 1, "quad with four users")
                            for j in hits:
                                require(sum(t[i][k] * t[j][k] == t[i][a] * t[j][a] for k in group) < 3, "three by three")
                                opts.append(((a, b), j))
                                emit(main | line(j, (a, b)), size)
                        for (u, j), (v, l) in combinations(opts, 2):
                            if not set(u) & set(v):
                                emit(main | line(j, u) | line(l, v), size + 1)
    return dict(sorted(items.items()))


def rectangle_catalog(w):
    n = len(w)
    out = {}

    def add(intersection, amount):
        m = sum(1 << (a * n + b) for a, b in set(intersection))
        require(m not in out or out[m] == amount, "different reward")
        out[m] = amount

    for flip, rows in enumerate((w, list(zip(*w)))):
        def pos(i, j):
            return (j, i) if flip else (i, j)

        hits = defaultdict(set)
        for i, x in enumerate(rows):
            active = [j for j, t in enumerate(x) if t]
            require(len(active) == 9 and all(t in (-1, 0, 1) for t in x), "weight")
            for k in range(2, 6):
                for cols in combinations(active, k):
                    sign = tuple(x[cols[0]] * x[j] for j in cols)
                    hits[cols, sign].add(i)
        for (cols, _), users in list(hits.items()):
            if len(users) < 2:
                continue
            k = len(cols)
            require(k <= 4 and len(users) <= 4 and (k == 2 or len(users) == 2), "forbidden rectangle")
            for active in combinations(sorted(users), 2):
                base = [pos(i, j) for i in active for j in cols]
                add(base, k - 1)
                if k == 2:
                    continue
                x = rows[active[0]]
                choices = []
                for a, b in combinations(cols, 2):
                    extras = hits[(a, b), (1, x[a] * x[b])] - set(active)
                    require(k != 4 or len(extras) <= 1, "overfull internal pair")
                    for h in extras:
                        ext = [pos(h, a), pos(h, b)]
                        add(base + ext, k)
                        if k == 4:
                            choices.append(({a, b}, ext))
                for (p, r), (q, s) in combinations(choices, 2):
                    if p.isdisjoint(q):
                        add(base + r + s, k + 1)
    return out


def check_cover(w, rec):
    candidates = rectangle_catalog(w)
    require(candidates == catalogue_gen(w), "catalogue disagreement")
    require(len(candidates) == rec["count"] and len(w) == rec["size"], "size")
    (level, cells, amount, unit), = rec["levels"]
    require(level == 0 and cells == 9 * len(w) and unit > 0 and all(type(v) is int for v in (level, cells, amount, unit)), "cell dual")
    values = {}
    for (kind, i), price in rec["prices"]:
        a, b = divmod(i, len(w))
        require(kind == "cell" and type(i) is int and i >= 0 and a < len(w) and w[a][b] and type(price) is int and price > 0 and i not in values, "cell")
        values[i] = price
    for mask, benefit in candidates.items():
        payment = sum(values.get(i, 0) for i in range(mask.bit_length()) if mask >> i & 1)
        require(payment >= unit * benefit, "underpaid component")
    require(sum(values.values()) == amount, "amount")
    cap = amount // unit
    return {
        "n": len(w),
        "candidates": len(candidates),
        "amount": amount,
        "unit": unit,
        "total": str(Fraction(amount, unit)),
        "max_saving": cap,
        "min_gates": 8 * len(w) - cap,
    }


def check_stage(prog, matrix, allpairs):
    ops, out = prog["ops"], prog["outputs"]
    n, g = len(out), len(ops)
    require(sorted(out) == list(range(g, g + n)), "last layer")
    cols, rows, roots = [], [], []
    for j in range(0, n, 2):
        _, a, b = ops[j]
        require(ops[j:j + 2] == [["+", a, b], ["-", a, b]] and a < b < n, "first butterfly")
        cols.append([a, b])
        _, u, v = ops[g - n + j]
        require(ops[g - n + j:g - n + j + 2] == [["+", u, v], ["-", u, v]] and 2 * n <= min(u, v) <= max(u, v) < g, "last butterfly")
        rows.append([out.index(g + j), out.index(g + j + 1)])
        roots.extend([u, v])
    idx = allpairs.index([rows, cols])
    mid = transform(matrix, [rows, cols])
    vec = {n + j: {j: 1} for j in range(n)}
    height = {n + j: 0 for j in range(n)}
    for x in range(2 * n, g):
        sym, a, b = ops[x - n]
        require(a in vec and b in vec and not (vec[a].keys() & vec[b].keys()), "bypass or repetition")
        vec[x] = dict(vec[a])
        vec[x].update({j: v if sym == "+" else -v for j, v in vec[b].items()})
        height[x] = max(height[a], height[b]) + 1
    require([[vec[x].get(j, 0) for j in range(n)] for x in roots] == mid, "middle matrix")
    require(max(height.values()) + 2 == prog["cost"]["depth"] and prog["cost"]["A"] == g, "depth")
    return {"cut": idx, "first": n, "middle": g - 2 * n, "last": n, "total": g, "depth": prog["cost"]["depth"]}


def run_all():
    H28 = load_dao28()
    H36 = build_paley36()
    alt = json.loads((DATA / "paley36_packing_certs.json").read_text())

    # Positive control on 6x6 all-ones matrix (15*15 = 225 matchings)
    all1_pairs, all1_nodes = twin_enum([[1] * 6 for _ in range(6)])
    require(len(all1_pairs) == 225, "6x6 positive control")

    with tempfile.TemporaryDirectory() as td:
        exe = Path(td) / "cut"
        subprocess.run(
            ["g++", "-std=c++17", "-O2", "-Wall", "-Wextra", "-Werror", str(CPP / "cut.cc"), "-o", str(exe)],
            check=True,
            timeout=30,
        )
        p28_cpp, v28_cpp, _ = run_cpp_cut(exe, H28)
        p36_cpp, v36_cpp, _ = run_cpp_cut(exe, H36)

    p28_py, v28_py = twin_enum(H28)
    p36_py, v36_py = twin_enum(H36)
    require(p28_cpp == p28_py and len(p28_py) == 21, "H28 pairing mismatch")
    require(p36_cpp == p36_py and len(p36_py) == 2907, "H36 pairing mismatch")
    require(check28(p28_py) == 21, "H28 reflection universe mismatch")

    for p in p28_py:
        transform(H28, p)
    for p in p36_py:
        transform(H36, p)

    ops = actions36()
    require(check_symmetry36(H36) == 4, "H36 symmetry count")
    forest = build_forest(p36_py, ref_cut_36(), ops)
    groups = validate_forest(p36_py, forest, ops)
    require(groups == [[295, 153], [0, 2448], [8, 306]] and p36_py[295] == ref_cut_36(), "H36 forest classes")

    anchor = partition(transform(H36, p36_py[295]))
    whole, = partition(transform(H36, p36_py[0]))
    small, other = partition(transform(H36, p36_py[8]))
    require(small == anchor[0] and [len(x) for x in anchor] == [16, 20], "block identity")

    cov_full = check_cover(whole, alt["full"])
    cov_other = check_cover(other, alt["other"])
    require(cov_full["min_gates"] == 177 and cov_other["min_gates"] == 100, "packing min gates")

    # Stage checks on equality witnesses
    st_28_d6 = check_stage(json.loads((WIT / "hist_dao28_178_d6.json").read_text()), H28, p28_py)
    st_28_d5 = check_stage(json.loads((WIT / "hist_dao28_180_d5.json").read_text()), H28, p28_py)
    st_36_d6 = check_stage(json.loads((WIT / "hist_paley36_248_d6.json").read_text()), H36, p36_py)
    require(st_28_d6["total"] == 178 and st_28_d6["cut"] == 12, "w28_178 stage")
    require(st_28_d5["total"] == 180 and st_28_d5["cut"] == 12, "w28_180 stage")
    require(st_36_d6["total"] == 248 and st_36_d6["cut"] == 295, "p36_248 stage")

    # 5 destructive negative controls
    negs = []

    def reject(name, fn, expected):
        try:
            fn()
        except ValueError as e:
            require(str(e) == expected, f"{name}: got '{e}' expected '{expected}'")
            negs.append(name)
        else:
            raise RuntimeError(f"negative control {name} FAILED to reject")

    b_lost = deepcopy(forest); b_lost["steps"].pop()
    reject("pairing: lost cut in spanning forest", lambda: validate_forest(p36_py, b_lost, ops), "coverage")
    b_cyc = deepcopy(forest); b_cyc["steps"][1][1] = b_cyc["steps"][1][0]
    reject("pairing: cyclic transport in forest", lambda: validate_forest(p36_py, b_cyc, ops), "transport")
    b_match = deepcopy(p36_py[0]); b_match[0][0][0] = b_match[0][0][1]
    reject("pairing: invalid matching in transform", lambda: transform(H36, b_match), "perfect matching")
    b_full = deepcopy(alt["full"]); b_full["levels"][0][-1] *= 2
    reject("pairing: underpay full 36-block", lambda: check_cover(whole, b_full), "underpaid component")
    b_oth = deepcopy(alt["other"]); b_oth["levels"][0][-1] *= 2
    reject("pairing: underpay other 20-block", lambda: check_cover(other, b_oth), "underpaid component")

    return {
        "h28_pairings": len(p28_py),
        "h28_nodes": {"cpp": v28_cpp, "py": v28_py},
        "h36_pairings": len(p36_py),
        "h36_nodes": {"cpp": v36_cpp, "py": v36_py},
        "h36_forest": groups,
        "h36_full": cov_full,
        "h36_other": cov_other,
        "h36_lower_by_rep": {"295": 248, "0": 72 + cov_full["min_gates"], "8": 72 + 76 + cov_other["min_gates"]},
        "stages": {"dao28_178_d6": st_28_d6, "dao28_180_d5": st_28_d5, "paley36_248_d6": st_36_d6},
        "negative_controls": negs,
    }


if __name__ == "__main__":
    print(json.dumps(run_all(), indent=2))

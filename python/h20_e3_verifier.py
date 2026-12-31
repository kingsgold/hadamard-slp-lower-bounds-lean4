"""Pure-stdlib verifier for order-20 Hadamard E <= 3 (11 classes) certificates.

Checks:
1. Complete orbit classification of 9 + 45 + 165 = 219 error multisets on 3x3
   into 11 canonical classes.
2. Exact 6-tuple path-rectangle dual certificates (including compact3..20 and any).
3. Labelled 3-cell refinements for star and corner classes.
4. Gate-by-gate telescoping price traces across real circuits (43 traces total).
5. 8 destructive negative controls.
"""
from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
WIT = ROOT / "witnesses"


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def capacity(k):
    return min([20] + [limit - 1 for size, limit in [(2, 11), (3, 6), (4, 5), (5, 4), (6, 3), (11, 2)] if k >= size])


def geom(h, w, b):
    return min(h, w) < 2 or (h - b <= capacity(w) and w - b <= capacity(h))


def colored():
    for k, w in product(range(1, 14), range(1, 23)):
        for i, j in product(range(min(k, 5) + 1), range(min(w, 5) + 1)):
            if k - i > 17 or w - j > 17:
                continue
            for t in range(4):
                if min(k, w) > 1:
                    if not max(0, i + j - 3) <= t <= min(i, j):
                        continue
                else:
                    a, c = (i, j) if k == 1 else (j, i)
                    if (not a and (t or c > 3)) or (a and not t <= c <= t + 2):
                        continue
                for b in range(t + 1):
                    if min(k, w) == 1 and (t > b + 2 or b > 1):
                        continue
                    if geom(k, w, b):
                        yield k, w, i, j, t, b


def compact(L):
    for k, w in product(range(1, 14), range(1, 23)):
        for b in range(min(k, w, L) + 1):
            if not geom(k, w, b):
                continue
            if min(k, w) == 1:
                for t in range(b, 3 + b):
                    if max(k, w) <= max(20, 19 + t):
                        yield k, w, 0, 0, t, b
            elif max(k, w) <= (12 if min(k, w) == 2 else 8):
                for t in range(b, min(k, w, L) + 1):
                    yield k, w, 0, 0, t, b


def digits(options, full):
    return sum(x * (12**i if full else 1) for i, x in enumerate(options))


def masked(m, full):
    r, c = len(m), len(m[0])

    def multiplicities(rows):
        return product(*(range(2 + 2 * max(row)) for row in rows))

    allkeys = set()
    for a, b in product(multiplicities(m), multiplicities(list(zip(*m)))):
        t = low = high = 0
        feasible = True
        for i, j in product(range(r), range(c)):
            count = a[i] * b[j]
            e = m[i][j]
            if count > 1 + 2 * e:
                feasible = False
                break
            low += max(0, count - (1 + e))
            high += min(e, count)
            if e:
                t += count
        if not feasible:
            continue
        for u in range(1 if max(b) >= 2 else 21 - r):
            h = u + sum(a)
            for v in range(1 if max(a) >= 2 else 21 - c):
                w = v + sum(b)
                if not h * w:
                    continue
                if w == 1 and h > 20 + 2 * max(map(sum, zip(*m))):
                    continue
                H = u + sum(x > 0 for x in a)
                W = v + sum(x > 0 for x in b)
                for errors in range(low, high + 1):
                    if geom(H, W, errors):
                        allkeys.add((h, w, digits(a, full), digits(b, full), t, errors))
    return allkeys


def output(m, full):
    count = len(m[0])
    a = [(1, 20, 0, digits([1] * count, full), 0, 0)]
    for i, row in enumerate(m):
        width = [1 + 2 * v for v in row]
        hits = sum(x for x in width if x > 1)
        a.append((1, 20 - count + sum(width), 12**i if full else 1, digits(width, full), hits, sum(row)))
    return a


def transitions(keys):
    blocks = defaultdict(list)
    for x in keys:
        r, w, i, j, t, b = x
        blocks[0, r, i].append(x)
        blocks[1, w, j].append(x)
    for z in sorted(keys):
        r, w, i, j, t, b = z
        if w == 1:
            continue
        for x in blocks[0, r, i]:
            a, d, y, l, f, g = x
            if d >= w:
                continue
            h = (r, w - d, i, j - l, t - f, b - g)
            if x <= h and h in keys:
                yield 0, x, h, z
        for x in blocks[1, w, j]:
            a, d, y, l, f, g = x
            if a >= r:
                continue
            h = (r - a, w, i - y, j, t - f, b - g)
            if x <= h and h in keys:
                yield 1, x, h, z


def domain(masks, tag):
    if tag == "any":
        return set(colored()), [(1, 20, 0, 3, 0, 0), (1, 22, 1, 5, 3, 1)], [17, 3]
    if tag.startswith("compact"):
        L = int(tag[7:])
        return set(compact(L)), [(1, 20, 0, 0, 0, 0), (1, 22, 0, 0, 3, 1)], [20 - L, L]
    full = tag.endswith("-full")
    m = masks[tag.removesuffix("-full")]
    return masked(m, full), output(m, full), [20 - len(m)] + [1] * len(m)


def check_table(masks, raw, tag):
    cert = raw["cert"] if tag != "any" else raw["certificate"]
    unit = raw["unit"]
    require(
        type(unit) is int and unit > 0
        and all(len(row) == 7 and all(type(x) is int and x >= 0 for x in row) for row in cert),
        "numeric",
    )
    p = {tuple(row[:-1]): row[-1] for row in cert}
    keys, roots, weights = domain(masks, tag)
    require(keys == set(p) and len(cert) == len(keys), "state set")
    require(all(not price for t, price in p.items() if t[1] == 1), "input")
    counters = [0, 0]
    for merge, x, y, z in transitions(keys):
        counters[merge] += 1
        if merge:
            require(p[z] >= p[x] + p[y], "merge")
        else:
            require(p[z] <= unit + p[x] + p[y], "split")
    receipt = [p[t] for t in roots]
    total = sum(a * b for a, b in zip(receipt, weights))
    require(receipt == raw["roots"] and total == raw["total"], "root values")
    return {
        "tag": tag,
        "states": len(keys),
        "splits": counters[0],
        "merges": counters[1],
        "roots": receipt,
        "unit": unit,
        "total": total,
        "price": str(Fraction(total, unit)),
        "lower": (total + unit - 1) // unit,
    }


def canon(m):
    def variants(mat):
        for order in permutations(range(len(mat))):
            yield tuple(sorted(tuple(row[i] for i in order) for row in zip(*mat)))

    return min(*variants(m), *variants(list(zip(*m))))


def classify_shapes(masks):
    reps = {canon(m): k for k, m in masks.items() if sum(map(sum, m)) <= 3}
    counts = defaultdict(int)
    for n in (1, 2, 3):
        for support in combinations_with_replacement(range(9), n):
            a = [[support.count(i * 3 + j) for j in range(3)] for i in range(3)]
            m = [[v for j, v in enumerate(row) if any(r[j] for r in a)] for row in a if any(row)]
            counts[reps[canon(m)]] += 1
    require(set(counts) == set(reps.values()) and sum(counts.values()) == 219, "shape catalogue")
    return dict(counts)


def fixed(m):
    labels = [(i, j) for i, row in enumerate(m) for j, b in enumerate(row) if b]
    require(len(labels) == 3 and sum(map(sum, m)) == 3, "mask")
    return labels


def sharp_tag(x, star):
    k, w, r, c, f = x
    if not star:
        return x
    d, e = min((tuple(c[j] for j in p), tuple(f[j] for j in p)) for p in permutations(range(3)))
    return k, w, r, d, e


def profiles(m):
    R, C = len(m), len(m[0])
    labels = fixed(m)
    spec = set()
    for r in product(range(4), repeat=R):
        for c in product(range(4), repeat=C):
            if any(x * y > 1 + 2 * m[i][j] for i, x in enumerate(r) for j, y in enumerate(c)):
                continue
            rh = sum(x > 0 for x in r)
            cw = sum(x > 0 for x in c)
            counts = [r[i] * c[j] for i, j in labels]
            for f in product((0, 1), repeat=3):
                if any(not (b <= v <= 2 + b) for b, v in zip(f, counts)):
                    continue
                kinds = {}
                for (i, j), v, b in zip(labels, counts, f):
                    if v == 2:
                        addr = ("r", i) if r[i] == 2 else ("c", j)
                        kinds.setdefault(addr, set()).add(b)
                if any(len(v) > 1 for v in kinds.values()):
                    continue
                residual = [lab for lab, v, b in zip(labels, counts, f) if b and v != 3]
                sizes = set()
                for flags in product((0, 1), repeat=R):
                    active = {i for i, b in enumerate(flags) if b and r[i]}
                    forbidden = {j for i, j in residual if i in active}
                    sizes.add((len(active), cw - len(forbidden)))
                for a in range(1 if max(c) > 1 else 21 - R):
                    if not a + rh:
                        continue
                    for b in range(1 if max(r) > 1 else 21 - C):
                        if not b + cw:
                            continue
                        if any(h + a > capacity(w + b) for h, w in sizes):
                            continue
                        spec.add((sum(r) + a, sum(c) + b, r, c, f))
    return spec


@lru_cache(None)
def parts(x):
    return [(sub, tuple(n - a for n, a in zip(x, sub))) for sub in product(*(range(t + 1) for t in x))]


def sharp_rules(states):
    for s in states:
        if s[1] == 1:
            continue
        for axis in (0, 1):
            v = s[axis + 2]
            ordinary = s[axis] - sum(v)
            for left, right in parts(v):
                for o in range(ordinary + 1):
                    size = sum(left) + o
                    if not 0 < size < s[axis]:
                        continue
                    for a, b in parts(s[4]):
                        if axis == 0:
                            x = (size, s[1], left, s[3], a)
                            y = (s[0] - size, s[1], right, s[3], b)
                        else:
                            x = (s[0], size, s[2], left, a)
                            y = (s[0], s[1] - size, s[2], right, b)
                        if x <= y and x in states and y in states:
                            yield axis, x, y, s


def unpack(t):
    return (t[0], t[1], tuple(t[2]), tuple(t[3]), tuple(t[4]))


def check_sharp(masks, raw):
    name = raw["tag"]
    m = masks[name]
    star = name == "star"
    unit = raw["unit"]
    require(type(unit) is int and unit > 0, "unit")
    require(
        name in ("star", "corner")
        and all(
            len(row) == 6
            and all(type(v) is int and v >= 0 for v in [*row[:2], *row[2], *row[3], *row[4], row[5]])
            for row in raw["cert"]
        ),
        "labelled integers",
    )
    states = profiles(m)
    conv = {s: sharp_tag(s, star) for s in states}
    p = {unpack(row): row[-1] for row in raw["cert"]}
    require(len(raw["cert"]) == len(p) and set(p) == set(conv.values()), "labelled domain")
    require(all(type(v) is int and v >= 0 and (s[1] != 1 or not v) for s, v in p.items()), "price")
    terms = set()
    counts = Counter()
    for axis, x, y, s in sharp_rules(states):
        a, b = sorted((conv[x], conv[y]))
        z = conv[s]
        terms.add((axis, a, b, z))
        counts[axis] += 1
        if axis == 0:
            require(p[a] + p[b] <= p[z], "labelled merge")
        else:
            require(p[z] <= unit + p[a] + p[b], "labelled split")
    require(len(terms) == raw["rules"], "rules")
    roots = []
    for row in range(20):
        errs = [m[row][j] if row < len(m) else 0 for j in range(len(m[0]))]
        flags = tuple(int(i == row) for i, _ in fixed(m))
        key = (1, 20 + 2 * sum(errs), tuple(int(row == i) for i in range(len(m))), tuple(1 + 2 * t for t in errs), flags)
        roots.append(p[conv[key]])
    total = sum(roots)
    require(roots == raw["roots"] and total == raw["total"], "bill")
    return {
        "tag": name,
        "states": len(states),
        "orbits": len(p),
        "rules": len(terms),
        "merges": counts[0],
        "splits": counts[1],
        "price": str(Fraction(total, unit)),
        "lower": (total + unit - 1) // unit,
        "unit": unit,
        "total": total,
        "roots": roots,
    }


def make_example(base_programs, name, mask):
    m0, ops0, out0 = base_programs[name]
    m = [r[:] for r in m0]
    ops = [g[:] for g in ops0]
    out = out0[:]
    for i, row in enumerate(mask):
        for j, n in enumerate(row):
            for _ in range(n):
                for op in ("+", "-"):
                    ops.append([op, out[i], j])
                    out[i] = 19 + len(ops)
    return m, ops, out


def make_repeated(base_programs, mask):
    m0, ops0, out0 = base_programs["t100"]
    m = [r[:] for r in m0]
    ops = [g[:] for g in ops0]
    out = out0[:]
    remaining = [row[:] for row in mask]
    require(remaining[0][0] and remaining[0][1], "need two neighbours")
    x = 20 + len(ops)
    ops.extend([["+", 0, 1], ["-", x, x], ["+", out[0], x + 1]])
    out[0] = x + 2
    remaining[0][0] -= 1
    remaining[0][1] -= 1
    for i, row in enumerate(remaining):
        for j, n in enumerate(row):
            for _ in range(n):
                x = 20 + len(ops)
                ops.extend([["-", j, j], ["+", out[i], x]])
                out[i] = x + 1
    return m, ops, out


def expand(program):
    m, ops, out = program
    require(
        len(m) == len(out) == 20
        and all(sum(x * y for x, y in zip(a, b)) == 20 * (i == j) for i, a in enumerate(m) for j, b in enumerate(m)),
        "matrix",
    )
    cols = [[(i, 1)] for i in range(20)]
    for op, a, b in ops:
        require(op in ("+", "-") and 0 <= a < len(cols) and 0 <= b < len(cols), "wire")
        cols.append(cols[a] + [(j, v if op == "+" else -v) for j, v in cols[b]])
    err = [[0] * 20 for _ in range(20)]
    for i, z in enumerate(out):
        coeff = [0] * 20
        for j, s in cols[z]:
            err[i][j] += int(s != m[i][j])
            coeff[j] += s
        require(coeff == m[i], "signed output")
    return cols, err


def trace(program, mask, raw):
    cols, err = expand(program)
    m, ops, out = program
    tag = raw.get("tag", "any")
    R, C = len(mask), len(mask[0]) if mask else 0
    require(err == [[mask[i][j] if i < R and j < C else 0 for j in range(20)] for i in range(20)], "mask")
    labelled = raw.get("tag") in ("star", "corner") and "rules" in raw and "states" not in raw
    if labelled:
        p = {unpack(r): r[-1] for r in raw["cert"]}
    else:
        p = {tuple(r[:-1]): r[-1] for r in raw.get("cert", raw.get("certificate"))}

    def quote(rows, wire):
        col = cols[wire]
        if labelled:
            rr = tuple(sum(h == k for h, _ in rows) for k in range(R))
            cc = tuple(sum(h == k for h, _ in col) for k in range(C))
            f = tuple(sum(a == i and b == j and u * v != m[a][b] for a, u in rows for b, v in col) for i, j in fixed(mask))
            return p[sharp_tag((len(rows), len(col), rr, cc, f), tag == "star")]
        i = digits([sum(h == k for h, _ in rows) for k in range(R)], tag.endswith("-full"))
        j = digits([sum(h == k for h, _ in col) for k in range(C)], tag.endswith("-full"))
        if tag.startswith("compact"):
            i = j = 0
        t = sum(err[a][b] > 0 for a, _ in rows for b, _ in col)
        wrong = sum(u * v != m[a][b] for a, u in rows for b, v in col)
        return p[len(rows), len(col), i, j, t, wrong]

    demand = [[] for _ in cols]
    bill = 0
    for i, x in enumerate(out):
        demand[x].append([(i, 1)])
        bill += quote([(i, 1)], x)
    slacks = [0, 0]
    for x in reversed(range(20, len(cols))):
        require(demand[x], "dead")
        rows = []
        val = 0
        for part in demand[x]:
            rows += part
            nxt = quote(rows, x)
            diff = nxt - val - quote(part, x)
            require(diff >= 0, "merge negative")
            slacks[0] += diff
            val = nxt
        s, i, j = ops[x - 20]
        flipped = [(r, v if s == "+" else -v) for r, v in rows]
        demand[i].append(rows)
        demand[j].append(flipped)
        delta = raw["unit"] + quote(rows, i) + quote(flipped, j) - val
        require(delta >= 0, "split negative")
        slacks[1] += delta
    require(slacks[0] + slacks[1] + bill == len(ops) * raw["unit"], "telescope")
    return {"gates": len(ops), "pairs": sum(map(sum, err)), "bill": bill, "slacks": slacks}


def run_all():
    masks = json.loads((DATA / "h20_error_masks.json").read_text())
    e3_data = json.loads((DATA / "h20_e3_tables.json").read_text())
    e3_lab = json.loads((DATA / "h20_e3_labelled.json").read_text())

    shape_counts = classify_shapes(masks)
    tables = {"any": check_table(masks, e3_data["any"], "any")}
    raw_by_tag = {"any": e3_data["any"]}
    for tab in e3_data["tables"]:
        tag = tab["tag"]
        tables[tag] = check_table(masks, tab, tag)
        raw_by_tag[tag] = tab

    refined = {}
    for tab in e3_lab:
        tag = tab["tag"]
        refined[tag] = check_sharp(masks, tab)
        raw_by_tag[tag] = tab

    # Load base 100-gate programs for telescoping trace replay
    h100 = json.loads((WIT / "hist_h20_100.json").read_text())
    f100 = json.loads((WIT / "hist_h20_f100.json").read_text())
    t100 = json.loads((WIT / "hist_h20_t100.json").read_text())
    H20 = h100["matrix"]
    DAO20 = [
        [1 if c == "+" else -1 for c in line.strip()]
        for line in (DATA / "dao20_matrix.txt").read_text().splitlines()
        if line.strip()
    ]
    DAO20T = [list(col) for col in zip(*DAO20)]
    base_programs = {
        "h100": (H20, [[s, a, b] for a, s, b in h100["gates"]], h100["outputs"]),
        "f100": (DAO20, f100["ops"], f100["outputs"]),
        "t100": (DAO20T, t100["ops"], t100["outputs"]),
    }

    best = {}
    trace_count = 0
    for tag in sorted(shape_counts):
        m = masks[tag]
        ck = refined[tag] if tag in refined else tables[tag]
        best[tag] = ck["lower"]
        for src in ("h100", "f100", "t100"):
            prog = make_example(base_programs, src, m)
            tr = trace(prog, m, raw_by_tag[tag])
            require(tr["bill"] == ck["total"] and tr["pairs"] == sum(map(sum, m)) and tr["gates"] == 100 + 2 * tr["pairs"], "real circuit")
            trace_count += 1
        if len(m[0]) >= 2 and m[0][1]:
            prog = make_repeated(base_programs, m)
            tr = trace(prog, m, raw_by_tag[tag])
            require(tr["bill"] == ck["total"] and tr["pairs"] == sum(map(sum, m)) and tr["gates"] == 99 + 2 * tr["pairs"], "same operand")
            trace_count += 1

    for n, tag in enumerate(("point", "double", "matching"), 1):
        m = masks[tag]
        tr = trace(make_example(base_programs, "t100", m), m, raw_by_tag["compact3"])
        require(tr["bill"] == (20 - n) * 2280 + n * 2155, "replay compact")
        trace_count += 1

    for name in ("f100", "t100"):
        tr = trace(make_example(base_programs, name, []), [], raw_by_tag["compact3"])
        require(tr["bill"] == 45600 and tr["gates"] == 100 and not any(tr["slacks"]), "zero errors tight")
        trace_count += 1

    require(len(best) == 11 and min(best.values()) >= 100 and best["matching"] >= 101, "11-class bound")
    require(tables["compact3"]["lower"] == 100 and tables["any"]["lower"] == 101, "scattered bounds")
    require(trace_count == 43, f"unexpected trace count {trace_count}")

    # 8 destructive negative controls
    negs = []

    def reject(name, fn, expected):
        try:
            fn()
        except ValueError as e:
            require(str(e) == expected, f"{name}: got '{e}' expected '{expected}'")
            negs.append(name)
        else:
            raise RuntimeError(f"negative control {name} FAILED to reject")

    flag = deepcopy(e3_data["any"]); flag["certificate"].pop()
    reject("h20_e3: missing state in any", lambda: check_table(masks, flag, "any"), "state set")
    flag = deepcopy(e3_data["any"]); flag["unit"] = 1
    reject("h20_e3: gate unit=1 in any", lambda: check_table(masks, flag, "any"), "split")
    flag = deepcopy(e3_data["any"]); flag["total"] += 1
    reject("h20_e3: fictitious bill+1 in any", lambda: check_table(masks, flag, "any"), "root values")
    c3 = deepcopy(raw_by_tag["compact3"]); c3["roots"][0] += 1
    reject("h20_e3: compact3 root inflation", lambda: check_table(masks, c3, "compact3"), "root values")
    pm = make_example(base_programs, "f100", masks["matching"])
    reject("h20_e3: wrong mask concentration", lambda: trace(pm, masks["corner"], e3_data["any"]), "mask")
    pm[1][-1][0] = "+"
    reject("h20_e3: mod-2 signed output corruption", lambda: expand(pm), "signed output")
    for tab in e3_lab:
        bad = deepcopy(tab); bad["cert"].pop()
        reject(f"h20_e3: {tab['tag']} incomplete domain", lambda b=bad: check_sharp(masks, b), "labelled domain")

    return {
        "orbit_total": sum(shape_counts.values()),
        "classes": len(best),
        "best_by_class": best,
        "traces_verified": trace_count,
        "compact3_price": tables["compact3"]["price"],
        "any_price": tables["any"]["price"],
        "negative_controls": negs,
    }


if __name__ == "__main__":
    print(json.dumps(run_all(), indent=2))

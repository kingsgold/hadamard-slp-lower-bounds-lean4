"""Cold single-entry verification suite for Hadamard SLP lower bounds (orders 20, 28, 36).

Uses Python 3 standard library only, compiles C++17 and Lean 4.36.0 inside temporary
directories, runs generic hygiene checks, replays all price tables, witnesses, pairing
enumerations, leanchecker -v, 236 #print axioms checks, and 37 destructive negative
controls.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PYDIR = ROOT / "python"
LEANDIR = ROOT / "lean"
sys.path.insert(0, str(PYDIR))

import e2e_verifier
import h20_e3_verifier
import pairing_verifier

MAX_FILE_BYTES = 2 * 1024 * 1024
DISALLOWED_SUFFIXES = {".bin", ".olean", ".o", ".pyc", ".so", ".a", ".exe", ".pdf"}
DISALLOWED_DIRS = {"__pycache__", ".lake", ".git"}
ASCII_SUFFIXES = {".py", ".cc", ".json", ".txt", ".toml", ".sh", ".md", ".tex"}
ASCII_NAMES = {"LICENSE", "lean-toolchain"}

EMAIL_RE = re.compile(r"\b[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}\b")
ABS_PATH_RE = re.compile(r"(?:" + "file" + ":///|/" + "home" + "/|/" + "Users" + "/)")
PRIVATE_IP_RE = re.compile(
    r"\b(?:10\.\d{1,3}\.\d{1,3}\.\d{1,3}"
    r"|192\.168\.\d{1,3}\.\d{1,3}"
    r"|172\.(?:1[6-9]|2\d|3[01])\.\d{1,3}\.\d{1,3}"
    r"|100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7])\.\d{1,3}\.\d{1,3}"
    r"|127\.\d{1,3}\.\d{1,3}\.\d{1,3})\b"
)

E2E_ORDER = [
    "Core",
    "Transpose",
    "H20Capacity",
    "H20ScatteredPrices",
    "H20Scattered",
    "H20SameColPrices",
    "H20SameCol",
    "H20SingleCellPrices",
    "H20SingleCellTableA",
    "H20SingleCellTableB",
    "H20SingleCell",
    "H20Unrestricted",
    "H28Prices",
    "H28Universal",
    "H36Prices",
    "H36Universal",
]
ALL_LEAN = E2E_ORDER + ["ProofAudit", "Compact", "Packing"]
HEADLINE_E2E = [
    "S07.transposeProgram",
    "H20SingleCell.singleCell101",
    "H20.integer100_unrestricted",
    "H20.necessary99_unrestricted",
    "H28.integer157",
    "H36.integer213",
]
HEADLINE_MOD = {
    "Compact": ["Compact.tableOK", "Compact.pay", "Compact.scattered100"],
    "Packing": ["Packing.fullOK", "Packing.otherOK", "Packing.oneBlock", "Packing.otherBlock"],
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_LEAN_RE = re.compile(
    r"\b(sorry\w*|native_decide|admit|unsafe|axiom|opaque|partial|extern|implemented_by|run_tac|run_cmd|macro|elab|Mathlib)\b"
)


def need(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def check_hygiene():
    files = 0
    max_sz = 0
    for p in sorted(ROOT.rglob("*")):
        if any(part in DISALLOWED_DIRS for part in p.relative_to(ROOT).parts):
            raise RuntimeError(f"disallowed directory entry: {p.relative_to(ROOT)}")
        if not p.is_file():
            continue
        files += 1
        rel = p.relative_to(ROOT)
        lname = p.name.lower()
        need(p.suffix.lower() not in DISALLOWED_SUFFIXES, f"disallowed suffix: {rel}")
        need(lname != "status.md" and not lname.startswith("readme_for_"), f"handover file: {rel}")
        raw = p.read_bytes()
        max_sz = max(max_sz, len(raw))
        need(len(raw) <= MAX_FILE_BYTES, f"file exceeds 2 MiB: {rel} ({len(raw)})")
        txt = raw.decode("utf-8")
        if p.suffix.lower() in ASCII_SUFFIXES or p.name in ASCII_NAMES:
            for idx, ch in enumerate(txt):
                need(ord(ch) < 128, f"non-ASCII char in {rel} at offset {idx}: {ch!r}")
        need(EMAIL_RE.search(txt) is None, f"email pattern in {rel}")
        need(ABS_PATH_RE.search(txt) is None, f"absolute local path pattern in {rel}")
        need(PRIVATE_IP_RE.search(txt) is None, f"private IP pattern in {rel}")
    return {"files_checked": files, "max_bytes": max_sz}


def collect_theorems(src):
    ns_stack = []
    thms = []
    for line in src.splitlines():
        m_ns = re.match(r"^namespace\s+(\w+)\s*$", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^end\s+(\w+)\s*$", line)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue
        m_th = re.match(r"^theorem\s+(\w+)", line)
        if m_th:
            prefix = ".".join(ns_stack)
            thms.append(f"{prefix}.{m_th.group(1)}" if prefix else m_th.group(1))
    return thms


def check_lean():
    sources = {}
    e2e_thms = []
    mod_thms = 0
    for name in ALL_LEAN:
        src = (LEANDIR / f"{name}.lean").read_text()
        code_only = re.sub(r"/-.*?-/", " ", src, flags=re.S)
        code_only = re.sub(r"--[^\n]*", " ", code_only)
        need(FORBIDDEN_LEAN_RE.search(code_only) is None, f"forbidden token in {name}.lean")
        imps = re.findall(r"^import\s+(.*)$", src, re.M)
        need(imps and all(x == "Init" or x in sources for x in imps), f"bad imports in {name}: {imps}")
        sources[name] = src
        if name in E2E_ORDER:
            e2e_thms.extend(collect_theorems(src))
        elif name in ("Compact", "Packing"):
            mod_thms += len(collect_theorems(src))

    for h in HEADLINE_E2E:
        need(h in e2e_thms, f"missing headline theorem {h}")
    need(len(e2e_thms) == 229 and len(e2e_thms) == len(set(e2e_thms)), f"unexpected e2e theorem count {len(e2e_thms)}")
    need(mod_thms == 18, f"unexpected modular theorem count {mod_thms}")

    with tempfile.TemporaryDirectory() as td:
        dest = Path(td)
        wdir = dest / "work"
        shutil.copytree(LEANDIR, wdir)
        env = dict(os.environ, LEAN_PATH=str(wdir), LEAN_SRC_PATH=str(wdir))
        env.pop("LEAN_NUM_THREADS", None)
        env["MIMALLOC_ARENA_RESERVE"] = "16384"

        def run_cmd(args, negative=None):
            cp = subprocess.run(
                args,
                cwd=wdir,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                timeout=600,
            )
            if negative is not None:
                need(
                    cp.returncode == 1
                    and re.search(negative, cp.stdout) is not None
                    and re.search(
                        r"out of memory|maximum number|timeout|unknown module|unknown identifier|unknown constant|stack overflow|recursion depth",
                        cp.stdout,
                        re.I,
                    )
                    is None,
                    f"wrong Lean neg rejection for {args}: rc={cp.returncode} msg={cp.stdout[:350]}",
                )
                return cp.stdout
            need(
                cp.returncode == 0 and re.search(r"(error|warning):", cp.stdout) is None,
                f"Lean failed {args}: rc={cp.returncode} msg={cp.stdout[:600]}",
            )
            return cp.stdout

        ver = run_cmd(["lean", "--version"])
        need("version 4.36.0," in ver, f"unexpected Lean version: {ver}")

        logs = {}
        for mod in ALL_LEAN:
            logs[mod] = run_cmd(["lean", "-j1", "-M1500", "-o", f"{mod}.olean", f"{mod}.lean"])
            rep = run_cmd(["leanchecker", "-v", mod])
            need(rep.splitlines().count("replaying " + mod) == 1, f"leanchecker mismatch on {mod}: {rep}")

        # Audit all 229 ProofAudit axioms
        pa_lines = [l for l in logs["ProofAudit"].splitlines() if l.strip()]
        need(len(pa_lines) == 229, f"expected 229 ProofAudit lines, got {len(pa_lines)}")
        used_axioms = set()
        for t, line in zip(e2e_thms, pa_lines):
            pre = f"'{t}' "
            need(line.startswith(pre), f"unexpected axiom line for {t}: {line}")
            if "does not depend on any axioms" not in line:
                m = re.fullmatch(r"depends on axioms: \[(.*)\]", line[len(pre):])
                need(m is not None, f"cannot parse axiom line: {line}")
                used_axioms.update(m.group(1).split(", "))

        # Audit Compact (3) and Packing (4) axioms
        mod_ax_count = 0
        for mod, expected_names in HEADLINE_MOD.items():
            seen = {}
            for line in logs[mod].splitlines():
                line = line.strip()
                if not line:
                    continue
                m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
                need(m is not None, f"unexpected axiom output in {mod}: {line}")
                deps = m.group(2).split(", ") if m.group(2) else []
                seen[m.group(1)] = deps
                used_axioms.update(deps)
            need(sorted(seen.keys()) == sorted(expected_names), f"axiom names mismatch in {mod}: {list(seen.keys())}")
            mod_ax_count += len(seen)

        need(used_axioms <= ALLOWED_AXIOMS, f"disallowed axioms: {used_axioms}")
        total_ax = len(pa_lines) + mod_ax_count
        need(total_ax == 236, f"expected 236 total axiom checks, got {total_ax}")

        # 8 destructive Lean kernel negative controls
        tests = [
            ("H20Unrestricted", "errors : tally s (miss h) \u2264 2) : 100 \u2264 g", "errors : tally s (miss h) \u2264 2) : 101 \u2264 g",
             "lean: h20_claim101", r"omega could not prove|failed|mismatch", None),
            ("H20Unrestricted", "3 \u2264 tally s (miss h)", "4 \u2264 tally s (miss h)",
             "lean: h20_nec_four", r"omega could not prove|failed|mismatch", None),
            ("H20SameCol", "price w k b dup \u2264 12 + price a k e d1", "price w k b dup \u2264 11 + price a k e d1",
             "lean: samecol_budget11", r"decide.*failed|is false|reduced to", None),
            ("H20SingleCellTableB", "theorem tableB_0 : each 5 (testWo true 12 priceB) = true",
             "theorem tableB_0 : each 5 (testWo true 11 priceB) = true",
             "lean: singlecellB_budget11", r"decide.*failed|is false|reduced to", "H20SingleCell"),
            ("H20SingleCell", "sc : SingleCell h i0 j0 s) : 101 \u2264 g", "sc : SingleCell h i0 j0 s) : 102 \u2264 g",
             "lean: singlecell_claim102", r"omega could not prove|failed|mismatch", None),
            ("H28Universal", "err1 : tally s (miss h) \u2264 1) : 157 \u2264 g", "err1 : tally s (miss h) \u2264 1) : 158 \u2264 g",
             "lean: h28_claim158", r"omega could not prove|failed|mismatch", None),
            ("H36Universal", "err1 : tally s (miss h) \u2264 1) : 213 \u2264 g", "err1 : tally s (miss h) \u2264 1) : 214 \u2264 g",
             "lean: h36_claim214", r"omega could not prove|failed|mismatch", None),
            ("Compact", "100 \u2264 g := by", "101 \u2264 g := by",
             "lean: compact_claim101", r"omega could not prove|failed|mismatch", None),
        ]
        negs = []
        for mod, old, new, tag, expected_re, trunc_ns in tests:
            src = sources[mod]
            cnt = src.count(old)
            need(cnt == 1, f"mutation target count={cnt} for {tag}")
            if trunc_ns is not None:
                idx = src.index(old)
                end_line = src.find("\n", idx)
                prefix = src if end_line == -1 else src[:end_line + 1]
                mutated = prefix.replace(old, new) + f"\nend {trunc_ns}\n"
            else:
                mutated = src.replace(old, new)
            fn = f"Neg_{tag.split(': ')[1]}.lean"
            (wdir / fn).write_text(mutated)
            run_cmd(["lean", "-j1", "-M1500", fn], negative=expected_re)
            negs.append(tag)

    return {
        "toolchain": "v4.36.0",
        "pure_init": True,
        "files": len(ALL_LEAN),
        "library_modules": len(ALL_LEAN) - 1,
        "theorems": len(e2e_thms) + mod_thms,
        "axiom_checks": total_ax,
        "axioms_used": sorted(used_axioms),
        "leanchecker_replayed": len(ALL_LEAN),
    }, negs


def main():
    hyg = check_hygiene()
    e2e = e2e_verifier.run_all()
    e3 = h20_e3_verifier.run_all()
    pair = pairing_verifier.run_all()
    lean, lean_neg = check_lean()
    all_neg = e2e["negative_controls"] + e3["negative_controls"] + pair["negative_controls"] + lean_neg
    summary = {
        "all_passed": True,
        "hygiene": hyg,
        "e2e": {
            "tables": e2e["tables"],
            "witness_count": e2e["witness_count"],
            "historical_count": e2e["historical_count"],
        },
        "h20_e3": {
            "orbit_total": e3["orbit_total"],
            "classes": e3["classes"],
            "best_by_class": e3["best_by_class"],
            "traces_verified": e3["traces_verified"],
        },
        "pairing": {
            "h28_pairings": pair["h28_pairings"],
            "h36_pairings": pair["h36_pairings"],
            "h36_forest": pair["h36_forest"],
            "h36_lower_by_rep": pair["h36_lower_by_rep"],
            "stages": pair["stages"],
        },
        "lean": lean,
        "negative_controls_passed": len(all_neg),
        "negative_controls": all_neg,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

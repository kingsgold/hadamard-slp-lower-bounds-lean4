# Machine-Checked Straight-Line Program Lower Bounds for Hadamard Matrices of Orders 20, 28, and 36

Author: Zining Li (Independent Researcher)
Release: v1.0.0

This archive ships the complete pure-source verification suite for binary add/sub straight-line program (SLP) lower bounds on non-power-of-two Hadamard matrices of orders 20, 28, and 36. It combines:

- **16 end-to-end pure-`Init` Lean 4.36.0 modules (`229` theorems)** starting from raw straight-line circuits `Built v g` (plus generated `ProofAudit.lean`).
- **2 modular pure-`Init` Lean 4.36.0 modules (`18` theorems, `7` `#print axioms` checks)**: `Compact.lean` (scattered order-20 ledger through `E <= 3`) and `Packing.lean` (Paley II `H36` block-packing certificates).
- **11-class integer dual certificates** proving every order-20 Hadamard SLP with total cancellation pairs `E <= 3` requires at least `100` gates (`g <= 99 => E >= 4`, i.e., `>= 408` leaves).
- **Complete two-sided butterfly pairing enumeration** (dual C++17 and Python engines) proving `Dao H28 >= 178` (depth-5 `>= 180`) over all `21` pairings and `Paley II H36 >= 248` over all `2,907` pairings.
- **16 explicit SLP witnesses** (`8` primary + `8` historical baselines) checked by forward integer execution and reverse path expansion.

No binaries, `.olean` files, or `.pyc` caches ship in this package. All Python verifiers use the Python 3 standard library only. All Lean files import `Init` (or sibling local modules) only, with zero Mathlib dependencies.

## Directory Layout

- `lean/` - `lean-toolchain` (`v4.36.0`), `lakefile.toml`, 18 pure-`Init` library modules (`Core`, `Transpose`, `H20Capacity`, `H20ScatteredPrices`, `H20Scattered`, `H20SameColPrices`, `H20SameCol`, `H20SingleCellPrices`, `H20SingleCellTableA`, `H20SingleCellTableB`, `H20SingleCell`, `H20Unrestricted`, `H28Prices`, `H28Universal`, `H36Prices`, `H36Universal`, `Compact`, `Packing`), and `ProofAudit.lean`.
- `cpp/cut.cc` - C++17 row-first bitset DFS pairing enumerator.
- `witnesses/` - 16 explicit JSON SLP witnesses (`h20_100_e0.json`, `h20_104_samecol.json`, `h20_104_samerow.json`, `h20_102_cell_m1.json`, `h20_104_cell_m2.json`, `h20_106_cell_m3.json`, `dao28_48bf_178.json`, `paley36_64bf_248.json`, and 8 `hist_*.json` baselines).
- `data/` - Pure mathematical certificates (`dao28_matrix.txt`, `e2e_prices.json`, `h20_error_masks.json`, `h20_e3_tables.json`, `h20_e3_labelled.json`, `paley36_packing_certs.json`). Every file is `<= 2 MiB`.
- `python/` - `e2e_verifier.py`, `h20_e3_verifier.py`, and `pairing_verifier.py` (Python 3 stdlib only).
- `verify_all.py` - Single-entry cold verifier (generic hygiene check, Python/C++ replays, cold Lean 4.36.0 build, `leanchecker -v` on all 19 files, 236 `#print axioms` checks, and 37 destructive negative controls).
- `reproduce_all.sh` - Single-core POSIX wrapper around `verify_all.py`.
- `LICENSE` - MIT License.

## Reproduction

Requires Python 3.10+, `g++` (C++17), and Lean `v4.36.0` (`lean` and `leanchecker` on `PATH`).

```bash
./reproduce_all.sh
```

Strict isolated single-core invocation:

```bash
env -i PATH="<lean-4.36.0-bin>:/usr/bin:/bin" \
  MIMALLOC_ARENA_RESERVE=16384 \
  OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 \
  PYTHONDONTWRITEBYTECODE=1 \
  nice -n 10 taskset -c 0 python3 -IB verify_all.py
```

All C++ and Lean builds run inside temporary directories so the archive tree remains clean. Peak resident memory stays below `2.5 GiB` when executed sequentially with `lean -j1 -M1500` and `LEAN_NUM_THREADS` unset.

## Lean 4.36.0 Inventory and Disclosed `set_option` Directives

Total: `19` `.lean` files (`18` library modules + `ProofAudit.lean`), `247` `theorem` declarations, `236` `#print axioms` checks (`229` in `ProofAudit.lean`, `3` in `Compact.lean`, `4` in `Packing.lean`). Every audited theorem depends only on subsets of `{Classical.choice, Quot.sound, propext}`. Comment-stripped static scans confirm zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `partial`, `extern`, `implemented_by`, `run_tac`, `run_cmd`, `macro`, `elab`, or `Mathlib` tokens.

All 18 library modules set `set_option autoImplicit false`. Elevated `maxRecDepth` and `maxHeartbeats` appear in exactly 8 modules:
- `lean/H20Scattered.lean`: `maxRecDepth 4096`, `maxHeartbeats 800000`
- `lean/H20SameCol.lean`: `maxRecDepth 8192`, `maxHeartbeats 1600000`
- `lean/H28Universal.lean`: `maxRecDepth 8192`, `maxHeartbeats 1600000`
- `lean/H20SingleCellTableA.lean`: `maxRecDepth 8192`, `maxHeartbeats 2400000`
- `lean/H20SingleCellTableB.lean`: `maxRecDepth 8192`, `maxHeartbeats 2400000`
- `lean/H36Universal.lean`: `maxRecDepth 8192`, `maxHeartbeats 2400000`
- `lean/Compact.lean`: `maxRecDepth 8192`, `maxHeartbeats 16000000`
- `lean/Packing.lean`: `maxRecDepth 8192`, `maxHeartbeats 24000000`

## Verification Boundaries and Open Problems

| Claim | Verification Status |
| --- | --- |
| `S07.transposeProgram`, `H20.integer100_unrestricted` (`E <= 2`), `H20.necessary99_unrestricted`, `H20SingleCell.singleCell101` (`m >= 1`), `H28.integer157` (`E <= 1`), `H36.integer213` (`E <= 1`) | End-to-end pure-`Init` Lean 4.36.0 from `Built v g` + `leanchecker -v` + exact Python table replay |
| `H20` scattered ledger (`E <= 3 => >= 100`) and Paley II `H36` block-packing bounds (`cut 0 >= 249`, `cut 8 >= 248`) | Modular Lean 4.36.0 (`Compact.lean`, `Packing.lean`) + `leanchecker -v`; raw-circuit-to-ledger reduction proved on paper and checked by Python |
| `H20` all 11 cancellation classes through `E <= 3 => >= 100` | Paper proof + exact integer dual certificates + 43 gate-by-gate telescoping traces (NOT end-to-end Lean) |
| Full two-sided butterfly pairings: `Dao H28` (`21` pairings, `>= 178`, depth-5 `>= 180`), `Paley II H36` (`2,907` pairings, `>= 248`) | Dual C++17 (`cut.cc`) and Python complete enumeration + 3-orbit spanning forest + dual rectangle catalogs + `Packing.lean` |
| 16 explicit SLP witnesses (`100 / 178 / 180 / 248` and cancellation witnesses) | Forward integer execution + reverse path expansion (no throughput benchmarks claimed) |
| Unrestricted `H20` optimality under arbitrary cancellations (`E >= 4`), strict upper-bound improvements, and universal gaps `157 -> 178` / `213 -> 248` | OPEN |

# Tight Linear-SLP Lower Bounds for Hadamard Transforms H_20 (100 Gates), H_28 (178), and H_36 (248) in Lean 4.36.0

**Author:** Zining Li (`Independent Researcher`, GitHub: `@kingsgold`)  
**Target Repository:** <https://github.com/kingsgold/hadamard-slp-lower-bounds-lean4>  
**Release:** `v1.0.0` (`2026-12-31`)  
**License:** MIT (code) / CC-BY-4.0 (documentation and certificates)  

## Summary of Verified Results

Pure-Init Lean 4.36.0 machine-checked lower bounds for signed binary add/sub SLPs of Hadamard matrices:
- **H_20 (`r09_codex`, 10 modules / 70 theorems, 27/27 negative controls)**: ANY order-20 Hadamard matrix with at most 2 cancellation pairs globally (at most 1 per row/column) requires **>= 100 binary add/sub gates** (arbitrary pairing, butterfly, depth, fan-out); explicit 100/102/104-gate witnesses included.
- **Paley II H_36 (`r08_codex`)**: tight **248-gate** lower bound under fixed reflection pairing / full-butterfly ends / cancellation-free middle (matching depth-6 witness).

## Honest Scope & Open Boundaries

Unrestricted cancellation (3+ pairs, or >=2 pairs in one row/column) for H_20 <= 99 gates remains open; H_28/H_36 upper bounds were not lowered.

## Hygiene & Cold-Audit Record

- Packaged clean source/certificate files: `106` (1,099,739 bytes uncompressed; `34` `.lean` files scanned).
- Privacy/internal-path hits: `0` | Compiled binary hits: `0` | Forbidden Lean token hits (`sorry`/`admit`/`native_decide`/`axiom`): `0`.
- Local standalone check on staged bundle: `SYNTAX_AND_JSON_PASS` (`py_checked=46 err=0, json_checked=13 err=0; upstream cold audit receipts all_passed=True.`).
- Lean 4.36.0 / 4.37.1 proofs were previously cold-checked with `lean --trust=0` / `leanchecker -v` in isolated single-core verification runs.

## Reproduction

Inspect the per-round subdirectories included here and run their included verification scripts (Python 3 / C++17 / Lean 4.36.0+ as applicable). No proprietary datasets, internal paths, pre-built binaries, or external API keys are required.

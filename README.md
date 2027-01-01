# `mod24_grh_lean` — Lean 4.37.1 Mod-24, GRH & Odd Perfect Number Formalization

Windows verification scaffold for the `mod24_grh_lean` formalization built on Lean/Mathlib `v4.37.1`. It reuses the precompiled Mathlib `v4.37.1` `.olean` cache in `%USERPROFILE%\AllTheorems` via `LEAN_PATH` when that cache is present, and otherwise uses the dependencies in `grh-lean\grh-compact`.

## Verified Status (`2026-12-27T23:12:13Z`)

| Stage / Repo | Scope | Valid `.olean`s | Size on Disk | Axiom / Build Status |
| --- | ---: | ---: | ---: | --- |
| `grh` (`AllTheorems\.lake\packages\grh-lean\grh`) | `803` modules | **`803 / 803`** | `2,273.0 MB` | Verified `v4.37.1` (`0` errors, `0` sorry) |
| Stage 1: `grh-compact` (`grh-lean\grh-compact\src`) | `796` modules | **`796 / 796`** | `2,586.5 MB` | Verified `v4.37.1` (`failed=0`, `timeouts=0`) |
| Stage 2: Top-level `mod24_grh_lean/*.lean` | `5` modules | **`5 / 5`** | `4.9 MB` | Built cleanly (`Mod24AnalyticBridge`, `Mod24ExplicitAndGaps`, `Mod24PureMath`, `Mod24AndOddPerfect`, `EulerOddPerfectAndGoldbach`) |
| Stage 3: `#print axioms` audit scripts | `8` scripts | **`86 / 86` decls** | — | `[AUDIT-OK]` (standard axioms only, `0 sorry`) |

See [final_audit_report.txt](final_audit_report.txt) for exact per-script audit counts, and [docs/archive/clean_room_2027-01-01/](docs/archive/clean_room_2027-01-01/README.md) for the clean-room Ubuntu 24.04 Linux rebuild logs (which caught and fixed the `instModuleRat_lib` collision in `RealConvolution.lean`, then passed `796/796` + `5/5` + `86/86` + all `47/47` standalone proofs).

## Directory Layout

```text
mod24_grh_lean/
├── README.md                          # Project overview, scope, and verification guide
├── LICENSE                            # Apache License, Version 2.0
├── NOTICE                             # Upstream grh-lean NOTICE + mod24_grh_lean addendum
├── ATTRIBUTION.md                     # Upstream grh-compact Mathlib attribution table
├── CITATION.cff                       # Machine-readable citation metadata
├── .gitignore                         # Excludes .olean, .lake, __pycache__, .build_v435, temp logs
├── lean-toolchain                     # leanprover/lean4:v4.37.1
├── verify.ps1                         # PowerShell 5.1 check (-CheckOnly) & full audit (-FullAudit)
├── build_grh_bounded.py               # Canonical 3-stage memory-bounded builder & axiom auditor
├── final_audit_report.txt             # Verified Stage 1 + 2 + 3 audit output
├── SWARM_PORT_DOCUMENTATION.md        # Engineering report, Mathlib migration catalog & final addendum
├── docs/
│   ├── PLAIN_ENGLISH_MASTER_GUIDE.md  # Full plain-English guide to the math & swarm process
│   ├── ML_LEAN_NIMBUS_GUIDE.md        # Companion ML / Lean / Nimbus guide
│   ├── VEDIC_SQUARE_VISUAL_GUIDE.md   # Tiered guide + 0–9 / 9×9 Vedic Square chart
│   ├── VedicSquare9x9.lean            # Standalone Lean 4.37.1 proof of exact 9×9 symmetries (13/13 clean)
│   ├── InvariantMidpointExtension.lean # Standalone Lean 4.37.1 proof of Invariant Midpoint-Extension (20/20 clean)
│   ├── NegativeSpaceSieve24.lean      # Standalone Lean 4.37.1 proof of Mod-24 Negative-Space Sieve (14/14 clean)
│   ├── archive/                       # Formalization manifest & static tuple archive (+ ml/)
│   ├── figures/                       # Generated charts (including vedic_square_0_to_9.png)
│   ├── scripts/                       # Supporting dataset & figure generation scripts
│   └── PROMPT_ACTION_LOG.md           # Session 3 chronological prompt & swarm action ledger
├── Mod24AnalyticBridge.lean           # Stage 2 module 1 (imports Mod24GRHCore)
├── Mod24ExplicitAndGaps.lean          # Stage 2 module 2 (imports Mod24AnalyticBridge)
├── Mod24PureMath.lean                 # Stage 2 module 3 (imports Main, New.Main, Mod24GRH, Mod24ExplicitAndGaps)
├── Mod24AndOddPerfect.lean            # Stage 2 module 4 (imports Mod24PureMath)
├── EulerOddPerfectAndGoldbach.lean    # Stage 2 module 5 (imports Mod24AndOddPerfect)
├── PrintAnalyticBridgeAxioms.lean     # Stage 3 audit (20 declarations)
├── PrintExplicitAndGapsAxioms.lean    # Stage 3 audit (12 declarations)
├── PrintPureMathAxioms.lean           # Stage 3 audit (8 declarations)
├── PrintMod24AndOddPerfectAxioms.lean # Stage 3 audit (10 declarations)
├── PrintEulerGoldbachAxioms.lean      # Stage 3 audit (10 declarations)
├── patches/                           # Public-tree representation of modified upstream grh-lean/
│   ├── upstream_info.txt              # Pins lsernau/grh-lean commit + reconstruction commands
│   ├── grh-lean_v4371_port.patch      # Full v4.37.1 port diff (522 files changed)
│   └── new_files/grh-compact/         # Added Mod24GRHCore.lean, Mod24GRH.lean & axiom scripts
├── setup_gcp_lean_vm.ps1              # Optional Linux cloud VM bootstrap script (unused in local finish)
└── grh-lean/                          # (gitignored local checkout; reconstruct from patches/ below)
    └── grh-compact/
        ├── lakefile.toml
        ├── lake-manifest.json
        ├── lean-toolchain
        ├── src/                       # 796 modules (includes Mod24GRHCore.lean, Mod24GRH.lean)
        └── scripts/                   # PrintAxioms, PrintMod24CoreAxioms, PrintMod24UnconditionalAxioms
```

### Reconstructing `grh-lean/` Locally (from Public Tree)

`grh-lean/` is excluded by `.gitignore` so upstream history is not vendored into this repo. To rebuild it locally:

```powershell
git clone https://github.com/lsernau/grh-lean.git grh-lean
git -C grh-lean checkout 72fead102f663d5c7a407964a13dc0cf9d977207
git -C grh-lean apply ..\patches\grh-lean_v4371_port.patch
Copy-Item -Recurse -Force .\patches\new_files\* .\grh-lean\
```

### Downloading Mathlib (if you do not have `AllTheorems`)

The commands above restore the source files only. If you do not already have a precompiled Mathlib `v4.37.1` cache in `%USERPROFILE%\AllTheorems`, install Lean with [elan](https://github.com/leanprover/elan), then run the following from the repository root:

```powershell
elan toolchain install leanprover/lean4:v4.37.1
Push-Location .\grh-lean\grh-compact
lake exe cache get
Pop-Location
```

After the download succeeds, run the full audit:

```powershell
powershell -ExecutionPolicy Bypass -File .\verify.ps1 -FullAudit
```

A fresh reviewer should run this full audit first, because the quick `-CheckOnly` mode requires the project to have been built already.

## Verification Commands (PowerShell 5.1)

```powershell
# Fast read-only integrity check (.olean counts, sizes, stray lean.exe, final_audit_report.txt)
powershell -ExecutionPolicy Bypass -File .\verify.ps1 -CheckOnly

# Full Stage 1 + Stage 2 + Stage 3 rebuild/audit (single bounded lean.exe process)
powershell -ExecutionPolicy Bypass -File .\verify.ps1 -FullAudit

# Equivalent direct invocation
python .\build_grh_bounded.py --workers 1 --report .\final_audit_report.txt
```

## Why `build_grh_bounded.py` Is the Canonical Runner

Instead of duplicating `AllTheorems`' `8,805` precompiled Mathlib `v4.37.1` `.olean` files (`1.79 GB`), `build_grh_bounded.py` invokes `leanprover--lean4---v4.37.1\bin\lean.exe` directly with `LEAN_PATH` pointing read-only at all 9 precompiled package libraries under `%USERPROFILE%\AllTheorems\.lake\packages\<pkg>\.lake\build\lib\lean` (falling back automatically to `grh-lean\grh-compact\.lake\packages\<pkg>\.lake\build\lib\lean` if `AllTheorems`' `Mathlib.olean` is absent), plus `grh-compact\.lake\build\lib\lean` and the repository root (`MOD24_ROOT`).

## What Lean 4 Verification Proves vs. Does Not Prove

- **Proves:** Every audited module exits `0` under the Lean `v4.37.1` kernel with zero `sorry`/`admit` warnings, and all `86` checked declarations across the `8` `Print*Axioms.lean` scripts depend exclusively on subsets of `{propext, Classical.choice, Quot.sound}` (`0 sorryAx`).
- **Does NOT Prove:** Formal kernel checking certifies only the exact mathematical statements encoded in those Lean files — not external Python scripts, GPU/numerical experiments, physical interpretations, or any claim outside the audited theorem statements.

## Attribution

- **Project Lead & Mod-24 / Digital-Root Perspective:** `R_Umbrella-Skycero` ([RPubs](https://rpubs.com/R_Umbrella-Skycero)) — directed the `mod24_grh_lean` formalization layer, the accompanying `9×9` digital-root / mod-9 wheel framing (*"a new way of thinking about math"*), and the `v4.37.1` Windows port and verification scaffold.
- **Upstream GRH Formalization (`grh-lean/`):** `https://github.com/lsernau/grh-lean` (commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0, Copyright 2026 Anthropic, PBC; header credit in `src/Main.lean`: *"The proof is Levent Alpöge's, with Claude"*). Upstream notices and the Mathlib declaration attribution table are carried directly in [NOTICE](NOTICE) and [ATTRIBUTION.md](ATTRIBUTION.md) so they travel with `patches/grh-lean_v4371_port.patch`.

## Repository Notes

- `grh-lean/` is a modified local checkout of `https://github.com/lsernau/grh-lean.git` (`522 files changed, 26135 insertions(+), 5064 deletions(-)` plus `4` untracked Mod-24 files).
- Do **not** push local work-in-progress changes to any upstream or public remote without confirming target repository ownership and visibility (private vs. public) first.

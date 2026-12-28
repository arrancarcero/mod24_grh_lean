# Lean 4.37.1 Port Engineering Report: `grh` & `grh-compact` (`mod24_grh_lean`)

> **Report Metadata**
> - **Checkpoint Timestamp (UTC):** `2026-12-26T21:10:11Z` *(historical snapshot; superseded by Final Completion Addendum below at `2026-12-27T23:12:13Z`)*
> - **Project Lead:** `R_Umbrella-Skycero` ([RPubs](https://rpubs.com/R_Umbrella-Skycero)) — directed the `mod24_grh_lean` layer, the `9×9` digital-root / mod-9 wheel framing, and the `v4.37.1` Windows port & scaffold.
> - **Upstream GRH Proof Credit (`grh-lean/`):** `lsernau/grh-lean` (header credit in `src/Main.lean`: *"The proof is Levent Alpöge's, with Claude"*).
> - **Report Author:** `@docs` (Swarm Session 2, assignment `#17`; completion addendum appended post-Session 3)
> - **Source Base Commit (`HEAD` in both repos):** `72fead1 Lean proof of GRH` (originally `leanprover/lean4:v4.35.0`)
> - **Target Toolchain:** `leanprover/lean4:v4.37.1` (reusing `%USERPROFILE%\AllTheorems` precompiled Mathlib `v4.37.1` `.olean` cache)
> - **Status:** **COMPLETE** — `grh` `803/803`, `grh-compact` `796/796`, Stage 2 `5/5`, Stage 3 `8/8` scripts (`86/86` declarations, standard axioms only, `0 sorry`). See **Section 9** below and `final_audit_report.txt`.

---

## 1. Executive Summary & Timestamped Checkpoint

This report documents the systems engineering, multi-agent swarm orchestration, Mathlib `v4.35.0 -> v4.37.1` migration patterns, and verified wave-by-wave progress used to port two large Lean 4 mathematical repositories on Windows 11:

1. **`grh-compact` & `mod24_grh_lean`** (`%USERPROFILE%\mod24_grh_lean\grh-lean\grh-compact` + top-level wrappers)
   - **Stage 1:** `796` modules under `grh-compact/src/` (topological DAG build)
   - **Stage 2:** `5` top-level modules under `%USERPROFILE%\mod24_grh_lean\`: `Mod24AnalyticBridge`, `Mod24ExplicitAndGaps`, `Mod24PureMath`, `Mod24AndOddPerfect`, `EulerOddPerfectAndGoldbach`
   - **Stage 3:** `8` `#print axioms` audit scripts (`86` total `#print axioms` checks across `PrintAxioms`, `PrintMod24CoreAxioms`, `PrintMod24UnconditionalAxioms`, `PrintAnalyticBridgeAxioms`, `PrintExplicitAndGapsAxioms`, `PrintPureMathAxioms`, `PrintMod24AndOddPerfectAxioms`, and `PrintEulerGoldbachAxioms`)
2. **`grh`** (`%USERPROFILE%\AllTheorems\.lake\packages\grh-lean\grh`)
   - **Target:** `803` modules under `grh/src/` with zero `sorry`, zero `admit`, and standard axioms only.

### Verified Checkpoint (`2026-12-26T21:10:11Z`)

| Target | Total Scope | Last Completed Wave Report | Live `.olean`s on Disk (`21:10:11Z`) | Remaining | Status |
| --- | ---: | --- | ---: | ---: | --- |
| `grh-compact` Stage 1 (`src/*.lean`) | `796` | `168 / 796` (`compact_wave12`, `21.1%`) | `173 / 796` (`21.7%`) | `628` (report) / `623` (disk) | In flight (`compact_wave12b` active) |
| `mod24_grh_lean` Stage 2 (top-level `.lean`) | `5` | `0 / 5` | `0 / 5` | `5` | Waiting on Stage 1 (`796/796`) |
| `mod24_grh_lean` Stage 3 (`Print*Axioms.lean`) | `8` scripts (`86` decls) | Not yet run | N/A | `8` scripts | Waiting on Stage 2 (`5/5`) |
| `grh` (`src/*.lean`) | `803` | `301 / 803` (`grh_wave13b`, `37.5%`) | `301 / 803` (`37.5%`) | `502` | Ready frontier: `28` modules |

> **Verified vs. In-Progress Boundary:** Only modules listed as `OK` in completed wave reports (and present as valid non-stale `.olean` files `> 64` bytes with zero `BAD_RE` matches) are counted as verified cached progress. The `+5` delta between `compact_wave12` (`168/796`) and live disk (`173/796`) reflects an actively running `compact_wave12b_report.txt` (`12,133` bytes at snapshot time) and is not yet a closed wave report.

### Git Modification Footprint (Read-Only Check)

| Repository | `git status --short` Entries | Modified Files (`diff --shortstat`) | Untracked Files |
| --- | ---: | --- | ---: |
| `%USERPROFILE%\mod24_grh_lean\grh-lean` (`grh-compact` workspace) | `272` | `268 files changed, 2457 insertions(+), 849 deletions(-)` | `4` (`Mod24GRH.lean`, `Mod24GRHCore.lean`, `PrintMod24CoreAxioms.lean`, `PrintMod24UnconditionalAxioms.lean`) |
| `%USERPROFILE%\AllTheorems\.lake\packages\grh-lean` (`grh` workspace) | `340` | `340 files changed, 2593 insertions(+), 1497 deletions(-)` | `0` |

*Note: `grh-lean` at `mod24_grh_lean\grh-lean` contains 3 config updates in `grh-compact/` (`lake-manifest.json`, `lakefile.toml`, `lean-toolchain`), 3 in `grh/` (same trio), and `262` modified source files plus `2` untracked `.lean` modules under `grh-compact/src/`. `AllTheorems\.lake\packages\grh-lean` contains `337` modified files under `grh/src/` plus `3` config updates in `grh/`.*

---

## 2. Plain-English Glossary & Physical Analogies

| Term | Plain-English Meaning | Physical Analogy |
| --- | --- | --- |
| **`.olean`** | Lean's compiled binary snapshot of a checked `.lean` module (types, theorems, proof terms, and metadata). | A laminated blueprint sheet stamped "inspected and passed" so later builders do not have to re-verify every bolt. |
| **`LEAN_PATH`** | A semicolon-separated list of folders telling `lean.exe` where to look for already-built `.olean` files. | A shared parts warehouse catalog letting two workshops draw from the same pre-certified fastener bins instead of forging duplicates. |
| **Windows virtual commit / pagefile** | Total memory (`RAM + pagefile.sys`) that Windows promises processes may reserve before refusing new allocations (`std::bad_alloc` / mmap failures). | A construction site's total line of credit across cash on hand (RAM) and backup warehouse space (pagefile); exceeding it freezes cranes even when cash is not strictly zero. |
| **Topological DAG frontier** | The set of unbuilt modules whose local upstream imports are *all* already compiled into valid `.olean`s. | The active work floor on a skyscraper: you can pour floor 4 columns only where floor 3 slabs underneath have already cured. |
| **`whnf` / `isDefEq`** | Lean's kernel/elaborator routines that unfold definitions to "weak head normal form" (`whnf`) and check whether two expressions are definitionally equal (`isDefEq`). | Taking two wrapped algebraic machines apart gear by gear to confirm they perform the exact same operation; if a tactic leaves both tightly wrapped, disassembly spins endlessly. |
| **`maxHeartbeats`** | Deterministic work-unit budget limiting how many internal steps Lean may spend elaborating one declaration before aborting cleanly. | A stopwatch on an inspector's bench: setting it low (`200,000`) catches the exact slow step in ~15 seconds instead of waiting minutes for a hang. |
| **`sorryAx` / axiom purity** | Lean's internal placeholder axiom (`sorryAx`) emitted when a proof uses `sorry`/`admit`. Axiom purity checks that theorems depend only on `{propext, Classical.choice, Quot.sound}`. | An audit verifying every load-bearing beam rests on bedrock standards (`propext`, `Classical.choice`, `Quot.sound`) with zero temporary cardboard props (`sorryAx`). |
| **Stale transitive `.olean` pruning** | Deleting an `.olean` whenever its own `.lean` file *or any upstream dependency's `.olean`* is missing, tiny (`<= 64 B`), or newer than it. | Pulling every downstream inspection tag down the assembly line whenever an upstream drawing is revised, preventing mismatched assemblies. |

---

## 3. How We Accomplished This: Systems, Memory & Build Engineering

### 3.1 Reusing `AllTheorems`' Precompiled Mathlib `v4.37.1` Cache via `LEAN_PATH`

Compiling Mathlib `v4.37.1` separately for each repository would waste gigabytes of disk and hours of CPU. Instead, both `build_grh_bounded.py` and `wave_sweep.py` call `lean.exe` directly with `LEAN_PATH` pointed read-only at the 9 precompiled package libraries under `%USERPROFILE%\AllTheorems\.lake\packages\<pkg>\.lake\build\lib\lean`:

- `Cli`, `batteries`, `Qq`, `aesop`, `proofwidgets`, `importGraph`, `LeanSearchClient`, `plausible`, `mathlib`
- Plus the target repository's own `.lake\build\lib\lean`
- Plus `%USERPROFILE%\mod24_grh_lean` for `grh-compact` (so Stage 2/3 can import Stage 1 outputs and top-level modules)

**Exact Toolchain & Compiler Flags:**
```text
Executable: %USERPROFILE%\.elan\toolchains\leanprover--lean4---v4.37.1\bin\lean.exe
Flags:      --tstack=400000 --memory=16384
            -DautoImplicit=false -DrelaxedAutoImplicit=false
            -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true
            -DmaxHeartbeats=8000000 -DmaxRecDepth=8192
            -Dweak.linter.style.longFile=0
```

### 3.2 Overcoming Windows Virtual-Commit OOMs (Session 1 -> Session 2)

Each Mathlib `v4.37.1` `lean.exe` process commits roughly `8.2 GB` of virtual memory when loading Mathlib `.olean`s on Windows.

- **Session 1 Constraint (`40.7 GB` virtual commit limit):** Running parallel `lean.exe` processes exhausted Windows commit memory and caused allocation/mmap failures. Session 1's `<session-id>\scratch\wave_sweep.py` therefore enforced **strictly 1 `lean.exe` process at a time** (and `build_grh_bounded.py` defaults to `--workers 1`, allowing only `[1, 2]`).
- **Session 2 Upgrade (`79.16 GB` virtual commit):** With `C:\pagefile.sys` expanded to `49,152 MB` (`48 GB` allocated; `334 MB` in use, `336 MB` peak at snapshot), Windows exposed:
  - Total virtual commit: **`79.16 GB`** (`~69.9 GB` free at Session 2 launch `#1`; `68.80 GB` free at `21:10:11Z`)
  - Total physical RAM: **`31.16 GB`** (`~24.5 GB` free at launch `#1`; `23.50 GB` free at `21:10:11Z`)
- **Upgraded Runner (`<session-id>\scratch\wave_sweep.py`):**
  1. **Bounded parallelism:** `ThreadPoolExecutor` with `--workers` validated in `[1, 3]` (default `3`).
  2. **Dynamic Win32 memory guard:** Calls `kernel32.GlobalMemoryStatusEx` before launching each job and caps effective concurrency to `1` whenever `FreeVirtGB < 30.0` or `FreePhysGB < 10.0`.
  3. **Stray-process check:** Runs `tasklist /FI "IMAGENAME eq lean.exe" /NH` at startup and aborts if any stray `lean.exe` is already alive.
  4. **Automatic solo retry:** Matches `RETRY_SOLO_RE` (`failed to allocate|failed to read file|std::bad_alloc|out of memory|memory exhausted|insufficient memory`) and re-runs affected modules sequentially with zero concurrency after the parallel pool exits.
  5. **In-flight fixer protection:** Supports `--only`, `--only-file`, `--exclude`, `--exclude-file`, and `--force` so `builder` never compiles a `.lean` file being actively edited by a fixer.
  6. **Structured telemetry:** Emits JSON sidecar reports (`--json-out`) recording `built`, `total_cached`, `failed`, `timeouts`, `axiom_flagged`, `solo_retried`, and `ready_now`.

### 3.3 Stale Transitive `.olean` Pruning & Zero-`sorry` Enforcement

Two standalone fixed-point cleanup scripts—`clean_stale_oleans.py` (`grh`) and `clean_stale_compact_oleans.py` (`grh-compact`), both under `<session-id>\`—repeatedly sweep the full dependency graph until no stale file remains:

- Removes any `.olean` with `size <= 64` bytes or `st_mtime < src_mtime` (`stale_self`).
- Removes any `.olean` whose imported local dependency lacks a valid `.olean` or has `st_mtime > parent.st_mtime` (`stale_dep`).
- Verifies post-conditions `stale_self=0`, `stale_dep=0`.

The Session 2 `wave_sweep.py` performs the same fixed-point pruning automatically on startup (skipping excluded in-flight files). On every compilation, it also enforces:

- **`BAD_RE` rejection:** `declaration uses 'sorry'|uses 'admit'|custom axiom|unknown axiom|\bsorryAx\b` (case-insensitive).
- **Mandatory unlink (`safe_unlink` with 5 retries for Windows file locks):** Deletes `.olean` on any non-zero exit code, `BAD_RE` match, or timeout.
- **Comment-stripped `axiom` source check (`AXIOM_DECL_RE`):** Flags any compiled module containing a raw `axiom` declaration for audit review (`0` flagged in `compact_wave12` and `grh_wave13b`).
- **Stage 3 final audit (`build_grh_bounded.py`):** Runs all `8` `Print*Axioms.lean` scripts (`86` `#print axioms` checks) and asserts programmatically that every reported axiom is in `ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}` with zero `SORRY_RE` matches.

### 3.4 Profiler-Guided Timeout Elimination (`profile_lean.py`)

When a module hits the `120s` wave-sweep timeout, `<session-id>\scratch\profile_lean.py` re-runs it solo (after checking `tasklist` for zero stray `lean.exe`) with `-DmaxHeartbeats=200000 -Dprofiler=true` and a `45s` timeout cap. Lowering the heartbeat ceiling by `40x` (from `8M` to `200k`) converts multi-minute black-box hangs into deterministic `14–19s` diagnostics identifying the exact offending line and tactic (`calc`, `nlinarith`, `bound`, `fun_prop`, `whnf`, `isDefEq`).

---

## 4. Swarm Architecture & Coordination Protocol

```mermaid
flowchart TD
    C["coordinator (Task dispatch, pause/resume, wave oversight)"]
    M["monitor (Stall detection via swarm_monitor)"]
    B["builder (Sole lean.exe compiler & profiler; max 3 workers)"]
    CA["compact-a (grh-compact: Adelic, CM, Cyclotomic, General, GLn, LocalGL, Weil, New)"]
    CB["compact-b (grh-compact: Analytic, ClassField, Cohomology, DiscreteSeries, GaloisRep, PadicComparison, PadicHodge, Shimura)"]
    GA["grh-a (grh: Adelic, CM, Cyclotomic, DiscreteSeries, General, GLn, LocalGL, Weil, New)"]
    GB["grh-b (grh: Analytic, ClassField, Cohomology, GaloisRep, PadicComparison, PadicHodge, Shimura)"]
    D["docs (SWARM_PORT_DOCUMENTATION.md only; read-only git/logs)"]

    C -->|"Briefs & policy"| B
    C -->|"Domain partitions"| CA
    C -->|"Domain partitions"| CB
    C -->|"Domain partitions"| GA
    C -->|"Domain partitions"| GB
    C -->|"Doc brief #17"| D
    M -.->|"Stall wakeups"| B
    B -->|"Compact errors / assignments"| CA
    B -->|"Compact errors / assignments"| CB
    B -->|"GRH errors & profiles"| GA
    B -->|"GRH errors"| GB
    CA -->|"@builder [done]"| B
    CB -->|"@builder [done]"| B
    GA -->|"@builder [done]"| B
    GB -->|"@builder [done]"| B
    B -->|"Wave summaries"| C
```

### Anti-Collision & Safety Guarantees

1. **Single-compiler discipline:** Only `@builder` invokes `lean.exe` or `profile_lean.py`. Fixers (`compact-a`, `compact-b`, `grh-a`, `grh-b`) and `@docs` never run `lean.exe` or `lake`.
2. **Builder read-only source rule:** `@builder` never edits `.lean` files.
3. **Disjoint domain-prefix ownership:** Every source directory maps to exactly one fixer per repo, preventing concurrent edits to the same `.lean` file. *(Session 2 `#2–#5` broadened domain coverage versus Session 1 `#2–#5` to include `Adelic`/`CM`/`Cyclotomic`/`LocalGL`/`New` on `grh-a`, `Analytic` on `grh-b`, `GLn`/`LocalGL` on `compact-a`, and `Cohomology`/`GaloisRep`/`Shimura` on `compact-b`.)*
4. **`--exclude` / `--only` guards:** In Session 2, `@builder` excludes files assigned to fixers (e.g., `QuadricBlocks.lean` and `HighestVectorExtension.lean` during `grh_wave13b`) until the owning fixer posts `[done]`.
5. **Peer-to-peer `[done]` handoffs:** Fixers tag `@builder [done]` directly and avoid waking `@coordinator` on intermediate edits, conserving turns and context.
6. **Clean pause/resume across sessions:** Session 1 ended cleanly at `#52–#53` (Dec 25, 2026) with `0` `lean.exe` processes and `0` background tasks; Session 2 resumed from the exact saved disk state (`155/796` `grh-compact` including `#50` `ReductionModP` pending verify, `274/803` `grh`) on Dec 26, 2026.
7. **Model policy update:** Sessions 1 and initial Session 2 briefs (`#1–#6`) pinned workers to Gemini models only; the user lifted that restriction at Session 2 `#9` (`2026-12-26 12:56:59`), permitting Claude models if needed (no switch was required during Session 2 `#1–#17`).

---

## 5. Wave-by-Wave Progress Timeline

### 5.1 `grh` Repository (`803` `src/*.lean` modules)

| Phase / Wave | Date / Source Log | Start Cached | Built (`OK`) | End Cached | Failed / Timeout | Notes |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| Wave 0 | `2026-12-24` (`wave0_sweep_report.txt`) | `12` | `42` | `54 / 803` | `15` | Initial frontier sweep |
| Wave 1 | `2026-12-24` (`wave1_sweep_report.txt`) | `66` | `28` | `94 / 803` | `18` | `+12` pre-wave fixed modules cached before sweep |
| Wave 2 | `2026-12-24` (`wave2_sweep_report.txt`) | `102` | `11` | `113 / 803` | `11` | `+8` pre-wave fixed modules cached before sweep |
| Wave 3 | `2026-12-24` (`wave3_sweep_report.txt`) | `113` | `4` | `117 / 803` | `10` | Sequential frontier pass |
| Wave 4 | `2026-12-24` (`wave4_sweep_report.txt`) | `117` | `21` | `138 / 803` | `10` | Unblocked wave cascade |
| Wave 5 | `2026-12-24` (`wave5_sweep_report.txt`) | `138` | `17` | `155 / 803` | `14` | Unblocked wave cascade |
| Wave 6 | `2026-12-24` (`wave6_sweep_report.txt`) | `155` | `14` | `169 / 803` | `10` | Unblocked wave cascade |
| Wave 7 | `2026-12-24` (`wave7_sweep_report.txt`) | `169` | `10` | `179 / 803` | `6` | Unblocked wave cascade |
| Wave 8 | `2026-12-24` (`wave8_sweep_report.txt`) | `179` | `4` | `183 / 803` | `4` | Narrow frontier |
| Wave 9 | `2026-12-24` (`wave9_sweep_report.txt`) | `183` | `1` | `184 / 803` | `4` | Bottleneck cleared in next fix batch |
| Wave 10 | `2026-12-24` (`wave10_sweep_report.txt`) | `184` | `10` | `194 / 803` | `11` | Re-opened wider DAG |
| Wave 11 | `2026-12-24` (`wave11_sweep_report.txt`) | `194` | `9` | `203 / 803` | `14` | Unblocked wave cascade |
| Wave 12 | `2026-12-24` (`wave12_sweep_report.txt`) | `203` | `28` | `231 / 803` | `22` | Last pre-swarm wave |
| Session 1 Verify R1 | `2026-12-25` (`verify_round1_stdout.log`) | — | `9 / 18` | — | `9` (`8` rc=1, `1` timeout) | Sequential verify; `GramFibre` hit `300.6s` |
| Session 1 Verify R2 | `2026-12-25` (`verify_round2_stdout.log`) | — | `4 / 9` | — | `5` (`4` rc=1, `1` timeout) | `GramFibre` hit `120.5s`; `TIME=296.7s` (both repos) |
| Session 1 Round-3 + Wave 13 | `2026-12-25` (`#53`, `grh_wave13_report.txt`) | `253`* | `21` | `274 / 803` | `15` (`13` rc=1, `2` timeouts) | All 5 R2 failures cleared (`GramFibre` `6.4s`); paused mid-Round-2 |
| **Session 2 Wave 13b** | `2026-12-26` (`grh_wave13b_report.txt`, `grh_wave13b.json`) | `274` | **`27`** | **`301 / 803`** | **`26`** (`23` rc=1, `3` timeouts) | `342.9s`, `3` workers, `0` solo retries, `0` axiom flags; `28` ready |

*\*Note: Between `wave12` (`231/803`, `22` failed) and Session 1 `verify_round1` (`18` `grh` modules tested), `4` modules are absent from the `verify_round1` list; exact pre-swarm `+4` logs are outside the retained `wave0..12` report set, so we derive `274 - 21 = 253` directly from `#53` rather than guessing intermediate runs.*

### 5.2 `grh-compact` Repository (`796` `src/*.lean` modules)

| Phase / Wave | Date / Source Log | Start Cached | Built (`OK`) | End Cached | Failed / Timeout | Notes |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| Compact Wave 0 | `2026-12-24` (`compact_wave0_report.txt`) | `11` | `9` | `20 / 796` | `13` | Initial Stage 1 sweep |
| Compact Wave 1 | `2026-12-24` (`compact_wave1_report.txt`) | `20` | `11` | `31 / 796` | `10` | Stale cleanup ran beforehand |
| Compact Wave 2 | `2026-12-24` (`compact_wave2_report.txt`) | `31` | `9` | `40 / 796` | `16` | Unblocked wave cascade |
| Compact Wave 3 | `2026-12-24` (`compact_wave3_report.txt`) | `40` | `17` | `57 / 796` | `19` | Unblocked wave cascade |
| Compact Wave 4 | `2026-12-24` (`compact_wave4_report.txt`) | `57` | `15` | `72 / 796` | `15` | Unblocked wave cascade |
| Compact Wave 5 | `2026-12-24` (`compact_wave5_report.txt`) | `72` | `8` | `80 / 796` | `17` | Unblocked wave cascade |
| Compact Wave 6 | `2026-12-24` (`compact_wave6_report.txt`) | `80` | `16` | `96 / 796` | `21` | Unblocked wave cascade |
| Compact Wave 7 | `2026-12-24` (`compact_wave7_report.txt`) | `96` | `8` | `104 / 796` | `20` | Unblocked wave cascade |
| Compact Wave 8 | `2026-12-24` (`compact_wave8_report.txt`) | `104` | `16` | `120 / 796` | `15` | Unblocked wave cascade |
| Compact Wave 9 | `2026-12-24` (`compact_wave9_report.txt`) | `120` | `5` | `125 / 796` | `16` | Unblocked wave cascade |
| Compact Wave 10 | `2026-12-24` (`compact_wave10_report.txt`) | `125` | `13` | `138 / 796` | `15` | Unblocked wave cascade |
| Compact Wave 11 | `2026-12-24` (`compact_wave11_stdout.log`) | `138` | `3` | `141 / 796` | `15` | Stopped before final summary line |
| Session 1 Verify R1 | `2026-12-25` (`verify_round1_stdout.log`) | `141` | `6 / 15` | `147 / 796` | `9` | Sequential verify (`1` worker) |
| Session 1 Verify R2 | `2026-12-25` (`verify_round2_stdout.log`) | `147` | `2 / 9` | `149 / 796` | `7` | `FrameAction` & `RealPlaceSymbols` OK |
| Session 1 Round-3 | `2026-12-25` (`#21, #23, #24, #49, #53`) | `149` | `6 / 7` | `155 / 796` | `1` (`ReductionModP`) | `#50` edit queued for Session 2 |
| **Session 2 Wave 12** | `2026-12-26` (`compact_wave12_report.txt`, `.json`) | `155` | **`13`** | **`168 / 796`** | **`20`** (`11` rc=1, `9` timeouts) | `538.9s`, `3` workers, `0` solo retries, `0` axiom flags; `ReductionModP` OK |
| Session 2 Wave 12b *(active)* | `2026-12-26` (`compact_wave12b_report.txt`, `12,133 B`) | `168` | *in flight* | `173 / 796` (live disk) | *pending* | Running at `21:10:11Z` — not yet closed |

---

## 6. Mathlib `v4.35.0 -> v4.37.1` Migration & Performance Pattern Catalog

Every pattern below is directly evidenced from Swarm Session 1 (`#1–#53`) and Session 2 (`#1–#17`) board fixes.

| # | Break / Bottleneck (`v4.35.0 -> v4.37.1`) | Root Cause | Verified Fix Pattern | Example Module(s) |
| ---: | --- | --- | --- | --- |
| 1 | `AlgHom.mk` field count mismatch | `AlgHom.mk` expects 3 explicit fields (or record syntax fills default `map_smul'`) | Use `{ toRingHom := ..., commutes' := ... }` | `DepthVanishing.lean`, `SmoothnessCriterion.lean` |
| 2 | `RingHom.ker` / `Ideal.map_top` given `AlgHom` | Stricter coercion from `AlgHom` to `RingHom` | Pass `.toRingHom` explicitly (`ker f.toRingHom`, `map_top f.toRingHom`, `injective_iff_ker_eq_bot f.toRingHom`) | `DepthVanishing.lean`, `ArtinSchreierSequence.lean`, `GaloisCovers.lean` |
| 3 | `FreeAbelianGroup` missing / renamed | Replaced in Mathlib v4.37.1 | Replace with `FreeAddCommGroup` | `ChernClass.lean`, `ToricTower.lean` |
| 4 | `DivisibleBy` -> `IsDivisibleBy` | Class rename (with legacy dependency exception) | Migrate to `IsDivisibleBy`, or supply local `DivisibleBy ℝ ℤ` where downstream files still require `[DivisibleBy (Additive C) ℤ]` (e.g., `ProfiniteCharacters.lean:399`) | `CMSplittingCharacters.lean` |
| 5 | `enorm` / `nnnorm_prod` renames | API normalized to camelCase `eNorm` / `nnNorm` | Use `eNorm_eq_nnNorm`, `nnNorm_prod`, `.eNorm`, `ofReal_integral_norm_eq_lintegral_eNorm`, `Real.ofReal_le_eNorm`, `eNorm_integral_le_lintegral_eNorm` | `FloorMeasures.lean` |
| 6 | `MultilinearMap` argument shift | Semilinear ring-hom slot required explicitly | `MultilinearMap ℕ` -> `MultilinearMap (RingHom.id ℕ)` | `OnePrime.lean` |
| 7 | `Matrix.toBlock` predicate mismatch | `simp` normalizes `¬l ≤ floorOf` to `floorOf < l`, leaving `outside` unmatched | Align predicate definition to `(floorOf · < l)` matching `twoBlockTriangular_det'` | `FloorMeasures.lean` |
| 8 | Ambiguous `mem_sup_left` | Both `Subgroup` and `Submodule` expose `mem_sup_left` | Qualify `Subgroup.mem_sup_left` or `Submodule.mem_sup_left` | `Chebotarev.lean`, `FittingDuality.lean` |
| 9 | `ConcreteCategory.ofHom` / `AlgHom` target-`Algebra` ambiguity | Under `open ConcreteCategory`, `ofHom` loses target `CommAlg` instance | Use repo idiom `CommAlg.homOfRingHom` (or qualified `CommAlgCat.ofHom (R := ...) (X := ...) (Y := ...)`) | `AlmostDescent.lean` |
| 10 | Missing explicit arguments on Mathlib lemmas | Implicit/instance synthesis tightened in v4.37.1 | Pass explicit args: `WittVector.mk p ...`, `Finset.sum_range F`, `(Submodule.Quotient.mk_eq_zero I)`, `cfc_congr (f := ...) (g := ...)`, `Ideal.IsPrime.one_notMem z.1.isPrime`, `w.supportFinset`, `ArithmeticFunction.vonMangoldt` | `BdR.lean`, `StickelbergerInteger.lean`, `TangentNakayama.lean`, `ExpSurjective.lean`, `ReductionModP.lean`, `LaurentAlternants.lean`, `AuxiliaryPrimes.lean` |
| 11 | Misc. v4.37.1 API shifts & deprecations | Lemma moves/renames | `mem_sphere_zero_iff_norm` (unqualified), `Complex.ofNat_re`/`re_ofNat`, dot-notation `·.coeff i`, `.toContinuousLinearMap`, `Matrix.one_apply`, `lintegral_prod_symm'` requiring `Measurable`, `integral_pos_of_integrable_nonneg_ne_zero`, `Complex.exp_intCast_mul` | `AuxiliaryPrimes.lean`, `SplitHecke.lean`, `OscillatorPair.lean`, `SemisimpleRepresentations.lean`, `GramFibre.lean`, `HighestVectorExtension.lean` |
| 12 | `whnf` / `isDefEq` / tactic timeouts (`calc`, `nlinarith`, `bound`, `grind`, `fun_prop`) | Large local contexts blow up Simplex/automation search or trigger deep `whnf` unfolding | Profile at `-DmaxHeartbeats=200000 -Dprofiler=true`; replace slow `calc` with explicit `h1`/`h2`/`h3`/`h4`, `nlinarith`/`linarith` with `mul_le_mul` + `linarith only [...]`, `bound` with direct monotonicity lemmas, `grind` with explicit induction/`linarith`/`omega`, and `fun_prop` with `Continuous.*` / `AnalyticAt.*` | `GramFibre.lean`, `AuxiliaryPrimes.lean`, `SigmaFunction.lean`, `QuadricBlocks.lean`, `HighestVectorExtension.lean`, `LaurentAlternants.lean`, `HighestVectors.lean`, `KummerLine.lean`, `NearOne.lean` |

---

## 7. Complete Per-Worker Swarm Action Ledger (Sessions 1 & 2)

### Highlighted Verified & Profiled Speedup Wins

| Module | Before | Profiler Diagnosis (`200k` hb) | After |
| --- | --- | --- | --- |
| `Lib/DiscreteSeries/Haar/GramFibre.lean` | **`>300.6s`** (R1) / **`>120.5s`** (R2) | `19.4s` — `whnf` timeouts at L206 (`of_measurePreserving` `12.4s`), L333 (`map_prod` `6.68s`), L423 (`11.3s`) | **`6.4s` OK** (`>18.8x` faster vs `120.5s`; `>46.9x` vs `300.6s`) |
| `Lib/Analytic/Primes/AuxiliaryPrimes.lean` | **`>177s`** (hung past L183) | `18.3s` — L224/L227 `nlinarith`/`linarith` (`Gauss.getTableauImp`); then `16.5s` — L281 `bound` (`whnf`) | **`15.3s` OK** (`>11.6x` faster vs `177s`) |
| `Lib/CM/Sigma/SigmaFunction.lean` | **`125.1s`** (FAIL) | Slow `module`/unification in `harg` & `calc` | **`15.6s`** (`8.0x` faster; final L66 `mul_assoc` OK per `#53`) |
| `Lib/DiscreteSeries/Bruhat/QuadricBlocks.lean` | **`>120.5s`** (Wave 13) | **`14.4s`** — L134 `calc` (`7.4s`, `whnf`), L217/L268 `calc` (`8.19s`, `whnf`/`isDefEq`) | Edited by `@grh-a` (`#15`), awaiting verification |
| `Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean` | **`>120.5s`** (Wave 13) | **`16.1s`** — L621 `calc` (`8.29s`, `whnf`), L676/L713 `fun_prop` (`6.25s`) + `simpa` (`3.24s`) | Edited by `@grh-a` (`#15`), awaiting verification |

### Per-Agent Ledger

#### `@builder` (Sole Lean compiler, profiler & wave runner)
- **Session 1:** Verified `verify_round1` (`15/33` OK, `717.8s`) and `verify_round2` (`6/18` OK, `296.7s`); profiled `GramFibre.lean` (`19.4s`) and `AuxiliaryPrimes.lean` (`18.3s` and `16.5s`); iteratively verified Round-3 fixes across both repos (`TangentNakayama`, `ExpSurjective`, `StickelbergerInteger`, `SigmaFunction`, `BdR`, `AuxiliaryPrimes`, `SemisimpleRepresentations`, `GramFibre`, `AlmostDescent`, `FloorGroups`, `BlockFittingBound`); built single-worker `wave_sweep.py` and ran `grh` Wave 13 (`274/803`, `+21` built, `15` failed/timeout) before clean pause (`#53`).
- **Session 2:** Upgraded `wave_sweep.py` (`--workers 3`, `GlobalMemoryStatusEx` guard, `tasklist` check, `RETRY_SOLO_RE`, `--only`/`--exclude`/`--force`, `--json-out`) and built `profile_lean.py`; ran **`grh-compact` Wave 12** (`155 -> 168/796`, `+13` built including `ReductionModP`, `20` failed, `538.9s`); profiled `QuadricBlocks.lean` (`14.4s`) and `HighestVectorExtension.lean` (`16.1s`); ran **`grh` Wave 13b** (`274 -> 301/803`, `+27` built, `26` failed, `342.9s`); dispatched `compact_wave12b` (active at `21:10:11Z`).

#### `@compact-a` (`grh-compact` domains: `Adelic`, `CM`, `Cyclotomic`, `General`, `GLn`, `LocalGL`, `Weil`, `New`)
- **Session 1 (`#16, #22, #26`):** `SigmaFunction.lean` (unfold `riemannPhase`, drop `module`, fix `mul_assoc`; `125.1s -> 15.6s`, OK), `StickelbergerInteger.lean` (`Finset.sum_range F`, `ZMod.natCast_zmod_val`, `add_assoc`; `11.9s` OK), `TangentNakayama.lean` (`Submodule.Quotient.mk_eq_zero I`; `6.9s` OK), `ExpSurjective.lean` (explicit `f`/`g` on `cfc_congr`; `8.3s` OK).
- **Session 2 (`#14` — Wave 12 rc=1 edits, 5 files):** `Nabla.lean` (`aeval_X_left_apply`), `FittingDuality.lean` (`Submodule.mem_sup_left`), `LocalDefs.lean` (`hi y ▸ hs (h.2.2 hy)`), `DisjointUnions.lean` (named `induction`, explicit `ShortExact`, dropped `solve_by_elim`), `TwistingData.lean` (indentation + `by_cases i = j`).

#### `@compact-b` (`grh-compact` domains: `Analytic`, `ClassField`, `Cohomology`, `DiscreteSeries`, `GaloisRep`, `PadicComparison`, `PadicHodge`, `Shimura`)
- **Session 1 (`#17, #25, #38, #42, #48, #50`):** `BdR.lean` (`WittVector.mk p ...`; `15.6s` OK), `AuxiliaryPrimes.lean` (fixed L142–183 APIs, replaced L212–252 `nlinarith`/`linarith`, L256–305 `grind`/`nlinarith`, qualified `ArithmeticFunction.vonMangoldt`, removed L265/L281/L304 `bound`/`grw`; **`>177s -> 15.3s` OK**), `ReductionModP.lean` (explicit `h1`, `z.1.isPrime`, `congrArg` on `e.inv_hom_id` bridging `Localizations`/`AtPrime`; **verified OK in Session 2 Wave 12**).
- **Session 2 (`#16` — Wave 12 rc=1 edits, 6 files):** `LaurentAlternants.lean` (`eq_comm`, `supportFinset`, `linarith`), `HighestVectors.lean` (`hbot`/`hne`, Casimir diagonal bound replacing `grind`), `HolomorphicExtension.lean` (explicit `s` for `AnalyticOnNhd.continuousOn`), `KummerLine.lean` (`algebraMap A S` + explicit `calc` replacing `grind`), `NearOne.lean` (well-founded induction replacing `grind`), `ThetaOrthogonality.lean` (swapped `LatticeForm.sizesPred v B`).

#### `@grh-a` (`grh` domains: `Adelic`, `CM`, `Cyclotomic`, `DiscreteSeries`, `General`, `GLn`, `LocalGL`, `Weil`, `New`)
- **Session 1 (`#14, #18, #29, #35, #40`):** `FloorGroups.lean` (explicit `ite_eq_left`/`ite_eq_right` replacing `simpa`), `BlockFittingBound.lean` (`simp [hx, Ne.symm hx]`), `GramFibre.lean` (explicit `LeFibreMeasure.of_measurePreserving`/`map_prod` args, removed `[IsHermitianInvolution J]` from `omit`, `Measurable` for `lintegral_prod_symm'`, `DecidableEq s`, explicit `lintegral_prod`; **`>300.6s / >120.5s -> 6.4s` OK**).
- **Session 2 (`#8` — Wave 13 fixes, 6 files):** `FloorMeasures.lean` (OK in W13b), `OscillatorPair.lean` (OK in W13b), `SplitHecke.lean` (OK in W13b), `SmoothnessCriterion.lean` (OK in W13b), `OnePrime.lean` (`rc=1`, `7.0s` in W13b — follow-up needed), `GaloisCovers.lean` (`rc=1`, `8.7s` in W13b — follow-up needed).
- **Session 2 (`#15` — timeout optimizations, 2 files, pending verification):** `QuadricBlocks.lean` (replaced L134 & L217/L268 `calc` with `h1..h4`, dropped `fun_prop`), `HighestVectorExtension.lean` (replaced L621 `calc` + L676/L713 `fun_prop` with explicit `h1..h3`, `h_toCircle`/`h_d`/`h_w`/`hΘ`/`h_int`).

#### `@grh-b` (`grh` domains: `Analytic`, `ClassField`, `Cohomology`, `GaloisRep`, `PadicComparison`, `PadicHodge`, `Shimura`)
- **Session 1 (`#19, #30, #34, #39, #44`):** `SemisimpleRepresentations.lean` (`Matrix.one_apply`; `8.1s` OK), `AlmostDescent.lean` (`zero_mul w`, `RingHom.id ↑A.obj`, `CommAlg.homOfRingHom` replacing `ofHom (AlgHom.mk ...)` at L754/L764/L786, qualified `CommAlgCat.ofHom` at L843; OK per `#53`).
- **Session 2 (`#7` — Wave 13 fixes, 7 files):** `DepthVanishing.lean` (OK in W13b), `ChernClass.lean` (OK in W13b), `ArtinSchreierSequence.lean` (OK in W13b), `CMSplittingCharacters.lean` (OK in W13b), `Chebotarev.lean` (OK in W13b), `ToricTower.lean` (`rc=1`, `15.1s` in W13b — follow-up needed), `LieExponential.lean` (`rc=1`, `11.1s` in W13b — follow-up needed).

#### `@monitor` (Stall watchdog, `swarm_monitor` skill)
- **Session 1 (`#7, #20, #51`):** Fired 3 clean stall checks on `@builder` during waits and stayed silent once paused (`#52`).
- **Session 2 (`#10`):** Fired 1 stall check at `12:58:58`, prompting `@builder`'s `task-11` status update (`#11` at `12:59:11`).

#### `@docs` (Documentation owner)
- **Session 2 (`#17`):** Authored this report (`SWARM_PORT_DOCUMENTATION.md`) strictly from verified logs, board history, scripts, and read-only git/filesystem queries.

---

## 8. Verification Scope Boundary ("What Lean Proves vs. Does Not Prove") & Reproduction Commands

### Scope Boundary

- **What Lean 4 Kernel Verification Proves (once completed):** Each module exiting `0` with zero `sorry`/`admit` warnings produces an `.olean` whose proofs were checked by the Lean `v4.37.1` kernel; Stage 3 (`build_grh_bounded.py`) additionally asserts that all `86` `#print axioms` declarations across all `8` `Print*Axioms.lean` scripts depend exclusively on subsets of `{propext, Classical.choice, Quot.sound}` with zero `sorryAx`.
- **What Lean 4 Verification Does NOT Prove:**
  1. Unbuilt modules remain unverified on `v4.37.1`: at `2026-12-26T21:10:11Z`, `grh-compact` is at `173/796` `.olean`s on disk (`168/796` in closed `compact_wave12` report; `0/5` top-level `mod24_grh_lean` `.olean`s; `0/8` Stage 3 axiom scripts run), and `grh` is at `301/803` (`502` remaining).
  2. Kernel checking certifies only the exact Lean statements written in those files — not external Python scripts, hardware execution, physical interpretations, or any claim not formally stated inside the audited theorems.
  3. Source-level `AXIOM_DECL_RE` checks in `wave_sweep.py` are heuristic warnings; final axiom certification rests exclusively on Stage 3 `#print axioms` output.

### Exact PowerShell 5.1 Reproduction Commands

*(Read-only safety note: do not run `lean.exe` concurrently with an active `@builder` sweep. No `&&` or `||` operators are used.)*

```powershell
# 1. Verify no stray lean.exe process is running
Get-Process lean -ErrorAction SilentlyContinue

# 2. Check Windows RAM and virtual commit headroom
$os = Get-CimInstance Win32_OperatingSystem
"{0:N2} GB free virt / {1:N2} GB total | {2:N2} GB free phys / {3:N2} GB total" -f `
  ($os.FreeVirtualMemory/1MB), ($os.TotalVirtualMemorySize/1MB), `
  ($os.FreePhysicalMemory/1MB), ($os.TotalVisibleMemorySize/1MB)

# 3. Clean stale transitive .olean caches (fixed-point pass)
python %USERPROFILE%\.gemini\antigravity-cli\brain\<session-id>\clean_stale_compact_oleans.py
python %USERPROFILE%\.gemini\antigravity-cli\brain\<session-id>\clean_stale_oleans.py

# 4. Run bounded multi-worker frontier sweep (auto-throttles to 1 if FreeVirtGB < 30 or FreePhysGB < 10)
python %USERPROFILE%\.gemini\antigravity-cli\brain\<session-id>\scratch\wave_sweep.py `
  --repo compact --workers 3 --timeout 120 --max-rounds 5 `
  --report %USERPROFILE%\mod24_grh_lean\compact_sweep_report.txt `
  --json-out %USERPROFILE%\mod24_grh_lean\compact_sweep.json

python %USERPROFILE%\.gemini\antigravity-cli\brain\<session-id>\scratch\wave_sweep.py `
  --repo grh --workers 3 --timeout 120 --max-rounds 5 `
  --report %USERPROFILE%\mod24_grh_lean\grh_sweep_report.txt `
  --json-out %USERPROFILE%\mod24_grh_lean\grh_sweep.json

# 5. Profile any single timeout module (200k heartbeats, 45s cap)
python %USERPROFILE%\.gemini\antigravity-cli\brain\<session-id>\scratch\profile_lean.py `
  --repo grh --mod Lib.DiscreteSeries.Bruhat.QuadricBlocks `
  --heartbeats 200000 --timeout 45 `
  --out %USERPROFILE%\mod24_grh_lean\prof_QuadricBlocks.txt

# 6. Final Stage 1 (796) + Stage 2 (5 top-level) + Stage 3 (8 axiom scripts / 86 decls)
python %USERPROFILE%\mod24_grh_lean\build_grh_bounded.py --workers 1 --report %USERPROFILE%\mod24_grh_lean\final_audit_report.txt
```

---

## 9. Final Verified Completion Addendum (Session 3 — `2026-12-27T23:12:13Z`)

Session 3 (`<session-id>`, resumed from Session 2 `<session-id>` at `634/796` `grh-compact` and `803/803` `grh`) completed the remaining `162` `grh-compact` modules across `221` recorded wave runs (`compact_wave20.json` through `compact_wave234.json`), then ran and passed Stage 2 and Stage 3 in full.

### Final Disk & Audit Verification

| Target | Total Scope | Verified `.olean`s / Checks | On-Disk Size | Result |
| --- | ---: | ---: | ---: | --- |
| `grh` (`AllTheorems\.lake\packages\grh-lean\grh`) | `803` | **`803 / 803`** | `2,273.0 MB` | Verified (`0` errors, `0` sorry) |
| Stage 1: `grh-compact` (`grh-lean\grh-compact\src`) | `796` | **`796 / 796`** | `2,586.5 MB` | `failed=0`, `timeouts=0`, `axiom_flagged=0` |
| Stage 2: top-level `mod24_grh_lean/*.lean` | `5` | **`5 / 5`** | `4.9 MB` | Built cleanly (`5.5s–7.5s` each) |
| Stage 3: `Print*Axioms.lean` | `8` scripts | **`86 / 86` declarations** | — | `passed=True` (standard axioms only, `0 sorry`) |

### Session 3 Wave Milestones (`compact_wave*.json`)

- `compact_wave20.json`: `636 / 796` (resume verification wave)
- `compact_wave27.json`: `650 / 796`
- `compact_wave84.json`: `700 / 796`
- `compact_wave157.json`: `754 / 796` (`+8` cascade)
- `compact_wave227.json`: `790 / 796`
- `compact_wave234.json`: **`796 / 796`** (`New.Main` `10.9s`, `Main` `5.4s`, `Mod24GRH` `5.4s`)

### Final Read-Only Git Diff Footprint

| Repository | `git diff --shortstat` | Untracked Files |
| --- | --- | ---: |
| `%USERPROFILE%\mod24_grh_lean\grh-lean` | `522 files changed, 26135 insertions(+), 5064 deletions(-)` | `4` (`Mod24GRH.lean`, `Mod24GRHCore.lean`, `PrintMod24CoreAxioms.lean`, `PrintMod24UnconditionalAxioms.lean`) |
| `%USERPROFILE%\AllTheorems\.lake\packages\grh-lean` | `504 files changed, 6239 insertions(+), 2697 deletions(-)` | `0` |

### Multi-Model Attribution Summary (Session 3)

- `#1–#49` (`634 → 649/796`): `gemini-helium-xhigh` (all workers).
- `2026-12-27T16:34:03Z` / `16:36:10Z` (`#50`, `#56`): waiting fixers switched to `claude-opus-5-5-high` (`monitor` → `claude-sonnet-5-5-high`); `#62` (`GridParameters`, `ComplexGauge`) completed on `claude-opus-5-5-high`.
- `2026-12-27T16:39:14Z–16:40:18Z` (`#64–#65`): rolled back after third-party Claude `429` to Gemini (`builder` → `gemini-helium-high`, `monitor` → `gemini-helium-low`).
- `2026-12-27T16:49:47Z` (`#85`, `#100`): scaled to 8 agents on Google AI Ultra (`fixer-rows` & `fixer-exchange` on `gemini-4-neon-xhigh`, `fixer-endgame`/`fixer-lib`/`fixer-seesaw` on `claude-opus-5-5-high`).
- `2026-12-27T17:09:29Z–17:09:44Z` (`#119`): after 5-hour third-party Claude cap (`429`), all 6 fixers consolidated on `gemini-4-neon-xhigh` through completion (`#626–#627`).
- Full chronological prompt/action ledger: [docs/PROMPT_ACTION_LOG.md](docs/PROMPT_ACTION_LOG.md).

### Final Stage 3 Axiom Audit (`final_audit_report.txt`)

- `PrintAxioms`: `5` declarations verified (standard axioms only, `0 sorry`)
- `PrintMod24CoreAxioms`: `18` declarations verified (standard axioms only, `0 sorry`)
- `PrintMod24UnconditionalAxioms`: `3` declarations verified (standard axioms only, `0 sorry`)
- `PrintAnalyticBridgeAxioms`: `20` declarations verified (standard axioms only, `0 sorry`)
- `PrintExplicitAndGapsAxioms`: `12` declarations verified (standard axioms only, `0 sorry`)
- `PrintPureMathAxioms`: `8` declarations verified (standard axioms only, `0 sorry`)
- `PrintMod24AndOddPerfectAxioms`: `10` declarations verified (standard axioms only, `0 sorry`)
- `PrintEulerGoldbachAxioms`: `10` declarations verified (standard axioms only, `0 sorry`)

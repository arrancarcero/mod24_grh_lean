"""Memory-bounded topological Lean 4.37.1 builder for mod24_grh_lean.

Supports Windows, Linux, and macOS (uses lean.exe/`;` on Windows and lean/`:` on POSIX).

Stages (when --roots includes Main and Mod24GRH and --limit 0):
  1. Topological build of grh-compact/src modules using AllTheorems' read-only v4.37.1 LEAN_PATH
     (or grh-lean/grh-compact/.lake/packages when AllTheorems is absent) and transitive local
     dependency mtime propagation.
  2. Topological build of the 5 top-level mod24_grh_lean/*.lean modules into
     <REPO_ROOT>/<Mod>.olean.
  3. Full axiom audit across all 8 Print*Axioms.lean scripts with programmatic stdout
     assertion (only subsets of {propext, Classical.choice, Quot.sound}, zero sorry warnings).
"""
from __future__ import annotations

import argparse
import concurrent.futures
import os
import re
import subprocess
import time
from collections import defaultdict, deque
from pathlib import Path
from typing import Callable

MOD24_ROOT = Path(__file__).resolve().parent
BASE = MOD24_ROOT / "grh-lean" / "grh-compact"
ALL_THEOREMS = Path.home() / "AllTheorems"
if not (ALL_THEOREMS / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean").is_file():
    ALL_THEOREMS = BASE
SRC = BASE / "src"
OUT_LIB = BASE / ".lake" / "build" / "lib" / "lean"
ELAN_HOME = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
LEAN_BIN = "lean.exe" if os.name == "nt" else "lean"
LEAN_EXE = ELAN_HOME / "toolchains" / "leanprover--lean4---v4.37.1" / "bin" / LEAN_BIN

PKG_LIBS = [
    ALL_THEOREMS / ".lake" / "packages" / p / ".lake" / "build" / "lib" / "lean"
    for p in (
        "Cli",
        "batteries",
        "Qq",
        "aesop",
        "proofwidgets",
        "importGraph",
        "LeanSearchClient",
        "plausible",
        "mathlib",
    )
] + [OUT_LIB, MOD24_ROOT]

TOP_LEVEL_MODULES = [
    "Mod24AnalyticBridge",
    "Mod24ExplicitAndGaps",
    "Mod24PureMath",
    "Mod24AndOddPerfect",
    "EulerOddPerfectAndGoldbach",
]

AXIOM_SCRIPTS: list[tuple[str, Path, Path]] = [
    ("PrintAxioms", BASE / "scripts" / "PrintAxioms.lean", SRC),
    ("PrintMod24CoreAxioms", BASE / "scripts" / "PrintMod24CoreAxioms.lean", SRC),
    ("PrintMod24UnconditionalAxioms", BASE / "scripts" / "PrintMod24UnconditionalAxioms.lean", SRC),
    ("PrintAnalyticBridgeAxioms", MOD24_ROOT / "PrintAnalyticBridgeAxioms.lean", MOD24_ROOT),
    ("PrintExplicitAndGapsAxioms", MOD24_ROOT / "PrintExplicitAndGapsAxioms.lean", MOD24_ROOT),
    ("PrintPureMathAxioms", MOD24_ROOT / "PrintPureMathAxioms.lean", MOD24_ROOT),
    ("PrintMod24AndOddPerfectAxioms", MOD24_ROOT / "PrintMod24AndOddPerfectAxioms.lean", MOD24_ROOT),
    ("PrintEulerGoldbachAxioms", MOD24_ROOT / "PrintEulerGoldbachAxioms.lean", MOD24_ROOT),
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

IMPORT_RE = re.compile(r"^\s*(?:public\s+|meta\s+)?import\s+([A-Za-z0-9_.]+)", re.MULTILINE)
AXIOM_LINE_RE = re.compile(r"'(.+?)'\s+depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOM_LINE_RE = re.compile(r"'(.+?)'\s+does not depend on any axioms")
SORRY_RE = re.compile(r"declaration uses ['`]?sorry|uses 'sorry'|\bsorryAx\b", re.IGNORECASE)

LEAN_FLAGS = [
    "--tstack=400000",
    "--memory=16384",
    "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false",
    "-DmaxSynthPendingDepth=3",
    "-Dpp.unicode.fun=true",
    "-DmaxHeartbeats=8000000",
    "-DmaxRecDepth=8192",
    "-Dweak.linter.style.longFile=0",
]


def discover_compact_modules() -> dict[str, Path]:
    mods: dict[str, Path] = {}
    for p in SRC.rglob("*.lean"):
        rel = p.relative_to(SRC).with_suffix("")
        mod = ".".join(rel.parts)
        mods[mod] = p
    return mods


def discover_top_modules() -> dict[str, Path]:
    mods: dict[str, Path] = {}
    for mod in TOP_LEVEL_MODULES:
        p = MOD24_ROOT / f"{mod}.lean"
        if p.is_file():
            mods[mod] = p
    return mods


def build_dep_graph(
    mods: dict[str, Path],
    roots: list[str],
    external_mods: set[str] | None = None,
) -> tuple[set[str], dict[str, set[str]], dict[str, set[str]]]:
    deps: dict[str, set[str]] = {}
    ext_deps: dict[str, set[str]] = {}
    needed: set[str] = set()
    q = deque(roots)
    while q:
        m = q.popleft()
        if m in needed or m not in mods:
            continue
        needed.add(m)
        txt = mods[m].read_text(encoding="utf-8", errors="ignore")
        imports = IMPORT_RE.findall(txt)
        local_deps = {imp for imp in imports if imp in mods}
        deps[m] = local_deps
        if external_mods is not None:
            ext_deps[m] = {imp for imp in imports if imp in external_mods}
        else:
            ext_deps[m] = set()
        for d in local_deps:
            if d not in needed:
                q.append(d)
    return needed, deps, ext_deps


def compact_olean_path(mod: str) -> Path:
    return OUT_LIB.joinpath(*mod.split(".")).with_suffix(".olean")


def top_olean_path(mod: str) -> Path:
    return MOD24_ROOT / f"{mod}.olean"


def compute_cache_and_effective_mtime(
    needed: set[str],
    deps: dict[str, set[str]],
    src_map: dict[str, Path],
    olean_fn: Callable[[str], Path],
    ext_deps: dict[str, set[str]] | None = None,
    external_eff_mtime: dict[str, float] | None = None,
    external_built: set[str] | None = None,
) -> tuple[set[str], dict[str, float]]:
    topo_indeg = {m: len(deps[m]) for m in needed}
    topo_rdeps: dict[str, set[str]] = defaultdict(set)
    for m in needed:
        for d in deps[m]:
            topo_rdeps[d].add(m)
    topo_q = deque(sorted(m for m, deg in topo_indeg.items() if deg == 0))
    topo_order: list[str] = []
    while topo_q:
        u = topo_q.popleft()
        topo_order.append(u)
        for v in sorted(topo_rdeps.get(u, ())):
            topo_indeg[v] -= 1
            if topo_indeg[v] == 0:
                topo_q.append(v)
    if len(topo_order) != len(needed):
        raise RuntimeError("Cycle detected in local module dependency graph")

    already_built: set[str] = set()
    eff_mtime: dict[str, float] = {}
    for m in topo_order:
        src_mtime = src_map[m].stat().st_mtime
        local_dep_mtime = max((eff_mtime[d] for d in deps[m]), default=0.0)
        ext_dep_mtime = 0.0
        if external_eff_mtime and ext_deps and m in ext_deps:
            ext_dep_mtime = max(
                (external_eff_mtime[d] for d in ext_deps[m] if d in external_eff_mtime),
                default=0.0,
            )
        req_mtime = max(src_mtime, local_dep_mtime, ext_dep_mtime)
        op = olean_fn(m)
        deps_ok = all(d in already_built for d in deps[m])
        if external_built is not None and ext_deps and m in ext_deps:
            deps_ok = deps_ok and all(d in external_built for d in ext_deps[m])
        op_exists = op.is_file() and op.stat().st_size > 64
        op_mtime = op.stat().st_mtime if op_exists else 0.0
        if deps_ok and op_exists and op_mtime >= req_mtime:
            already_built.add(m)
            eff_mtime[m] = op_mtime
        else:
            eff_mtime[m] = max(req_mtime, op_mtime)
    return already_built, eff_mtime


def compile_one(
    mod: str,
    src_path: Path,
    out: Path,
    cwd: Path,
    env: dict[str, str],
) -> tuple[str, int, float, str]:
    out.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()
    cmd = [str(LEAN_EXE), *LEAN_FLAGS, "-o", str(out), str(src_path)]
    res = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
    dt = time.perf_counter() - t0
    err = (res.stderr or "") + (res.stdout or "")
    if res.returncode != 0 and out.exists():
        try:
            out.unlink()
        except OSError:
            pass
    return mod, res.returncode, dt, err.strip()


def run_dag_stage(
    stage_label: str,
    needed: set[str],
    deps: dict[str, set[str]],
    src_map: dict[str, Path],
    olean_fn: Callable[[str], Path],
    cwd: Path,
    env: dict[str, str],
    workers: int,
    limit: int,
    keep_going: bool,
    already_built: set[str],
    eff_mtime: dict[str, float],
) -> tuple[int, int, int, list[tuple[str, str]]]:
    rdeps: dict[str, set[str]] = defaultdict(set)
    indeg: dict[str, int] = {}
    pending = needed - already_built
    for m in pending:
        rem_deps = {d for d in deps[m] if d in pending}
        indeg[m] = len(rem_deps)
        for d in rem_deps:
            rdeps[d].add(m)

    total_needed = len(needed)
    done_cnt = len(already_built)
    print(
        f"[{stage_label}] total={total_needed} | cached={done_cnt} | "
        f"to_build={len(pending)} | workers={workers}",
        flush=True,
    )
    if not pending:
        return 0, done_cnt, total_needed, []

    ready = deque(sorted(m for m, deg in indeg.items() if deg == 0))
    built_this_run = 0
    failed: list[tuple[str, str]] = []
    retry_serial: deque[str] = deque()
    retried_solo: set[str] = set()
    t_start = time.perf_counter()

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, workers)) as pool:
        in_flight: dict[concurrent.futures.Future, str] = {}

        def _submit_ready() -> None:
            if retry_serial:
                if not in_flight:
                    m = retry_serial.popleft()
                    fut = pool.submit(compile_one, m, src_map[m], olean_fn(m), cwd, env)
                    in_flight[fut] = m
                return
            while ready and len(in_flight) < workers:
                if limit > 0 and (built_this_run + len(in_flight)) >= limit:
                    break
                m = ready.popleft()
                fut = pool.submit(compile_one, m, src_map[m], olean_fn(m), cwd, env)
                in_flight[fut] = m

        _submit_ready()
        while in_flight:
            done_futs, _ = concurrent.futures.wait(
                in_flight.keys(), return_when=concurrent.futures.FIRST_COMPLETED
            )
            for fut in done_futs:
                in_flight.pop(fut)
                mod, rc, dt, out_msg = fut.result()
                if rc == 0:
                    done_cnt += 1
                    built_this_run += 1
                    already_built.add(mod)
                    op = olean_fn(mod)
                    if op.is_file():
                        eff_mtime[mod] = max(eff_mtime.get(mod, 0.0), op.stat().st_mtime)
                    elapsed = time.perf_counter() - t_start
                    rate = built_this_run / max(elapsed / 60.0, 1e-6)
                    rem = total_needed - done_cnt
                    eta_min = rem / max(rate, 1e-3)
                    print(
                        f"[{done_cnt:3d}/{total_needed}] OK  {mod} ({dt:.1f}s) | "
                        f"{rate:.1f} mod/min | ETA ~{eta_min:.0f}m",
                        flush=True,
                    )
                    for nxt in sorted(rdeps.get(mod, ())):
                        indeg[nxt] -= 1
                        if indeg[nxt] == 0:
                            ready.append(nxt)
                elif (
                    ("failed to read file" in out_msg or "failed to allocate" in out_msg)
                    and workers > 1
                    and mod not in retried_solo
                ):
                    print(
                        f"[RETRY-SERIAL] {mod} hit Windows mmap/alloc pressure ({dt:.1f}s); queuing solo retry...",
                        flush=True,
                    )
                    retried_solo.add(mod)
                    retry_serial.append(mod)
                else:
                    print(f"[FAIL] {mod} (rc={rc}, {dt:.1f}s):\n{out_msg[:4500]}", flush=True)
                    failed.append((mod, out_msg))
            if failed and not keep_going:
                break
            _submit_ready()

    return built_this_run, done_cnt, total_needed, failed


def run_axiom_audits(env: dict[str, str]) -> tuple[bool, list[str]]:
    """Run all 8 Print*Axioms.lean scripts and assert standard-axiom purity on stdout."""
    report_lines: list[str] = []
    all_ok = True
    print("[AUDIT] Running all 8 #print axioms verification scripts...", flush=True)

    for label, script_path, cwd in AXIOM_SCRIPTS:
        if not script_path.is_file():
            msg = f"[AUDIT-FAIL] {label}: missing script {script_path}"
            print(msg, flush=True)
            report_lines.append(msg)
            all_ok = False
            continue

        res = subprocess.run(
            [str(LEAN_EXE), *LEAN_FLAGS, str(script_path)],
            cwd=str(cwd),
            env=env,
            capture_output=True,
            text=True,
        )
        combined = ((res.stdout or "") + "\n" + (res.stderr or "")).strip()
        if res.returncode != 0:
            msg = f"[AUDIT-FAIL] {label} exited with rc={res.returncode}"
            print(msg, flush=True)
            print(combined[:4500], flush=True)
            report_lines.append(msg)
            report_lines.append(combined[:4000])
            all_ok = False
            continue

        if SORRY_RE.search(combined):
            msg = f"[AUDIT-FAIL] {label}: sorry warning or sorryAx detected!"
            print(msg, flush=True)
            print(combined[:4500], flush=True)
            report_lines.append(msg)
            report_lines.append(combined[:4000])
            all_ok = False
            continue

        dep_matches = AXIOM_LINE_RE.findall(combined)
        no_ax_matches = NO_AXIOM_LINE_RE.findall(combined)
        if not dep_matches and not no_ax_matches:
            msg = f"[AUDIT-FAIL] {label}: no '#print axioms' output lines parsed!"
            print(msg, flush=True)
            print(combined[:4500], flush=True)
            report_lines.append(msg)
            report_lines.append(combined[:4000])
            all_ok = False
            continue

        bad_axioms: list[tuple[str, list[str]]] = []
        for decl, ax_str in dep_matches:
            axioms = [a.strip() for a in ax_str.split(",") if a.strip()]
            disallowed = [a for a in axioms if a not in ALLOWED_AXIOMS]
            if disallowed:
                bad_axioms.append((decl, disallowed))

        if bad_axioms:
            msg = f"[AUDIT-FAIL] {label}: non-standard axioms detected: {bad_axioms}"
            print(msg, flush=True)
            print(combined[:4500], flush=True)
            report_lines.append(msg)
            report_lines.append(combined[:4000])
            all_ok = False
            continue

        decl_cnt = len(dep_matches) + len(no_ax_matches)
        msg = f"[AUDIT-OK] {label}: {decl_cnt} declaration(s) verified (standard axioms only, 0 sorry)"
        print(msg, flush=True)
        report_lines.append(msg)

    return all_ok, report_lines


def write_report(
    report_path_str: str,
    summary_lines: list[str],
    failed_items: list[tuple[str, str]],
    audit_lines: list[str],
) -> None:
    if not report_path_str:
        return
    rep_path = Path(report_path_str)
    rep_path.parent.mkdir(parents=True, exist_ok=True)
    lines = list(summary_lines)
    if failed_items:
        lines.append("")
        for mod, msg in failed_items:
            lines.append(f"=== FAIL: {mod} ===")
            lines.append(msg[:4000])
            lines.append("")
    if audit_lines:
        lines.append("")
        lines.append("# Axiom Audit Results")
        lines.extend(audit_lines)
    rep_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--workers",
        type=int,
        default=1,
        help="Max concurrent Lean workers (default 1; keep 1-2 on memory-limited machines)",
    )
    ap.add_argument("--roots", nargs="+", default=["Main", "Mod24GRH"])
    ap.add_argument("--limit", type=int, default=0, help="Stop after building at most N modules in Stage 1 (0=all)")
    ap.add_argument("--keep-going", action="store_true", help="Continue building independent modules after failures")
    ap.add_argument("--report", type=str, default="", help="Optional path to write structured build/audit report")
    args = ap.parse_args()
    if args.workers < 1:
        ap.error("--workers must be >= 1")

    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in PKG_LIBS)

    compact_mods = discover_compact_modules()
    needed1, deps1, _ = build_dep_graph(compact_mods, args.roots)
    built1, eff1 = compute_cache_and_effective_mtime(
        needed1, deps1, compact_mods, compact_olean_path
    )

    built_run1, cached1, total1, failed1 = run_dag_stage(
        stage_label="COMPACT-4.37.1",
        needed=needed1,
        deps=deps1,
        src_map=compact_mods,
        olean_fn=compact_olean_path,
        cwd=SRC,
        env=env,
        workers=args.workers,
        limit=args.limit,
        keep_going=args.keep_going,
        already_built=built1,
        eff_mtime=eff1,
    )

    summary_lines = [
        f"# Stage 1 (grh-compact) summary: built={built_run1}, total_cached={cached1}/{total1}, failed={len(failed1)}"
    ]

    if failed1:
        print(
            f"[SUMMARY-1] built={built_run1} | total_cached={cached1}/{total1} | failed={len(failed1)}",
            flush=True,
        )
        print("FAILED_MODS_STAGE1: " + ", ".join(m for m, _ in failed1), flush=True)
        write_report(args.report, summary_lines, failed1, [])
        return 1

    print(f"[SUMMARY-1] built={built_run1} | total_cached={cached1}/{total1} | failed=0", flush=True)

    run_top_stages = args.limit == 0 and {"Main", "Mod24GRH"}.issubset(args.roots)
    if not run_top_stages:
        write_report(args.report, summary_lines, [], [])
        return 0

    top_mods = discover_top_modules()
    needed2, deps2, ext_deps2 = build_dep_graph(
        top_mods, TOP_LEVEL_MODULES, external_mods=set(compact_mods.keys())
    )
    built2, eff2 = compute_cache_and_effective_mtime(
        needed2,
        deps2,
        top_mods,
        top_olean_path,
        ext_deps=ext_deps2,
        external_eff_mtime=eff1,
        external_built=built1,
    )

    built_run2, cached2, total2, failed2 = run_dag_stage(
        stage_label="TOPLEVEL-4.37.1",
        needed=needed2,
        deps=deps2,
        src_map=top_mods,
        olean_fn=top_olean_path,
        cwd=MOD24_ROOT,
        env=env,
        workers=args.workers,
        limit=0,
        keep_going=args.keep_going,
        already_built=built2,
        eff_mtime=eff2,
    )

    summary_lines.append(
        f"# Stage 2 (top-level mod24_grh_lean) summary: built={built_run2}, total_cached={cached2}/{total2}, failed={len(failed2)}"
    )

    if failed2:
        print(
            f"[SUMMARY-2] built={built_run2} | total_cached={cached2}/{total2} | failed={len(failed2)}",
            flush=True,
        )
        print("FAILED_MODS_STAGE2: " + ", ".join(m for m, _ in failed2), flush=True)
        write_report(args.report, summary_lines, failed2, [])
        return 1

    print(f"[SUMMARY-2] built={built_run2} | total_cached={cached2}/{total2} | failed=0", flush=True)

    audit_ok, audit_lines = run_axiom_audits(env)
    summary_lines.append(f"# Stage 3 (axiom audit): passed={audit_ok}")
    write_report(args.report, summary_lines, [], audit_lines)
    return 0 if audit_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

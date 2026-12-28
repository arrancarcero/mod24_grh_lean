"""Build a portable static-memory tuple archive of all local Lean 4 formalizations.

Schema is a superset of AllTheorems/mathlib_tuples.csv (module,file,kind,name,line)
extended with repo, namespace, sha256_file, toolchain, verified_status, and signature_head.

Outputs (written to docs/archive/):
  - formalization_tuples.csv
  - formalization_tuples.jsonl
  - formalization_manifest.json

IMPORTANT (Lean 4 scope note):
  This tuple archive is a lightweight, searchable metadata & provenance index.
  It does NOT replace kernel-checked .lean sources, lean-toolchain, or Lean .export
  proof terms for actual formal re-verification.
"""
from __future__ import annotations

import csv
import hashlib
import json
import re
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

MOD24_ROOT = Path(__file__).resolve().parents[2]
HOME = Path.home()
ALL_THEOREMS = HOME / "AllTheorems"
OUT_DIR = MOD24_ROOT / "docs" / "archive"

DECL_RE = re.compile(
    r"^(?P<mods>(?:(?:private|protected|noncomputable|unsafe|partial|meta)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|inductive|class|axiom|instance)\s+"
    r"(?P<name>[A-Za-z0-9_'.]+)"
)
NS_RE = re.compile(r"^namespace\s+([A-Za-z0-9_'.]+)")
END_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_'.]+))?$")

STANDALONE_FILES = {
    "docs/VedicSquare9x9.lean": "verified_v4371_standalone_13of13",
    "docs/InvariantMidpointExtension.lean": "verified_v4371_standalone_20of20",
    "docs/NegativeSpaceSieve24.lean": "verified_v4371_standalone_14of14",
}

STAGE2_FILES = {
    "Mod24AnalyticBridge.lean",
    "Mod24ExplicitAndGaps.lean",
    "Mod24PureMath.lean",
    "Mod24AndOddPerfect.lean",
    "EulerOddPerfectAndGoldbach.lean",
}

ALL_THEOREMS_EXTRAS = [
    "SilverRatioEllipticBridge.lean",
    "GaussianPythagoreanTimeLock.lean",
    "MontgomeryMultiLimb.lean",
    "ManualTunerMath.lean",
    "PythagoreanPrimeSieve.lean",
    "MasonStothersWronskian.lean",
    "SymbolMathFoundations.lean",
]


def file_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def extract_decls(
    path: Path,
    repo: str,
    rel_file: str,
    module_name: str,
    toolchain: str,
    verified_status: str,
) -> list[dict]:
    raw = path.read_bytes()
    fhash = hashlib.sha256(raw).hexdigest()
    text = raw.decode("utf-8", errors="replace")
    lines = text.splitlines()

    ns_stack: list[str] = []
    out: list[dict] = []

    for idx, line in enumerate(lines, start=1):
        stripped = line.strip()
        if not stripped or stripped.startswith("--"):
            continue
        m_ns = NS_RE.match(line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = END_RE.match(line)
        if m_end and ns_stack:
            tag = m_end.group(1)
            if tag is None or tag == ns_stack[-1]:
                ns_stack.pop()
            continue
        m_d = DECL_RE.match(line)
        if m_d:
            kind = m_d.group("kind")
            name = m_d.group("name")
            ns = ".".join(ns_stack)
            full_name = f"{ns}.{name}" if ns else name
            sig = re.sub(r"\s+", " ", stripped)
            if len(sig) > 200:
                sig = sig[:197] + "..."
            out.append(
                {
                    "module": module_name,
                    "file": rel_file.replace("\\", "/"),
                    "kind": kind,
                    "name": name,
                    "line": idx,
                    "repo": repo,
                    "namespace": ns,
                    "full_name": full_name,
                    "toolchain": toolchain,
                    "verified_status": verified_status,
                    "sha256_file": fhash,
                    "signature_head": sig,
                }
            )
    return out


def collect_source_tree(
    src_root: Path,
    repo: str,
    rel_prefix: str,
    toolchain: str,
    verified_status: str,
) -> tuple[list[dict], int]:
    rows: list[dict] = []
    n_files = 0
    if not src_root.exists():
        return rows, n_files
    for p in sorted(src_root.rglob("*.lean")):
        n_files += 1
        rel_inside = p.relative_to(src_root)
        module_name = ".".join(rel_inside.with_suffix("").parts)
        rel_file = f"{rel_prefix}/{rel_inside.as_posix()}"
        rows.extend(
            extract_decls(p, repo, rel_file, module_name, toolchain, verified_status)
        )
    return rows, n_files


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    all_rows: list[dict] = []
    file_counts: dict[str, int] = {}

    # 1. Stage 2 top-level mod24_grh_lean
    c = 0
    for name in sorted(STAGE2_FILES):
        p = MOD24_ROOT / name
        if p.exists():
            c += 1
            all_rows.extend(
                extract_decls(
                    p,
                    "mod24_grh_lean",
                    name,
                    Path(name).stem,
                    "v4.37.1",
                    "verified_v4371_stage2_audit_86of86",
                )
            )
    file_counts["mod24_grh_lean_stage2"] = c

    # 2. Standalone pure Lean 4 proofs
    c = 0
    for rel, status in STANDALONE_FILES.items():
        p = MOD24_ROOT / rel
        if p.exists():
            c += 1
            all_rows.extend(
                extract_decls(
                    p, "mod24_grh_lean", rel, Path(rel).stem, "v4.37.1", status
                )
            )
    file_counts["mod24_grh_lean_standalone"] = c

    # 3. Mod24GRHCore + Mod24GRH inside grh-compact (also mirrored in AllTheorems)
    compact_src = MOD24_ROOT / "grh-lean" / "grh-compact" / "src"
    rows_cmp, n_cmp = collect_source_tree(
        compact_src,
        "grh-compact",
        "grh-lean/grh-compact/src",
        "v4.37.1",
        "verified_v4371_stage1_796of796",
    )
    all_rows.extend(rows_cmp)
    file_counts["grh-compact"] = n_cmp

    # 4. Upstream grh (803/803 verified v4.37.1)
    grh_src = ALL_THEOREMS / ".lake" / "packages" / "grh-lean" / "grh" / "src"
    rows_grh, n_grh = collect_source_tree(
        grh_src,
        "grh",
        "AllTheorems/grh-lean/grh/src",
        "v4.37.1",
        "verified_v4371_803of803",
    )
    all_rows.extend(rows_grh)
    file_counts["grh"] = n_grh

    # 5. Extra AllTheorems standalone files (not part of the v4.37.1 GRH sweep)
    c = 0
    for name in ALL_THEOREMS_EXTRAS:
        p = ALL_THEOREMS / name
        if p.exists():
            c += 1
            all_rows.extend(
                extract_decls(
                    p,
                    "AllTheorems_extra",
                    f"AllTheorems/{name}",
                    Path(name).stem,
                    "mixed_see_source",
                    "not_rechecked_in_v4371_grh_sweep",
                )
            )
    file_counts["AllTheorems_extra"] = c

    fieldnames = [
        "module",
        "file",
        "kind",
        "name",
        "line",
        "repo",
        "namespace",
        "full_name",
        "toolchain",
        "verified_status",
        "sha256_file",
        "signature_head",
    ]

    csv_path = OUT_DIR / "formalization_tuples.csv"
    with csv_path.open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fieldnames)
        w.writeheader()
        w.writerows(all_rows)

    jsonl_path = OUT_DIR / "formalization_tuples.jsonl"
    with jsonl_path.open("w", encoding="utf-8", newline="\n") as f:
        for row in all_rows:
            f.write(json.dumps(row, ensure_ascii=False) + "\n")

    repo_counts = Counter(r["repo"] for r in all_rows)
    kind_counts = Counter(r["kind"] for r in all_rows)

    manifest = {
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "schema_columns": fieldnames,
        "mathlib_tuples_compatible": True,
        "total_files": sum(file_counts.values()),
        "total_tuples": len(all_rows),
        "files_by_group": file_counts,
        "tuples_by_repo": dict(sorted(repo_counts.items())),
        "tuples_by_kind": dict(sorted(kind_counts.items())),
        "artifacts": {
            "csv": {
                "path": "docs/archive/formalization_tuples.csv",
                "bytes": csv_path.stat().st_size,
                "sha256": file_sha256(csv_path),
            },
            "jsonl": {
                "path": "docs/archive/formalization_tuples.jsonl",
                "bytes": jsonl_path.stat().st_size,
                "sha256": file_sha256(jsonl_path),
            },
        },
        "scope_note": (
            "Static metadata and provenance index only. Actual formal re-verification "
            "requires the original .lean sources, lean-toolchain, and dependencies (or Lean .export files)."
        ),
    }

    manifest_path = OUT_DIR / "formalization_manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    print(f"Total files scanned: {manifest['total_files']}")
    print(f"Total tuples emitted: {manifest['total_tuples']}")
    print(f"By repo: {manifest['tuples_by_repo']}")
    print(f"By kind: {manifest['tuples_by_kind']}")
    print(f"CSV:   {csv_path.stat().st_size / 1e6:.2f} MB | SHA-256: {manifest['artifacts']['csv']['sha256'][:16]}...")
    print(f"JSONL: {jsonl_path.stat().st_size / 1e6:.2f} MB | SHA-256: {manifest['artifacts']['jsonl']['sha256'][:16]}...")


if __name__ == "__main__":
    main()

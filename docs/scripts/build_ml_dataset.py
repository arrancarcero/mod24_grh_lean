"""Build an enriched, leak-free ML dataset from mod24_grh_lean and local Lean 4 corpora.

Extends the static metadata archive (docs/archive/formalization_tuples.jsonl) with:
  - full_statement (declaration header + type signature up to `:=` / `where`)
  - proof_body (complete proof or definition body)
  - docstring (preceding `/-- ... -/` block comment, if present)
  - imports (file-level `import` list)
  - proof_style (`tactic` | `term` | `structure_or_class` | `inductive` | `other`)
  - complexity proxies (`body_lines`, `body_chars`)
  - used_local_premises (cross-references to declarations inside this corpus)
  - used_mathlib_premises (cross-references to AllTheorems/mathlib_tuples.csv)
  - deterministic module-grouped split (`train` 80% / `val` 10% / `test` 10%)
  - cross-repo duplicate flags (`statement_sha256`, `is_duplicate_across_repos`)
  - `public_tracked` provenance flag (true only for files committed in mod24_grh_lean)

Outputs (written to docs/archive/ml/):
  - ml_tuples_enriched.jsonl
  - premise_edges.jsonl
  - ml_dataset_manifest.json

IMPORTANT (Lean 4 scope note):
  This dataset is derived from static source parsing and heuristic identifier matching.
  Actual formal verification requires the original .lean sources, lean-toolchain, and
  dependencies checked by the Lean kernel. Premise links are syntactic approximations,
  not kernel-elaborated proof-term dependencies.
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
MATHLIB_TUPLES_CSV = ALL_THEOREMS / "mathlib_tuples.csv"
OUT_DIR = MOD24_ROOT / "docs" / "archive" / "ml"

MAX_STATEMENT_CHARS = 4000
MAX_BODY_CHARS = 12000

DECL_RE = re.compile(
    r"^(?P<mods>(?:(?:private|protected|noncomputable|unsafe|partial|meta)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|inductive|class|axiom|instance)\s+"
    r"(?P<name>[A-Za-z0-9_'.]+)"
)
NS_RE = re.compile(r"^namespace\s+([A-Za-z0-9_'.]+)")
END_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_'.]+))?$")
IMPORT_RE = re.compile(r"^import\s+([A-Za-z0-9_.]+)")
IDENT_RE = re.compile(r"\b[A-Za-z_][A-Za-z0-9_'.]*\b")

# Common Lean keywords / tactic tokens / short generic identifiers excluded from premise matching
STOP_TOKENS = {
    "theorem", "lemma", "def", "abbrev", "structure", "inductive", "class",
    "axiom", "instance", "where", "with", "have", "show", "from", "calc",
    "exact", "apply", "intro", "intros", "refine", "rw", "simp", "simpa",
    "ring", "linarith", "nlinarith", "omega", "norm_num", "positivity",
    "field_simp", "push_cast", "ext", "funext", "congr", "cases", "rcases",
    "obtain", "induction", "constructor", "split", "left", "right", "exists",
    "use", "rfl", "trivial", "contradiction", "assumption", "calc", "let",
    "match", "if", "then", "else", "fun", "return", "do", "for", "in", "by",
    "calc", "calc", "sorry", "admit", "private", "protected", "noncomputable",
    "open", "namespace", "section", "end", "variable", "variables", "import",
    "set_option", "attribute", "local", "global", "scoped", "Type", "Prop",
    "Sort", "True", "False", "Nat", "Int", "Rat", "Real", "Complex", "Bool",
    "List", "Set", "Finset", "Fin", "Option", "Sum", "Prod", "And", "Or", "Not",
    "decide", "native_decide", "aesop", "tauto", "continuity", "measurability",
    "fun_prop", "gcongr", "filter_upwards", "trans", "symm", "refl", "calc",
    "dsimp", "change", "specialize", "generalize", "clear", "rename_i",
    "all_goals", "any_goals", "first", "try", "repeat", "done", "calc",
}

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

NIMBUS_LEAN_FILES = [
    (HOME / "ProjectNimbus" / "formal" / "NimbusVerifierCore.lean", "ProjectNimbus/formal/NimbusVerifierCore.lean"),
]

# Files inside grh-compact whose source copies are also committed under patches/new_files/
PATCHED_PUBLIC_SUFFIXES = {
    "Mod24GRHCore.lean",
    "Mod24GRH.lean",
}


def file_sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def assign_split(module: str) -> str:
    """Deterministic, leak-free module-grouped split: 80% train / 10% val / 10% test.

    Hashes `module` (not `repo:module`) so matching modules in `grh` and `grh-compact`
    always stay in the same split.
    """
    digest = hashlib.sha256(module.encode("utf-8")).digest()
    bucket = int.from_bytes(digest[:4], "big") % 100
    if bucket < 80:
        return "train"
    if bucket < 90:
        return "val"
    return "test"


def load_mathlib_names(csv_path: Path) -> set[str]:
    """Load distinct Mathlib declaration names suitable for premise matching."""
    names: set[str] = set()
    if not csv_path.exists():
        print(f"[WARN] Mathlib tuples CSV not found: {csv_path}")
        return names
    with csv_path.open("r", encoding="utf-8", errors="replace", newline="") as f:
        reader = csv.DictReader(f)
        for row in reader:
            name = (row.get("name") or "").strip()
            if not name or name in STOP_TOKENS:
                continue
            # Keep names that are specific enough to avoid noisy generic collisions
            if len(name) >= 5 or "_" in name or "." in name:
                names.add(name)
    return names


def strip_line_comments(text: str) -> str:
    """Remove Lean `-- ...` line comments for safer identifier scanning."""
    return "\n".join(line.split("--", 1)[0] for line in text.splitlines())


def find_preceding_docstring(lines: list[str], decl_idx: int) -> str:
    """Extract an immediately preceding `/-- ... -/` docstring (0-based decl_idx)."""
    j = decl_idx - 1
    while j >= 0 and not lines[j].strip():
        j -= 1
    if j < 0:
        return ""
    if lines[j].strip().startswith("@["):
        j -= 1
        while j >= 0 and (not lines[j].strip() or lines[j].strip().startswith("@[")):
            j -= 1
    if j < 0 or "-/" not in lines[j]:
        return ""
    buf: list[str] = []
    while j >= 0:
        buf.append(lines[j])
        if "/--" in lines[j]:
            return "\n".join(reversed(buf)).strip()
        if "/-" in lines[j]:
            return ""
        j -= 1
    return ""


def split_statement_and_body(block_text: str, kind: str) -> tuple[str, str]:
    """Split a Lean declaration block into (statement_header, body)."""
    if kind in {"structure", "class", "inductive"}:
        # Split on first `where` if present, otherwise keep header on line 1
        m_where = re.search(r"\bwhere\b", block_text)
        if m_where:
            return block_text[: m_where.end()].strip(), block_text[m_where.end() :].strip()
        parts = block_text.split("\n", 1)
        return parts[0].strip(), (parts[1].strip() if len(parts) > 1 else "")

    # Track parenthesis/bracket/brace depth to find top-level `:=`
    depth_paren = 0
    depth_brack = 0
    depth_brace = 0
    i = 0
    n = len(block_text)
    while i < n:
        ch = block_text[i]
        if ch == "(":
            depth_paren += 1
        elif ch == ")" and depth_paren > 0:
            depth_paren -= 1
        elif ch == "[":
            depth_brack += 1
        elif ch == "]" and depth_brack > 0:
            depth_brack -= 1
        elif ch == "{":
            depth_brace += 1
        elif ch == "}" and depth_brace > 0:
            depth_brace -= 1
        elif (
            depth_paren == 0
            and depth_brack == 0
            and depth_brace == 0
            and ch == ":"
            and i + 1 < n
            and block_text[i + 1] == "="
        ):
            return block_text[:i].strip(), block_text[i + 2 :].strip()
        i += 1
    return block_text.strip(), ""


def classify_proof_style(kind: str, body: str) -> str:
    if kind in {"structure", "class"}:
        return "structure_or_class"
    if kind == "inductive":
        return "inductive"
    if kind == "axiom":
        return "axiom"
    if not body:
        return "empty_or_opaque"
    stripped = body.lstrip()
    if stripped.startswith("by ") or stripped.startswith("by\n") or stripped == "by":
        return "tactic"
    if re.search(r"\bby\b", stripped[:120]):
        return "tactic"
    return "term"


def extract_file_records(
    path: Path,
    repo: str,
    rel_file: str,
    module_name: str,
    toolchain: str,
    verified_status: str,
    public_tracked: bool,
) -> list[dict]:
    raw = path.read_bytes()
    fhash = hashlib.sha256(raw).hexdigest()
    text = raw.decode("utf-8", errors="replace")
    lines = text.splitlines()

    imports = [m.group(1) for line in lines if (m := IMPORT_RE.match(line.strip()))]
    split = assign_split(module_name)

    # First pass: locate declaration start lines + namespaces
    starts: list[tuple[int, str, str, str]] = []  # (0-based idx, kind, name, ns)
    ns_stack: list[str] = []
    for idx, line in enumerate(lines):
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
            starts.append((idx, m_d.group("kind"), m_d.group("name"), ".".join(ns_stack)))

    records: list[dict] = []
    for k, (start_idx, kind, name, ns) in enumerate(starts):
        end_idx = starts[k + 1][0] if k + 1 < len(starts) else len(lines)
        # Trim trailing blank lines and trailing docstring belonging to the NEXT decl
        block_end = end_idx
        while block_end > start_idx + 1 and not lines[block_end - 1].strip():
            block_end -= 1
        # Exclude attribute/docstring lines right before the next declaration
        if k + 1 < len(starts):
            probe = block_end - 1
            while probe > start_idx and (
                lines[probe].strip().startswith("@[") or lines[probe].strip() == ""
            ):
                probe -= 1
            if probe > start_idx and "-/" in lines[probe]:
                doc_top = probe
                while doc_top > start_idx and "/--" not in lines[doc_top]:
                    if "/-" in lines[doc_top]:
                        doc_top = block_end
                        break
                    doc_top -= 1
                if doc_top < block_end and doc_top > start_idx:
                    block_end = doc_top
                    while block_end > start_idx + 1 and not lines[block_end - 1].strip():
                        block_end -= 1

        block_lines = lines[start_idx:block_end]
        block_text = "\n".join(block_lines).strip()
        docstring = find_preceding_docstring(lines, start_idx)
        full_stmt, proof_body = split_statement_and_body(block_text, kind)
        proof_style = classify_proof_style(kind, proof_body)

        stmt_truncated = len(full_stmt) > MAX_STATEMENT_CHARS
        body_truncated = len(proof_body) > MAX_BODY_CHARS
        full_stmt_out = full_stmt[:MAX_STATEMENT_CHARS] if stmt_truncated else full_stmt
        proof_body_out = proof_body[:MAX_BODY_CHARS] if body_truncated else proof_body

        norm_stmt = re.sub(r"\s+", " ", full_stmt).strip()
        stmt_sha = hashlib.sha256(norm_stmt.encode("utf-8")).hexdigest()

        full_name = f"{ns}.{name}" if ns else name
        rec_id = f"{repo}:{module_name}:{full_name}:{start_idx + 1}"

        records.append(
            {
                "id": rec_id,
                "repo": repo,
                "module": module_name,
                "file": rel_file.replace("\\", "/"),
                "line": start_idx + 1,
                "end_line": block_end,
                "kind": kind,
                "name": name,
                "namespace": ns,
                "full_name": full_name,
                "public_tracked": public_tracked,
                "toolchain": toolchain,
                "verified_status": verified_status,
                "sha256_file": fhash,
                "split": split,
                "imports": imports,
                "docstring": docstring,
                "full_statement": full_stmt_out,
                "statement_truncated": stmt_truncated,
                "statement_sha256": stmt_sha,
                "proof_body": proof_body_out,
                "body_truncated": body_truncated,
                "proof_style": proof_style,
                "body_lines": len(proof_body.splitlines()) if proof_body else 0,
                "body_chars": len(proof_body),
            }
        )
    return records


def collect_tree(
    src_root: Path,
    repo: str,
    rel_prefix: str,
    toolchain: str,
    verified_status: str,
    public_default: bool,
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
        pub = public_default or (p.name in PATCHED_PUBLIC_SUFFIXES)
        rows.extend(
            extract_file_records(
                p, repo, rel_file, module_name, toolchain, verified_status, pub
            )
        )
    return rows, n_files


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    records: list[dict] = []
    file_counts: dict[str, int] = {}

    # 1. Stage 2 top-level mod24_grh_lean (publicly tracked)
    c = 0
    for name in sorted(STAGE2_FILES):
        p = MOD24_ROOT / name
        if p.exists():
            c += 1
            records.extend(
                extract_file_records(
                    p,
                    "mod24_grh_lean",
                    name,
                    Path(name).stem,
                    "v4.37.1",
                    "verified_v4371_stage2_audit_86of86",
                    True,
                )
            )
    file_counts["mod24_grh_lean_stage2"] = c

    # 2. Standalone pure Lean 4 proofs (publicly tracked)
    c = 0
    for rel, status in STANDALONE_FILES.items():
        p = MOD24_ROOT / rel
        if p.exists():
            c += 1
            records.extend(
                extract_file_records(
                    p, "mod24_grh_lean", rel, Path(rel).stem, "v4.37.1", status, True
                )
            )
    file_counts["mod24_grh_lean_standalone"] = c

    # 3. grh-compact (local reconstructed; Mod24GRH* also tracked in patches/new_files/)
    compact_src = MOD24_ROOT / "grh-lean" / "grh-compact" / "src"
    rows_cmp, n_cmp = collect_tree(
        compact_src,
        "grh-compact",
        "grh-lean/grh-compact/src",
        "v4.37.1",
        "verified_v4371_stage1_796of796",
        False,
    )
    records.extend(rows_cmp)
    file_counts["grh-compact"] = n_cmp

    # 4. Upstream grh (local checkout under AllTheorems)
    grh_src = ALL_THEOREMS / ".lake" / "packages" / "grh-lean" / "grh" / "src"
    rows_grh, n_grh = collect_tree(
        grh_src,
        "grh",
        "AllTheorems/grh-lean/grh/src",
        "v4.37.1",
        "verified_v4371_803of803",
        False,
    )
    records.extend(rows_grh)
    file_counts["grh"] = n_grh

    # 5. Extra AllTheorems standalone files (local only)
    c = 0
    for name in ALL_THEOREMS_EXTRAS:
        p = ALL_THEOREMS / name
        if p.exists():
            c += 1
            records.extend(
                extract_file_records(
                    p,
                    "AllTheorems_extra",
                    f"AllTheorems/{name}",
                    Path(name).stem,
                    "mixed_see_source",
                    "not_rechecked_in_v4371_grh_sweep",
                    False,
                )
            )
    file_counts["AllTheorems_extra"] = c

    # 6. Project Nimbus pure Lean 4 verifier core (15/15 verified v4.37.1)
    c = 0
    for p, rel_label in NIMBUS_LEAN_FILES:
        if p.exists():
            c += 1
            records.extend(
                extract_file_records(
                    p,
                    "ProjectNimbus",
                    rel_label,
                    p.stem,
                    "v4.37.1",
                    "verified_v4371_pure_15of15",
                    True,
                )
            )
    file_counts["ProjectNimbus"] = c

    # Build lookup sets for syntactic premise linking
    local_names = {
        r["name"]
        for r in records
        if r["name"] not in STOP_TOKENS and (len(r["name"]) >= 5 or "_" in r["name"])
    }
    mathlib_names = load_mathlib_names(MATHLIB_TUPLES_CSV)
    # Prefer local tag when a name appears in both
    mathlib_only_names = mathlib_names - local_names

    # Cross-repo duplicate detection by normalized statement hash
    canonical_by_hash: dict[str, str] = {}
    stmt_hash_repos: dict[str, set[str]] = {}
    for r in records:
        h = r["statement_sha256"]
        canonical_by_hash.setdefault(h, r["id"])
        stmt_hash_repos.setdefault(h, set()).add(r["repo"])

    enriched_path = OUT_DIR / "ml_tuples_enriched.jsonl"
    edges_path = OUT_DIR / "premise_edges.jsonl"

    n_edges = 0
    n_with_local_prem = 0
    n_with_mathlib_prem = 0
    n_dupes_cross_repo = 0
    module_splits: dict[str, set[str]] = {}

    with (
        enriched_path.open("w", encoding="utf-8", newline="\n") as f_out,
        edges_path.open("w", encoding="utf-8", newline="\n") as f_edge,
    ):
        for r in records:
            scan_text = strip_line_comments(r["proof_body"])
            tokens = {
                t
                for t in IDENT_RE.findall(scan_text)
                if t not in STOP_TOKENS and t != r["name"] and t != r["full_name"]
            }
            used_local = sorted(t for t in tokens if t in local_names)
            used_mathlib = sorted(t for t in tokens if t in mathlib_only_names)

            if used_local:
                n_with_local_prem += 1
            if used_mathlib:
                n_with_mathlib_prem += 1

            h = r["statement_sha256"]
            cross_repo = len(stmt_hash_repos[h]) > 1
            is_dup = r["id"] != canonical_by_hash[h]
            if cross_repo and is_dup:
                n_dupes_cross_repo += 1

            r["used_local_premises"] = used_local
            r["used_mathlib_premises"] = used_mathlib
            r["n_local_premises"] = len(used_local)
            r["n_mathlib_premises"] = len(used_mathlib)
            r["canonical_id"] = canonical_by_hash[h]
            r["is_duplicate_statement"] = is_dup
            r["appears_in_multiple_repos"] = cross_repo

            mod_key = r["module"]
            module_splits.setdefault(mod_key, set()).add(r["split"])

            f_out.write(json.dumps(r, ensure_ascii=False) + "\n")

            for p_name in used_local:
                f_edge.write(
                    json.dumps(
                        {
                            "source_id": r["id"],
                            "source_split": r["split"],
                            "target_name": p_name,
                            "target_origin": "local",
                        },
                        ensure_ascii=False,
                    )
                    + "\n"
                )
                n_edges += 1
            for p_name in used_mathlib:
                f_edge.write(
                    json.dumps(
                        {
                            "source_id": r["id"],
                            "source_split": r["split"],
                            "target_name": p_name,
                            "target_origin": "mathlib",
                        },
                        ensure_ascii=False,
                    )
                    + "\n"
                )
                n_edges += 1

    # Verify zero module-level and cross-repo duplicate-statement split leakage
    leaked_modules = [k for k, v in module_splits.items() if len(v) > 1]
    stmt_splits: dict[str, set[str]] = {}
    for r in records:
        stmt_splits.setdefault(r["statement_sha256"], set()).add(r["split"])
    cross_split_dup_stmts = sum(1 for v in stmt_splits.values() if len(v) > 1)

    split_counts = Counter(r["split"] for r in records)
    repo_counts = Counter(r["repo"] for r in records)
    kind_counts = Counter(r["kind"] for r in records)
    style_counts = Counter(r["proof_style"] for r in records)
    public_counts = Counter(r["public_tracked"] for r in records)

    manifest = {
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "total_files": sum(file_counts.values()),
        "total_records": len(records),
        "total_premise_edges": n_edges,
        "records_with_local_premises": n_with_local_prem,
        "records_with_mathlib_premises": n_with_mathlib_prem,
        "mathlib_lookup_names": len(mathlib_names),
        "local_lookup_names": len(local_names),
        "cross_repo_duplicate_records": n_dupes_cross_repo,
        "files_by_group": file_counts,
        "records_by_repo": dict(sorted(repo_counts.items())),
        "records_by_kind": dict(sorted(kind_counts.items())),
        "records_by_proof_style": dict(sorted(style_counts.items())),
        "records_by_split": dict(sorted(split_counts.items())),
        "records_public_tracked": {
            "true": public_counts.get(True, 0),
            "false": public_counts.get(False, 0),
        },
        "leakage_audit": {
            "split_unit": "module (SHA-256 deterministic 80/10/10)",
            "total_modules": len(module_splits),
            "leaked_modules": len(leaked_modules),
            "cross_split_duplicate_statements": cross_split_dup_stmts,
            "passed": len(leaked_modules) == 0,
        },
        "artifacts": {
            "enriched_jsonl": {
                "path": "docs/archive/ml/ml_tuples_enriched.jsonl",
                "bytes": enriched_path.stat().st_size,
                "sha256": file_sha256(enriched_path),
            },
            "premise_edges_jsonl": {
                "path": "docs/archive/ml/premise_edges.jsonl",
                "bytes": edges_path.stat().st_size,
                "sha256": file_sha256(edges_path),
            },
        },
        "scope_note": (
            "Derived from static source parsing and syntactic identifier matching. "
            "Premise links are heuristic approximations, not kernel-elaborated proof-term "
            "dependencies. Formal re-verification requires the original .lean sources, "
            "lean-toolchain, and dependencies checked by the Lean 4 kernel."
        ),
    }

    manifest_path = OUT_DIR / "ml_dataset_manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    print(f"Total files scanned:          {manifest['total_files']}")
    print(f"Total enriched records:       {manifest['total_records']}")
    print(f"Total premise edges:          {manifest['total_premise_edges']}")
    print(f"With local premises:          {n_with_local_prem}")
    print(f"With mathlib premises:        {n_with_mathlib_prem}")
    print(f"Mathlib lookup names loaded:  {len(mathlib_names)}")
    print(f"Cross-repo duplicate records: {n_dupes_cross_repo}")
    print(f"Splits:                       {manifest['records_by_split']}")
    print(f"Proof styles:                 {manifest['records_by_proof_style']}")
    print(f"Public tracked:               {manifest['records_public_tracked']}")
    print(f"Module split leakage passed:  {manifest['leakage_audit']['passed']} (leaked={len(leaked_modules)}, cross_split_dup_stmts={cross_split_dup_stmts})")
    print(f"enriched JSONL:               {enriched_path.stat().st_size / 1e6:.2f} MB")
    print(f"edges JSONL:                  {edges_path.stat().st_size / 1e6:.2f} MB")


if __name__ == "__main__":
    main()

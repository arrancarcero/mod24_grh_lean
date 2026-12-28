"""4D Regular Polytope Atlas -> Modular Rings -> Lean v4.37.1 Proof -> Nimbus Receipt.

Maps all 6 convex regular 4D polytopes (5-cell, 8-cell/tesseract, 16-cell, 24-cell,
120-cell, 600-cell) against:
  - Exact 4D Euler-Poincare formula: `V - E + F - C = 0` (i.e., `V + F = E + C`)
  - Exact 4D dual invariance: `(V, E, F, C) -> (C, F, E, V)`
  - Exact 24-cell = tesseract (16) + 16-cell (8) vertex split (`16 + 8 = 24 = phi(72)`)
  - Exact modular ring totient matches `phi(m)` (Tier B count matches, explicitly noting
    non-abelian 4D symmetry groups vs abelian `(Z/mZ)x`).

Outputs:
  - docs/archive/ml/polytope4d_atlas_report.json
  - docs/archive/ml/nimbus_receipts/polytope4d_atlas_<hash>.json
"""
from __future__ import annotations

import json
import math
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

from lean_kernel_referee import DEFAULT_LEAN, make_nimbus_receipt, write_nimbus_receipt

MOD24_ROOT = SCRIPT_DIR.parents[1]
ML_DIR = MOD24_ROOT / "docs" / "archive" / "ml"
RECEIPT_DIR = ML_DIR / "nimbus_receipts"
REPORT_PATH = ML_DIR / "polytope4d_atlas_report.json"

# All 6 convex regular 4D polytopes: (name, V, E, F, C, dual, note)
POLYTOPES_4D = [
    ("5-cell (4-simplex)", 5, 10, 10, 5, "5-cell (self-dual)", "Minimal 4D simplex"),
    ("8-cell (Tesseract)", 16, 32, 24, 8, "16-cell", "16 vertices + 8 cells; 24 square faces"),
    ("16-cell (Orthoplex)", 8, 24, 32, 16, "8-cell (Tesseract)", "8 vertices = mod-24 cube count"),
    ("24-cell", 24, 96, 96, 24, "24-cell (self-dual)", "24 = 16 (tesseract) + 8 (16-cell) = phi(72)"),
    ("120-cell", 600, 1200, 720, 120, "600-cell", "120 dodecahedral cells"),
    ("600-cell", 120, 720, 1200, 600, "120-cell", "600 tetrahedral cells"),
]

MODULAR_GROUPS = [8, 10, 12, 16, 20, 24, 30, 36, 40, 48, 60, 72, 90, 96, 120, 150, 240, 300]


def totient(n: int) -> int:
    return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)


LEAN_SOURCE = """namespace Polytope4DAtlas

structure Polytope4D where
  name : String
  V : Nat
  E : Nat
  F : Nat
  C : Nat
  deriving Repr

/-- Exact 4D Euler-Poincare relation: `V - E + F - C = 0`, written in Nat as `V + F = E + C`. -/
def isEuler4D (p : Polytope4D) : Bool := p.V + p.F == p.E + p.C

/-- 4D duality reverses `(V, E, F, C)` to `(C, F, E, V)`. -/
def dual4D (p : Polytope4D) : Polytope4D := ⟨p.name ++ "*", p.C, p.F, p.E, p.V⟩

def regular4D : List Polytope4D := [
  ⟨"5-cell", 5, 10, 10, 5⟩,
  ⟨"8-cell (Tesseract)", 16, 32, 24, 8⟩,
  ⟨"16-cell", 8, 24, 32, 16⟩,
  ⟨"24-cell", 24, 96, 96, 24⟩,
  ⟨"120-cell", 600, 1200, 720, 120⟩,
  ⟨"600-cell", 120, 720, 1200, 600⟩
]

/-- Law 1: All 6 convex regular 4D polytopes satisfy `V + F = E + C`. -/
theorem all_6_regular_4d_euler : regular4D.all isEuler4D = true := by decide

/-- Law 2: 4D duality strictly preserves `V + F = E + C` for ALL 4D polytopes. -/
theorem dual4D_preserves_euler (p : Polytope4D) :
    isEuler4D (dual4D p) = isEuler4D p := by
  unfold isEuler4D dual4D
  simp only [Nat.add_comm p.C p.E, Nat.add_comm p.F p.V]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨Eq.symm, Eq.symm⟩

/-- Law 3: 24-cell vertices = tesseract vertices (16) + 16-cell vertices (8) = phi(72). -/
theorem cell24_eq_tesseract_plus_16cell :
    16 + 8 = 24 ∧ ((List.range 72).filter (fun k => Nat.gcd k 72 == 1)).length = 24 := by
  decide

/-- Law 4: Exact 3D -> 4D bridge: 24-cell's 96 edges = 4 x 24 = 12 x 8 (12 cube edges x 8). -/
theorem cell24_edge_factorizations : 96 = 4 * 24 ∧ 96 = 12 * 8 := by decide

#print axioms all_6_regular_4d_euler
#print axioms dual4D_preserves_euler
#print axioms cell24_eq_tesseract_plus_16cell
#print axioms cell24_edge_factorizations

end Polytope4DAtlas
"""

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_RE = re.compile(r"'(.+?)'\s+depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOM_RE = re.compile(r"'(.+?)'\s+does not depend on any axioms")


def main() -> None:
    by_phi: dict[int, list[int]] = {}
    for m in MODULAR_GROUPS:
        by_phi.setdefault(totient(m), []).append(m)

    rows = []
    for name, V, E, F, C, dual_name, note in POLYTOPES_4D:
        rows.append(
            {
                "name": name,
                "V": V,
                "E": E,
                "F": F,
                "C": C,
                "euler_4d_check": (V + F == E + C),
                "dual": dual_name,
                "mod_rings_matching_V_eq_phi_m": by_phi.get(V, []),
                "mod_rings_matching_C_eq_phi_m": by_phi.get(C, []),
                "note": note,
            }
        )

    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="lean_poly4d_") as tmp:
        src = Path(tmp) / "Polytope4DAtlas.lean"
        src.write_text(LEAN_SOURCE, encoding="utf-8")
        proc = subprocess.run([str(DEFAULT_LEAN), str(src)], capture_output=True, text=True, timeout=60)
    elapsed_s = round(time.perf_counter() - t0, 2)
    combined = (proc.stdout + "\n" + proc.stderr).strip()

    axioms_found: dict[str, list[str]] = {}
    for m in AXIOM_RE.finditer(combined):
        axioms_found[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in NO_AXIOM_RE.finditer(combined):
        axioms_found[m.group(1)] = []

    bad = {k: v for k, v in axioms_found.items() if not set(v).issubset(ALLOWED)}
    has_sorry = "sorry" in combined.lower()
    passed = (proc.returncode == 0) and (not has_sorry) and (not bad) and (len(axioms_found) == 4)

    for r in rows:
        print(
            f"  {r['name']:22s} (V={r['V']:3d}, E={r['E']:4d}, F={r['F']:4d}, C={r['C']:3d}) "
            f"| V=phi(m): {r['mod_rings_matching_V_eq_phi_m']} | C=phi(m): {r['mod_rings_matching_C_eq_phi_m']}"
        )
    print(f"\nLEAN_EXIT={proc.returncode} elapsed={elapsed_s}s theorems={len(axioms_found)}/4 passed={passed}")

    receipt = make_nimbus_receipt(
        challenge_id="polytope4d_atlas",
        outcome="VERIFIED_LEAN4_KERNEL_PASS" if passed else "VERIFIED_LEAN4_KERNEL_FAIL",
        metrics={
            "lean_version": "v4.37.1 (pure core, zero Mathlib)",
            "polytopes_mapped": len(rows),
            "theorems_verified": len(axioms_found),
            "expected_theorems": 4,
            "sorry_free": not has_sorry,
            "elapsed_seconds": elapsed_s,
            "theorems": sorted(axioms_found.keys()),
        },
        notes="All 6 convex regular 4D polytopes verified for Euler-Poincare V+F=E+C, 4D dual invariance, and 24-cell = 16+8 = phi(72) split.",
    )
    rpath = write_nimbus_receipt(RECEIPT_DIR, receipt)

    report = {
        "lean_passed": passed,
        "lean_elapsed_seconds": elapsed_s,
        "theorems": axioms_found,
        "polytopes_4d": rows,
        "receipt_sha256": receipt["receipt_sha256"],
        "receipt_file": str(rpath.relative_to(MOD24_ROOT)).replace("\\", "/"),
    }
    REPORT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Receipt -> {rpath}")


if __name__ == "__main__":
    main()

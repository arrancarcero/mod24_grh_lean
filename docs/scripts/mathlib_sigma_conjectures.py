"""Run a batched Mathlib-backed conjecture suite on top of EulerOddPerfectAndGoldbach.

Uses the precompiled v4.37.1 Mathlib `.olean` cache in `%USERPROFILE%\\AllTheorems`
(read-only via LEAN_PATH) so Mathlib loads once for all conjectures in a single file.
Verifies zero `sorry`, standard axioms only, and writes a Nimbus SHA-256 receipt.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

from lean_kernel_referee import make_nimbus_receipt, write_nimbus_receipt

MOD24_ROOT = SCRIPT_DIR.parents[1]
ALL_THEOREMS = Path.home() / "AllTheorems"
OUT_LIB = MOD24_ROOT / "grh-lean" / "grh-compact" / ".lake" / "build" / "lib" / "lean"
LEAN_EXE = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.37.1" / "bin" / "lean.exe"
RECEIPT_DIR = MOD24_ROOT / "docs" / "archive" / "ml" / "nimbus_receipts"
REPORT_PATH = MOD24_ROOT / "docs" / "archive" / "ml" / "mathlib_sigma_conjectures_report.json"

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

LEAN_SOURCE = """import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open Finset

namespace MathlibSigmaConjectures

/-- Unified generalization subsuming mod-2, mod-3, mod-4, mod-9 (DR), and mod-24 rules:
    for ANY modulus `m > 0` and ANY `q` with `q % m = 1`, `σ(q^e) ≡ e + 1 (mod m)`. -/
theorem sigma_prime_pow_mod_m_of_eq1 {m q : ℕ} (hq : q % m = 1) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), q ^ j) % m = (e + 1) % m := by
  induction e with
  | zero =>
    simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hpow : q ^ (e + 1) % m = 1 % m := by
      rw [Nat.pow_mod, hq, one_pow]
    rw [hpow, Nat.add_mod_mod, Nat.mod_add_mod]

/-- Corollary 1 (Digital Root / mod 9): if `DR(q) = 1` (`q % 9 = 1`), `σ(q^e) ≡ e + 1 (mod 9)`. -/
theorem sigma_prime_pow_mod9_of_mod9_eq1 {q : ℕ} (hq : q % 9 = 1) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), q ^ j) % 9 = (e + 1) % 9 :=
  sigma_prime_pow_mod_m_of_eq1 hq e

/-- Corollary 2 (Mod 24): if `q % 24 = 1`, `σ(q^e) ≡ e + 1 (mod 24)`. -/
theorem sigma_prime_pow_mod24_of_mod24_eq1 {q : ℕ} (hq : q % 24 = 1) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), q ^ j) % 24 = (e + 1) % 24 :=
  sigma_prime_pow_mod_m_of_eq1 hq e

/-- General odd-exponent divisibility: if `q % m = m - 1` (`m ≥ 2`) and `Odd e`,
    then `m ∣ ∑_{j=0}^{e} q^j` (generalizes `EulerOddPerfectAndGoldbach.sigma_prime_pow_div4_of_mod4_eq3`). -/
theorem sigma_prime_pow_div_m_of_eq_neg1 {m q e : ℕ} (hm : 2 ≤ m) (hq : q % m = m - 1)
    (he : Odd e) :
    m ∣ ∑ j ∈ Finset.range (e + 1), q ^ j := by
  have hm1 : m ∣ (1 + q) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hq, Nat.mod_eq_of_lt (by omega : 1 < m),
        show 1 + (m - 1) = m by omega, Nat.mod_self]
  rcases he with ⟨t, rfl⟩
  induction t with
  | zero =>
    simpa [Finset.sum_range_succ] using hm1
  | succ t ih =>
    have hsplit : 2 * (t + 1) + 1 + 1 = (2 * t + 1 + 1) + 2 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : q ^ (2 * t + 1 + 1) + q ^ (2 * t + 1 + 1 + 1) =
        q ^ (2 * t + 1 + 1) * (1 + q) := by
      rw [pow_succ]; ring
    rw [add_assoc, hpair]
    exact Nat.dvd_add ih (Nat.dvd_trans hm1 (Nat.dvd_mul_left _ _))

/-- Corollary 3 (Digital Root / `q % 9 = 8`): if `q % 9 = 8` and `Odd e`, `9 ∣ σ(q^e)`. -/
theorem sigma_prime_pow_div9_of_mod9_eq8 {q e : ℕ} (hq : q % 9 = 8) (he : Odd e) :
    9 ∣ ∑ j ∈ Finset.range (e + 1), q ^ j :=
  sigma_prime_pow_div_m_of_eq_neg1 (by omega) hq he

/-- Corollary 4 (Mod 24 `q % 24 = 23`): if `q % 24 = 23` and `Odd e`, `24 ∣ σ(q^e)`. -/
theorem sigma_prime_pow_div24_of_mod24_eq23 {q e : ℕ} (hq : q % 24 = 23) (he : Odd e) :
    24 ∣ ∑ j ∈ Finset.range (e + 1), q ^ j :=
  sigma_prime_pow_div_m_of_eq_neg1 (by omega) hq he

/-- Exact DR × Mod-24 coupling count: out of 9×8 = 72 candidate `(r9, r24)` pairs,
    EXACTLY 24 satisfy `r9 % 3 = r24 % 3` (since `gcd(9, 24) = 3`), matching `φ(72) = 24`. -/
theorem dr_mod24_admissible_count_eq_24 :
    (((List.range 9).flatMap (fun r9 => (List.range 24).map (fun r24 => (r9, r24)))).filter
      (fun p => Nat.gcd p.2 24 == 1 && Nat.gcd p.1 9 == 1 && p.1 % 3 == p.2 % 3)).length = 24 := by
  decide

#print axioms sigma_prime_pow_mod_m_of_eq1
#print axioms sigma_prime_pow_mod9_of_mod9_eq1
#print axioms sigma_prime_pow_mod24_of_mod24_eq1
#print axioms sigma_prime_pow_div_m_of_eq_neg1
#print axioms sigma_prime_pow_div9_of_mod9_eq8
#print axioms sigma_prime_pow_div24_of_mod24_eq23
#print axioms dr_mod24_admissible_count_eq_24

end MathlibSigmaConjectures
"""

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_RE = re.compile(r"'(.+?)'\s+depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOM_RE = re.compile(r"'(.+?)'\s+does not depend on any axioms")


def main() -> None:
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in PKG_LIBS)

    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="lean_mathlib_conj_") as tmp:
        src = Path(tmp) / "MathlibSigmaConjectures.lean"
        src.write_text(LEAN_SOURCE, encoding="utf-8")
        proc = subprocess.run(
            [str(LEAN_EXE), "--tstack=400000", "--memory=16384", "-DautoImplicit=false", str(src)],
            capture_output=True,
            text=True,
            timeout=120,
            env=env,
        )
    elapsed_s = round(time.perf_counter() - t0, 2)
    combined = (proc.stdout + "\n" + proc.stderr).strip()

    axioms_found: dict[str, list[str]] = {}
    for m in AXIOM_RE.finditer(combined):
        name = m.group(1)
        ax = [a.strip() for a in m.group(2).split(",") if a.strip()]
        axioms_found[name] = ax
    for m in NO_AXIOM_RE.finditer(combined):
        axioms_found[m.group(1)] = []

    bad_axioms = {k: v for k, v in axioms_found.items() if not set(v).issubset(ALLOWED)}
    has_sorry = "sorry" in combined.lower()
    passed = (proc.returncode == 0) and (not has_sorry) and (not bad_axioms) and (len(axioms_found) == 7)

    print(f"LEAN_EXIT={proc.returncode} elapsed={elapsed_s}s theorems={len(axioms_found)}/7 passed={passed}")
    for k, v in axioms_found.items():
        print(f"  {k}: {v}")
    if not passed:
        print("OUTPUT:\n" + combined[:2000])

    receipt = make_nimbus_receipt(
        challenge_id="mathlib_sigma_dr_mod24_conjectures",
        outcome="VERIFIED_LEAN4_KERNEL_PASS" if passed else "VERIFIED_LEAN4_KERNEL_FAIL",
        metrics={
            "lean_version": "v4.37.1 + Mathlib (AllTheorems cache)",
            "theorems_verified": len(axioms_found),
            "expected_theorems": 7,
            "sorry_free": not has_sorry,
            "allowed_axioms_only": sorted(ALLOWED),
            "elapsed_seconds": elapsed_s,
            "theorems": sorted(axioms_found.keys()),
        },
        notes="Batched Mathlib-backed generalizations of EulerOddPerfectAndGoldbach sigma rules + exact DR x Mod-24 coupling count (24/72 = phi(72)).",
    )
    rpath = write_nimbus_receipt(RECEIPT_DIR, receipt)

    report = {
        "passed": passed,
        "elapsed_seconds": elapsed_s,
        "theorems": axioms_found,
        "bad_axioms": bad_axioms,
        "receipt_sha256": receipt["receipt_sha256"],
        "receipt_file": str(rpath.relative_to(MOD24_ROOT)).replace("\\", "/"),
    }
    REPORT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Receipt -> {rpath}")


if __name__ == "__main__":
    main()

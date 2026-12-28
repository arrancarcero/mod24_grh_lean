"""Formalize prime Pythagorean triangle DR & mod-24 laws in pure Lean v4.37.1 + Nimbus receipt.

Also inspects the subset of primitive Pythagorean triangles where BOTH a leg `a`
and hypotenuse `c` are prime (`m = n + 1`, giving `a = 2n+1`, `b = 2n(n+1)`, `c = 2n^2+2n+1`).
"""
from __future__ import annotations

import json
import math
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

from lean_kernel_referee import DEFAULT_LEAN, make_nimbus_receipt, write_nimbus_receipt

MOD24_ROOT = SCRIPT_DIR.parents[1]
ML_DIR = MOD24_ROOT / "docs" / "archive" / "ml"
RECEIPT_DIR = ML_DIR / "nimbus_receipts"
REPORT_PATH = ML_DIR / "pythagorean_dr_mod24_report.json"

LEAN_SOURCE = """namespace PythagoreanDRMod24

/-- Law 1: Every primitive Pythagorean triple has `3 ∣ a * b` (one leg divisible by 3),
    so `DR(area = ab/2)` is always in `{3, 6, 9}`.
    Proof: squares mod 3 are only `0` or `1`; `1 + 1 = 2` is never a square mod 3. -/
theorem pyth_three_dvd_leg_prod (a b c : Nat) (h : a * a + b * b = c * c) :
    3 ∣ a * b := by
  have hab : (a * a + b * b) % 3 = (c * c) % 3 := by rw [h]
  rw [Nat.add_mod, Nat.mul_mod a a, Nat.mul_mod b b, Nat.mul_mod c c] at hab
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hc : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod]
  rcases ha with h0 | h1 | h2 <;> rcases hb with g0 | g1 | g2 <;> rcases hc with k0 | k1 | k2 <;>
    simp_all

/-- Law 2: For any `m, n` of opposite parity, `(m^2 + n^2) % 4 = 1`,
    forcing every prime Pythagorean hypotenuse into `{1, 5, 13, 17} (mod 24)`. -/
theorem pyth_hyp_mod4_eq1 (m n : Nat) (hpar : (m + n) % 2 = 1) :
    (m * m + n * n) % 4 = 1 := by
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rw [Nat.add_mod, Nat.mul_mod m m, Nat.mul_mod n n]
  rcases hm with h0 | h1 | h2 | h3 <;> rcases hn with g0 | g1 | g2 | g3 <;>
    simp_all <;> omega

/-- Law 3: Every odd `c` with `c % 4 = 1` and `gcd(c, 24) = 1` lies in `{1, 5, 13, 17} (mod 24)`. -/
theorem pyth_hyp_mod24_four_gates :
    ((List.range 24).filter (fun r => Nat.gcd r 24 == 1 && r % 4 == 1)) = [1, 5, 13, 17] := by
  decide

/-- Law 4: Exact count of admissible unordered `(DR(a), DR(b), DR(c))` Pythagorean triples mod 9
    satisfying `a^2 + b^2 ≡ c^2 (mod 9)` with `c` coprime to 3 and at least one leg divisible by 3. -/
theorem pyth_dr_triple_count_eq_36 :
    (((List.range 9).flatMap (fun a =>
      (List.range 9).flatMap (fun b =>
        (List.range 9).map (fun c => (a, b, c))))).filter
      (fun t =>
        let a := t.1; let b := t.2.1; let c := t.2.2
        a ≤ b &&
        Nat.gcd c 3 == 1 &&
        (a * b) % 3 == 0 &&
        (a * a + b * b) % 9 == (c * c) % 9)).length = 36 := by
  decide

/-- Law 5: For every both-prime family triangle `m = n + 1` (`a = 2n+1, b = 2n(n+1), c = 2n^2+2n+1`),
    `a^2 + b^2 = c^2` holds identically for ALL `n`. -/
theorem both_prime_family_pyth (n : Nat) :
    (2 * n + 1) * (2 * n + 1) + (2 * n * (n + 1)) * (2 * n * (n + 1)) =
    (2 * n * n + 2 * n + 1) * (2 * n * n + 2 * n + 1) := by
  grind

#print axioms pyth_three_dvd_leg_prod
#print axioms pyth_hyp_mod4_eq1
#print axioms pyth_hyp_mod24_four_gates
#print axioms pyth_dr_triple_count_eq_36
#print axioms both_prime_family_pyth

end PythagoreanDRMod24
"""

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_RE = re.compile(r"'(.+?)'\s+depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOM_RE = re.compile(r"'(.+?)'\s+does not depend on any axioms")


def dr(n: int) -> int:
    return 0 if n == 0 else 1 + (n - 1) % 9


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    r = math.isqrt(n)
    return all(n % d != 0 for d in range(3, r + 1, 2))


def main() -> None:
    # 1. Inspect the both-prime family (a = 2n+1 prime, c = 2n^2+2n+1 prime)
    both_prime = []
    for n in range(1, 200):
        a = 2 * n + 1
        b = 2 * n * (n + 1)
        c = 2 * n * n + 2 * n + 1
        if is_prime(a) and is_prime(c):
            both_prime.append(
                {
                    "n": n,
                    "a": a,
                    "b": b,
                    "c": c,
                    "dr_triple": [dr(a), dr(b), dr(c)],
                    "c_mod24": c % 24,
                    "area_dr": dr(a * b // 2),
                }
            )
    dr_c_dist = dict(sorted(Counter(t["dr_triple"][2] for t in both_prime).items()))
    print(f"Both-prime family (n < 200): {len(both_prime)} triangles")
    print(f"DR(c) distribution for both-prime: {dr_c_dist}")
    for t in both_prime[:10]:
        print(f"  n={t['n']:3d}: ({t['a']:3d}, {t['b']:5d}, {t['c']:5d}) DR={t['dr_triple']} c%24={t['c_mod24']:2d}")

    # 2. Verify all 5 exact laws in pure Lean v4.37.1
    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="lean_pyth_dr_") as tmp:
        src = Path(tmp) / "PythagoreanDRMod24.lean"
        src.write_text(LEAN_SOURCE, encoding="utf-8")
        proc = subprocess.run(
            [str(DEFAULT_LEAN), str(src)],
            capture_output=True,
            text=True,
            timeout=60,
        )
    elapsed_s = round(time.perf_counter() - t0, 2)
    combined = (proc.stdout + "\n" + proc.stderr).strip()

    axioms_found: dict[str, list[str]] = {}
    for m in AXIOM_RE.finditer(combined):
        axioms_found[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in NO_AXIOM_RE.finditer(combined):
        axioms_found[m.group(1)] = []

    bad = {k: v for k, v in axioms_found.items() if not set(v).issubset(ALLOWED)}
    has_sorry = "sorry" in combined.lower()
    passed = (proc.returncode == 0) and (not has_sorry) and (not bad) and (len(axioms_found) == 5)
    print(f"\nLEAN_EXIT={proc.returncode} elapsed={elapsed_s}s theorems={len(axioms_found)}/5 passed={passed}")
    for k, v in axioms_found.items():
        print(f"  {k}: {v}")
    if not passed:
        print("OUTPUT:\n" + combined[:2000])

    receipt = make_nimbus_receipt(
        challenge_id="pythagorean_dr_mod24_laws",
        outcome="VERIFIED_LEAN4_KERNEL_PASS" if passed else "VERIFIED_LEAN4_KERNEL_FAIL",
        metrics={
            "lean_version": "v4.37.1 (pure core, zero Mathlib)",
            "theorems_verified": len(axioms_found),
            "expected_theorems": 5,
            "sorry_free": not has_sorry,
            "allowed_axioms_only": sorted(ALLOWED),
            "elapsed_seconds": elapsed_s,
            "theorems": sorted(axioms_found.keys()),
        },
        notes="Formalized exact DR & mod-24 laws for primitive prime-hypotenuse Pythagorean triangles and the both-prime m=n+1 family.",
    )
    rpath = write_nimbus_receipt(RECEIPT_DIR, receipt)

    report = {
        "lean_passed": passed,
        "lean_elapsed_seconds": elapsed_s,
        "theorems": axioms_found,
        "both_prime_count_n_lt_200": len(both_prime),
        "both_prime_dr_c_distribution": dr_c_dist,
        "both_prime_first_10": both_prime[:10],
        "receipt_sha256": receipt["receipt_sha256"],
        "receipt_file": str(rpath.relative_to(MOD24_ROOT)).replace("\\", "/"),
    }
    REPORT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Receipt -> {rpath}")


if __name__ == "__main__":
    main()

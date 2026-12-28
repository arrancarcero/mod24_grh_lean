"""Conjecture-Discovery Prototype: mod24_grh_lean + ProjectNimbus + Lean v4.37.1.

Demonstrates the full 4-stage automated theorem-discovery loop:
  1. Propose new candidate theorems by generalizing templates mined from
     `mod24_grh_lean` (mod-24 units, digital roots) and `NimbusVerifierCore.lean`
     (Hensel lifting, modular congruence, divisibility).
  2. Fast Python falsifier (< 1 ms per conjecture) — kills false guesses immediately
     with a concrete counterexample and emits a Nimbus failure-positive receipt.
  3. Non-triviality check — tags conjectures that generalize multiple base lemmas
     (compression signal).
  4. Lean v4.37.1 kernel referee (`lean.exe`) — accepts ONLY `returncode == 0` and
     zero `sorry`, logs feedback to `kernel_feedback.jsonl`, and writes canonical
     Nimbus SHA-256 receipts (`VERIFIED_LEAN4_KERNEL_PASS` / `FAIL` / `FALSIFIED`)
     to `docs/archive/ml/nimbus_receipts/`.

Scope note:
  This prototype explores finite structured template families to demonstrate the
  Propose -> Falsify -> Verify -> Receipt loop. It is not an open-ended general
  theorem discoverer.
"""
from __future__ import annotations

import json
import math
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Callable

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

from lean_kernel_referee import (
    DEFAULT_FEEDBACK,
    DEFAULT_LEAN,
    check_candidate,
    make_nimbus_receipt,
    write_nimbus_receipt,
)

MOD24_ROOT = SCRIPT_DIR.parents[1]
ML_DIR = MOD24_ROOT / "docs" / "archive" / "ml"
RECEIPT_DIR = ML_DIR / "nimbus_receipts"
REPORT_PATH = ML_DIR / "conjecture_discovery_report.json"


def build_conjectures() -> list[dict]:
    """Generate generalized candidate conjectures from mod-24 & Nimbus templates."""
    conjs: list[dict] = []

    # Family A (from mod24_grh_lean): For which moduli m is x^2 == 1 (mod m) for ALL units x?
    for m in (8, 12, 16, 20, 24, 30, 32):
        def _falsify_unit_sq(modulus: int = m) -> str | None:
            for x in range(modulus):
                if math.gcd(x, modulus) == 1 and (x * x) % modulus != 1:
                    return f"x={x} -> ({x}^2) mod {modulus} = {(x*x) % modulus} != 1"
            return None

        conjs.append(
            {
                "id": f"conj:units_sq_eq1_mod{m}",
                "family": "mod24_unit_involution_sweep",
                "subsumes": 8 if m == 24 else 2,
                "statement": (
                    f"theorem conj_units_sq_eq1_mod{m} : "
                    f"∀ x : Fin {m}, Nat.gcd x.val {m} = 1 → (x.val * x.val) % {m} = 1"
                ),
                "candidates": ["by decide", "by omega", "rfl"],
                "falsifier": _falsify_unit_sq,
            }
        )

    # Family B (from mod24_grh_lean + Vedic mod-9): Power / digital-root generalizations
    conjs.append(
        {
            "id": "conj:units24_cube_eq_self",
            "family": "mod24_unit_powers",
            "subsumes": 8,
            "statement": "theorem conj_units24_cube_eq_self : ∀ x : Fin 24, Nat.gcd x.val 24 = 1 → (x.val ^ 3) % 24 = x.val",
            "candidates": ["by decide", "by omega", "rfl"],
            "falsifier": lambda: next(
                (f"x={x} -> {x}^3 mod 24 = {(x**3)%24}" for x in range(24) if math.gcd(x, 24) == 1 and (x**3) % 24 != x),
                None,
            ),
        }
    )
    conjs.append(
        {
            "id": "conj:units24_fourth_eq_self",
            "family": "mod24_unit_powers",
            "subsumes": 8,
            "statement": "theorem conj_units24_fourth_eq_self : ∀ x : Fin 24, Nat.gcd x.val 24 = 1 → (x.val ^ 4) % 24 = x.val",
            "candidates": ["by decide", "by omega", "rfl"],
            "falsifier": lambda: next(
                (f"x={x} -> {x}^4 mod 24 = {(x**4)%24}" for x in range(24) if math.gcd(x, 24) == 1 and (x**4) % 24 != x),
                None,
            ),
        }
    )
    conjs.append(
        {
            "id": "conj:mod9_mul_eq1_implies_both1",
            "family": "vedic_mod9_conjecture",
            "subsumes": 1,
            "statement": "theorem conj_mod9_mul_eq1 (a b : Nat) (h : (a * b) % 9 = 1) : a % 9 = 1 ∧ b % 9 = 1",
            "candidates": ["by omega", "by decide"],
            "falsifier": lambda: next(
                (f"a={a}, b={b} -> ({a}*{b}) mod 9 = 1" for a in range(9) for b in range(9) if (a * b) % 9 == 1 and not (a == 1 and b == 1)),
                None,
            ),
        }
    )
    conjs.append(
        {
            "id": "conj:mod9_sum_zero_closed",
            "family": "vedic_mod9_conjecture",
            "subsumes": 2,
            "statement": "theorem conj_mod9_sum_zero (a b : Nat) (h : (a + b) % 9 = 0) : (a % 9 + b % 9) % 9 = 0",
            "candidates": ["by omega", "by rw [← Nat.add_mod, h]"],
            "falsifier": lambda: next(
                (f"a={a}, b={b}" for a in range(30) for b in range(30) if (a + b) % 9 == 0 and ((a % 9) + (b % 9)) % 9 != 0),
                None,
            ),
        }
    )

    # Family C (from ProjectNimbus NimbusVerifierCore.lean): Odd square / divisibility & Hensel
    for d in (4, 8, 16):
        def _falsify_odd_sq(div: int = d) -> str | None:
            for n in range(1, 100, 2):
                if (n * n - 1) % div != 0:
                    return f"n={n} -> (n^2 - 1) mod {div} = {(n*n - 1) % div} != 0"
            return None

        conjs.append(
            {
                "id": f"conj:odd_sq_minus1_div{d}",
                "family": "nimbus_hensel_odd_squares",
                "subsumes": 3 if d == 8 else 1,
                "statement": f"theorem conj_odd_sq_div{d} (n : Int) (h : n % 2 = 1) : ({d} : Int) ∣ (n * n - 1)",
                "candidates": ["by omega", "by grind", "by decide"],
                "falsifier": _falsify_odd_sq,
            }
        )

    return conjs


def main() -> None:
    if not DEFAULT_LEAN.exists():
        raise FileNotFoundError(f"lean.exe not found at {DEFAULT_LEAN}")

    RECEIPT_DIR.mkdir(parents=True, exist_ok=True)
    # Warm up Lean once
    _ = check_candidate(DEFAULT_LEAN, "", "theorem _warmup : 1 + 1 = 2", "rfl", timeout_s=20.0)

    conjs = build_conjectures()
    results: list[dict] = []
    n_falsified = 0
    n_verified = 0
    n_unsolved = 0

    print(f"Proposed {len(conjs)} conjectures across mod-24, Vedic mod-9, and Nimbus families...\n")

    for c in conjs:
        t0 = time.perf_counter()
        falsifier: Callable[[], str | None] = c["falsifier"]
        counterexample = falsifier()
        falsify_ms = round((time.perf_counter() - t0) * 1000.0, 3)

        if counterexample is not None:
            n_falsified += 1
            receipt = make_nimbus_receipt(
                challenge_id=c["id"],
                outcome="VERIFIED_FALSIFIED_COUNTEREXAMPLE",
                metrics={
                    "family": c["family"],
                    "statement": c["statement"],
                    "counterexample": counterexample,
                    "falsify_ms": falsify_ms,
                    "lean_kernel_calls_saved": len(c["candidates"]),
                },
                notes="Killed by fast Python falsifier before spending Lean kernel time (failure-positive signal).",
            )
            rpath = write_nimbus_receipt(RECEIPT_DIR, receipt)
            print(f"  [FALSIFIED] {c['id']:32s} ({falsify_ms:.2f} ms) :: {counterexample}")
            results.append(
                {
                    "id": c["id"],
                    "family": c["family"],
                    "status": "falsified",
                    "counterexample": counterexample,
                    "falsify_ms": falsify_ms,
                    "receipt_sha256": receipt["receipt_sha256"],
                    "receipt_file": str(rpath.relative_to(MOD24_ROOT)).replace("\\", "/"),
                }
            )
            continue

        # Survived falsification -> send to Lean v4.37.1 kernel referee
        solved = False
        winner = ""
        attempts = 0
        kernel_ms = 0.0
        for rank, cand in enumerate(c["candidates"], start=1):
            verdict = check_candidate(DEFAULT_LEAN, "", c["statement"], cand, timeout_s=20.0)
            attempts += 1
            kernel_ms += verdict["elapsed_ms"]
            with DEFAULT_FEEDBACK.open("a", encoding="utf-8", newline="\n") as f:
                f.write(
                    json.dumps(
                        {
                            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                            "goal_id": c["id"],
                            "mode": "conjecture_discovery",
                            "statement": c["statement"],
                            "attempt_rank": rank,
                            "candidate": cand,
                            **verdict,
                        },
                        ensure_ascii=False,
                    )
                    + "\n"
                )
            if verdict["status"] == "pass":
                solved = True
                winner = cand
                break

        if solved:
            n_verified += 1
            outcome = "VERIFIED_LEAN4_KERNEL_PASS"
            print(f"  [VERIFIED ] {c['id']:32s} attempts={attempts} ({kernel_ms:.0f} ms) :: {winner}")
        else:
            n_unsolved += 1
            outcome = "VERIFIED_LEAN4_KERNEL_FAIL"
            print(f"  [UNSOLVED ] {c['id']:32s} attempts={attempts} ({kernel_ms:.0f} ms)")

        receipt = make_nimbus_receipt(
            challenge_id=c["id"],
            outcome=outcome,
            metrics={
                "lean_version": "v4.37.1",
                "family": c["family"],
                "subsumes_lemmas": c["subsumes"],
                "statement": c["statement"],
                "attempts": attempts,
                "kernel_ms": round(kernel_ms, 2),
                "winner_tactic": winner,
                "sorry_free": solved,
            },
            notes="Conjecture-discovery candidate audited by Lean v4.37.1 kernel referee.",
        )
        rpath = write_nimbus_receipt(RECEIPT_DIR, receipt)
        results.append(
            {
                "id": c["id"],
                "family": c["family"],
                "status": "verified" if solved else "unsolved",
                "subsumes_lemmas": c["subsumes"],
                "attempts": attempts,
                "kernel_ms": round(kernel_ms, 2),
                "winner_tactic": winner,
                "receipt_sha256": receipt["receipt_sha256"],
                "receipt_file": str(rpath.relative_to(MOD24_ROOT)).replace("\\", "/"),
            }
        )

    report = {
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "lean_version": "v4.37.1",
        "total_proposed": len(conjs),
        "falsified_fast": n_falsified,
        "verified_kernel_pass": n_verified,
        "unsolved_survived_falsifier": n_unsolved,
        "results": results,
        "scope_note": (
            "Demonstrates automated Propose -> Falsify -> Verify -> Nimbus-Receipt loop "
            "over finite template families from mod24_grh_lean and NimbusVerifierCore.lean."
        ),
    }
    REPORT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(
        f"\nSummary: proposed={len(conjs)}, verified={n_verified}, "
        f"falsified_fast={n_falsified}, unsolved={n_unsolved}"
    )
    print(f"Report -> {REPORT_PATH}")
    print(f"Nimbus receipts -> {RECEIPT_DIR}")


if __name__ == "__main__":
    main()

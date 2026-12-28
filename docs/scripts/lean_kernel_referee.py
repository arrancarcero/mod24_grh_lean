"""Lean 4.37.1 kernel referee harness for ML-ranked proof candidates.

Closes the ML -> Lean Kernel -> Feedback loop:
  1. Takes a goal statement + ordered list of candidate proof tactics/premises.
  2. Writes each candidate into an isolated temporary `.lean` file.
  3. Invokes `lean.exe` (v4.37.1) with a strict timeout.
  4. Accepts ONLY runs with `returncode == 0` and zero `sorry`/`admit` warnings.
  5. Logs every attempt (`status`, `elapsed_ms`, `sorry_free`, `attempt_rank`) to
     `docs/archive/ml/kernel_feedback.jsonl` as training feedback for the next ML round.

Usage:
  python docs/scripts/lean_kernel_referee.py --demo
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path

MOD24_ROOT = Path(__file__).resolve().parents[2]
ML_DIR = MOD24_ROOT / "docs" / "archive" / "ml"
DEFAULT_FEEDBACK = ML_DIR / "kernel_feedback.jsonl"
DEFAULT_LEAN = (
    Path.home()
    / ".elan"
    / "toolchains"
    / "leanprover--lean4---v4.37.1"
    / "bin"
    / "lean.exe"
)

# Pure Lean 4 (zero-Mathlib) mod-24 & arithmetic smoke-test suite
DEMO_GOALS = [
    {
        "goal_id": "demo:mod24_sq_unit",
        "statement": "theorem demo_mod24_sq (n : Nat) (h : n % 24 = 5) : (n * n) % 24 = 1",
        "candidates": [
            "rfl",
            "by decide",
            "by omega",
            "by rw [Nat.mul_mod, h]",
        ],
    },
    {
        "goal_id": "demo:mod9_add_comm",
        "statement": "theorem demo_mod9_comm (a b : Nat) : (a + b) % 9 = (b + a) % 9",
        "candidates": [
            "by omega",
            "by rw [Nat.add_comm]",
            "rfl",
        ],
    },
    {
        "goal_id": "demo:unit24_inv_self",
        "statement": "theorem demo_unit24_sq_all : ∀ x : Fin 24, Nat.gcd x.val 24 = 1 → (x.val * x.val) % 24 = 1",
        "candidates": [
            "rfl",
            "by decide",
        ],
    },
]


def check_candidate(
    lean_exe: Path,
    preamble: str,
    statement: str,
    proof_candidate: str,
    timeout_s: float = 20.0,
) -> dict:
    """Compile a single Lean snippet and return structured kernel verdict."""
    source = f"{preamble}\n{statement} := {proof_candidate}\n"
    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="lean_ref_") as tmpdir:
        src_path = Path(tmpdir) / "Check.lean"
        src_path.write_text(source, encoding="utf-8")
        try:
            proc = subprocess.run(
                [str(lean_exe), str(src_path)],
                capture_output=True,
                text=True,
                timeout=timeout_s,
                env=os.environ.copy(),
            )
            elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)
            combined = (proc.stdout + "\n" + proc.stderr).strip()
            has_sorry = ("declaration uses 'sorry'" in combined) or (
                "sorry" in proof_candidate.lower()
            )
            passed = (proc.returncode == 0) and (not has_sorry)
            return {
                "status": "pass" if passed else ("sorry_rejected" if has_sorry else "fail"),
                "returncode": proc.returncode,
                "sorry_free": not has_sorry,
                "elapsed_ms": elapsed_ms,
                "error_head": "" if passed else combined.splitlines()[0][:200] if combined else "",
            }
        except subprocess.TimeoutExpired:
            elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)
            return {
                "status": "timeout",
                "returncode": -1,
                "sorry_free": False,
                "elapsed_ms": elapsed_ms,
                "error_head": f"Timed out after {timeout_s}s",
            }


def run_goals(
    lean_exe: Path,
    goals: list[dict],
    feedback_path: Path,
    preamble: str = "",
    timeout_s: float = 20.0,
    stop_on_first_pass: bool = True,
) -> dict:
    feedback_path.parent.mkdir(parents=True, exist_ok=True)
    solved = 0
    total_attempts = 0
    total_ms = 0.0

    with feedback_path.open("a", encoding="utf-8", newline="\n") as f_log:
        for goal in goals:
            goal_solved = False
            for rank, cand in enumerate(goal["candidates"], start=1):
                verdict = check_candidate(lean_exe, preamble, goal["statement"], cand, timeout_s)
                total_attempts += 1
                total_ms += verdict["elapsed_ms"]
                row = {
                    "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                    "goal_id": goal["goal_id"],
                    "statement": goal["statement"],
                    "attempt_rank": rank,
                    "candidate": cand,
                    **verdict,
                }
                f_log.write(json.dumps(row, ensure_ascii=False) + "\n")
                print(
                    f"  [{verdict['status'].upper():7s}] {goal['goal_id']} "
                    f"rank={rank} ({verdict['elapsed_ms']:.0f} ms) :: {cand}"
                )
                if verdict["status"] == "pass":
                    goal_solved = True
                    solved += 1
                    if stop_on_first_pass:
                        break
            if not goal_solved:
                print(f"  [UNSOLVED] {goal['goal_id']}")

    return {
        "goals_total": len(goals),
        "goals_solved": solved,
        "total_attempts": total_attempts,
        "total_ms": round(total_ms, 2),
        "feedback_log": str(feedback_path),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Lean 4.37.1 kernel referee harness")
    parser.add_argument("--lean", type=Path, default=DEFAULT_LEAN, help="Path to lean.exe")
    parser.add_argument("--feedback", type=Path, default=DEFAULT_FEEDBACK, help="Output JSONL log")
    parser.add_argument("--timeout", type=float, default=20.0, help="Per-candidate timeout (s)")
    parser.add_argument("--demo", action="store_true", help="Run built-in pure Lean 4 mod-24 demo")
    parser.add_argument("--all", action="store_true", help="Test all candidates instead of stopping on first pass")
    args = parser.parse_args()

    if not args.lean.exists():
        raise FileNotFoundError(f"lean.exe not found at {args.lean}")

    if args.demo:
        print(f"Running Lean kernel referee demo with {args.lean.name}...")
        summary = run_goals(
            args.lean,
            DEMO_GOALS,
            args.feedback,
            timeout_s=args.timeout,
            stop_on_first_pass=not args.all,
        )
        print(f"Summary: {json.dumps(summary)}")
    else:
        parser.print_help()


if __name__ == "__main__":
    main()

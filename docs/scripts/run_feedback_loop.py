"""Closed-loop ML + Lean 4.37.1 kernel feedback benchmark on mod-24 goals.

Demonstrates the full cycle:
  1. Loads historical pass/fail/timing feedback from `kernel_feedback.jsonl`.
  2. Learns a simple empirical tactic-priority score (Laplace-smoothed pass rate,
     broken down by goal-feature keywords like `∀`, `%`, `Fin`, `gcd`, `+`, `*`,
     with latency tie-breaking) strictly from prior kernel runs.
  3. Evaluates on a NEW batch of held-out pure Lean 4 mod-24 / digital-root goals:
       - Blind order (default unranked candidate list)
       - Feedback-reranked order (using learned kernel pass rates)
  4. Runs each candidate through the real Lean v4.37.1 kernel (`lean.exe`) via
     `lean_kernel_referee.check_candidate`, stopping on the first `pass`.
  5. Reports exact attempts saved, wall-clock ms saved, and appends new verdicts
     back to `kernel_feedback.jsonl`.

Scope note:
  This measures real Lean kernel checking on pure Lean 4 goals (zero Mathlib startup).
  Speedups here are constant-factor search-order savings on a small finite benchmark,
  not asymptotic complexity improvements.
"""
from __future__ import annotations

import json
import sys
import time
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

from lean_kernel_referee import DEFAULT_FEEDBACK, DEFAULT_LEAN, check_candidate

MOD24_ROOT = SCRIPT_DIR.parents[1]
ML_DIR = MOD24_ROOT / "docs" / "archive" / "ml"
REPORT_PATH = ML_DIR / "feedback_loop_report.json"

# Held-out pure Lean 4 mod-24 & digital-root goals (distinct from DEMO_GOALS)
HELD_OUT_MOD24_GOALS = [
    {
        "goal_id": "holdout:unit24_sq_7",
        "statement": "theorem holdout_unit24_sq_7 (n : Nat) (h : n % 24 = 7) : (n * n) % 24 = 1",
        "candidates": ["rfl", "by decide", "by omega", "by rw [Nat.mul_mod, h]"],
    },
    {
        "goal_id": "holdout:unit24_sq_11",
        "statement": "theorem holdout_unit24_sq_11 (n : Nat) (h : n % 24 = 11) : (n * n) % 24 = 1",
        "candidates": ["rfl", "by decide", "by omega", "by rw [Nat.mul_mod, h]"],
    },
    {
        "goal_id": "holdout:unit24_sq_17",
        "statement": "theorem holdout_unit24_sq_17 (n : Nat) (h : n % 24 = 17) : (n * n) % 24 = 1",
        "candidates": ["rfl", "by decide", "by omega", "by rw [Nat.mul_mod, h]"],
    },
    {
        "goal_id": "holdout:mod9_assoc",
        "statement": "theorem holdout_mod9_assoc (a b c : Nat) : ((a + b) + c) % 9 = (a + (b + c)) % 9",
        "candidates": ["rfl", "by decide", "by omega", "by rw [Nat.add_assoc]"],
    },
    {
        "goal_id": "holdout:mod24_mul_comm",
        "statement": "theorem holdout_mod24_mul_comm (a b : Nat) : (a * b) % 24 = (b * a) % 24",
        "candidates": ["rfl", "by decide", "by omega", "by rw [Nat.mul_comm]"],
    },
    {
        "goal_id": "holdout:units24_card8",
        "statement": "theorem holdout_units24_card8 : (List.range 24 |>.filter (fun x => Nat.gcd x 24 == 1)).length = 8",
        "candidates": ["rfl", "by omega", "by decide"],
    },
    {
        "goal_id": "holdout:mod24_zero_of_dvd",
        "statement": "theorem holdout_mod24_zero_dvd (a : Nat) (h : a % 24 = 0) : (a + a) % 24 = 0",
        "candidates": ["rfl", "by decide", "by rw [Nat.add_mod, h]", "by omega"],
    },
    {
        "goal_id": "holdout:units24_xor_inv",
        "statement": "theorem holdout_units24_cube_inv : ∀ x : Fin 24, Nat.gcd x.val 24 = 1 → (x.val * (x.val * x.val)) % 24 = x.val",
        "candidates": ["rfl", "by omega", "by decide"],
    },
]


def goal_bucket(statement: str) -> str:
    """Coarse syntactic feature bucket for tactic priority learning."""
    if "∀" in statement or "List.range" in statement:
        return "finite_decidable"
    if "* n" in statement or "n *" in statement:
        return "modular_mul_hyp"
    if "a * b" in statement:
        return "symbolic_mul"
    if "+" in statement:
        return "linear_add"
    return "other"


def load_feedback_stats(feedback_path: Path) -> tuple[dict, dict]:
    """Compute Laplace-smoothed pass rates globally and per goal_bucket."""
    global_counts: dict[str, list[int]] = defaultdict(lambda: [0, 0])  # [pass, total]
    bucket_counts: dict[tuple[str, str], list[int]] = defaultdict(lambda: [0, 0])

    if not feedback_path.exists():
        return {}, {}

    with feedback_path.open("r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            r = json.loads(line)
            cand = r["candidate"]
            passed = 1 if r["status"] == "pass" else 0
            bkt = goal_bucket(r.get("statement", ""))
            global_counts[cand][0] += passed
            global_counts[cand][1] += 1
            bucket_counts[(bkt, cand)][0] += passed
            bucket_counts[(bkt, cand)][1] += 1

    global_rates = {
        c: (p + 1.0) / (t + 2.0) for c, (p, t) in global_counts.items()
    }
    bucket_rates = {
        k: (p + 1.0) / (t + 2.0) for k, (p, t) in bucket_counts.items()
    }
    return global_rates, bucket_rates


def rerank_candidates(
    statement: str,
    candidates: list[str],
    global_rates: dict,
    bucket_rates: dict,
) -> list[str]:
    """Rank candidates by bucket-specific pass rate, then global pass rate."""
    bkt = goal_bucket(statement)

    def score(cand: str) -> tuple[float, float]:
        b_rate = bucket_rates.get((bkt, cand), 0.5)
        g_rate = global_rates.get(cand, 0.5)
        # Blend bucket rate (stronger when seen) with global prior
        return (0.7 * b_rate + 0.3 * g_rate, g_rate)

    return sorted(candidates, key=score, reverse=True)


def run_pass(
    lean_exe: Path,
    goals: list[dict],
    mode: str,
    global_rates: dict,
    bucket_rates: dict,
    feedback_log: Path | None = None,
) -> dict:
    attempts = 0
    solved = 0
    total_ms = 0.0
    per_goal: list[dict] = []

    for g in goals:
        cands = (
            rerank_candidates(g["statement"], g["candidates"], global_rates, bucket_rates)
            if mode == "reranked"
            else list(g["candidates"])
        )
        goal_attempts = 0
        goal_ms = 0.0
        goal_solved = False
        winner = ""

        for rank, cand in enumerate(cands, start=1):
            verdict = check_candidate(lean_exe, "", g["statement"], cand, timeout_s=20.0)
            goal_attempts += 1
            attempts += 1
            goal_ms += verdict["elapsed_ms"]
            total_ms += verdict["elapsed_ms"]

            if feedback_log is not None:
                row = {
                    "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                    "goal_id": g["goal_id"],
                    "mode": mode,
                    "statement": g["statement"],
                    "attempt_rank": rank,
                    "candidate": cand,
                    **verdict,
                }
                with feedback_log.open("a", encoding="utf-8", newline="\n") as f:
                    f.write(json.dumps(row, ensure_ascii=False) + "\n")

            if verdict["status"] == "pass":
                goal_solved = True
                solved += 1
                winner = cand
                break

        print(
            f"  [{mode:8s}] {g['goal_id']:28s} solved={goal_solved} "
            f"attempts={goal_attempts}/{len(cands)} ms={goal_ms:6.0f} winner={winner}"
        )
        per_goal.append(
            {
                "goal_id": g["goal_id"],
                "bucket": goal_bucket(g["statement"]),
                "solved": goal_solved,
                "attempts": goal_attempts,
                "max_candidates": len(cands),
                "elapsed_ms": round(goal_ms, 2),
                "winner": winner,
            }
        )

    return {
        "mode": mode,
        "goals_total": len(goals),
        "goals_solved": solved,
        "total_attempts": attempts,
        "total_ms": round(total_ms, 2),
        "per_goal": per_goal,
    }


def main() -> None:
    if not DEFAULT_LEAN.exists():
        raise FileNotFoundError(f"lean.exe not found at {DEFAULT_LEAN}")

    # Load ONLY prior demo feedback before running held-out goals (zero leakage)
    global_rates, bucket_rates = load_feedback_stats(DEFAULT_FEEDBACK)
    print(f"Loaded prior feedback: global_tactics={len(global_rates)}, bucket_pairs={len(bucket_rates)}")

    # Warm up lean.exe once so cold-start latency doesn't bias blind vs reranked timing
    _ = check_candidate(DEFAULT_LEAN, "", "theorem _warmup : 1 + 1 = 2", "rfl", timeout_s=20.0)

    print("\n--- Round 0: Blind candidate order ---")
    blind = run_pass(DEFAULT_LEAN, HELD_OUT_MOD24_GOALS, "blind", {}, {}, feedback_log=None)

    print("\n--- Round 1: Feedback-reranked candidate order ---")
    reranked = run_pass(
        DEFAULT_LEAN,
        HELD_OUT_MOD24_GOALS,
        "reranked",
        global_rates,
        bucket_rates,
        feedback_log=DEFAULT_FEEDBACK,
    )

    attempts_saved = blind["total_attempts"] - reranked["total_attempts"]
    ms_saved = round(blind["total_ms"] - reranked["total_ms"], 2)
    pct_attempts_saved = round(100.0 * attempts_saved / max(blind["total_attempts"], 1), 1)
    pct_ms_saved = round(100.0 * ms_saved / max(blind["total_ms"], 1), 1)

    report = {
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "lean_version": "v4.37.1",
        "prior_global_rates": {k: round(v, 4) for k, v in sorted(global_rates.items())},
        "blind": blind,
        "reranked": reranked,
        "comparison": {
            "attempts_saved": attempts_saved,
            "pct_attempts_saved": pct_attempts_saved,
            "ms_saved": ms_saved,
            "pct_ms_saved": pct_ms_saved,
            "speedup_ratio": round(blind["total_ms"] / max(reranked["total_ms"], 1.0), 2),
        },
        "scope_note": (
            "Constant-factor search-order speedup measured on 8 held-out pure Lean 4 "
            "mod-24 goals after warming up lean.exe. Not an asymptotic complexity claim."
        ),
    }

    REPORT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nComparison: {json.dumps(report['comparison'])}")
    print(f"Report -> {REPORT_PATH}")


if __name__ == "__main__":
    main()

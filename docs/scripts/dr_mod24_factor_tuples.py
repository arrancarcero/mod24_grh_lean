"""Test DR (mod 9) x Mod-24 prime & factoring tuple distributions at scale.

Checks (strictly anti-leakage — factoring tables computed ONLY from public N mod m):
  1. All primes p > 3 up to N_MAX = 1,000,000 (`(DR(p), p % 24)` and `p % 72` tuples).
  2. Exact admissible count: 24 out of 72 theoretical (DR, mod 24) pairs (`phi(72) = 24`)
     because `gcd(9, 24) = 3` couples `DR(p) % 3 == p % 3`.
  3. Chi-square uniformity test across the 24 admissible classes mod 72
     (does DR add any non-uniform skew beyond Dirichlet's theorem / mod-72 admissibility?).
  4. Public factoring residue tuple table:
     Given public `N mod m` (coprime to 6), how many ordered / unordered `(r_p, r_q)` pairs
     satisfy `r_p * r_q == N (mod m)` for m = 24 vs m = 72 (= lcm(9, 24))?
  5. Fraction of residue search space eliminated (exact constant factor vs asymptotic scaling).

Writes summary JSON to docs/archive/ml/dr_mod24_factor_tuples_report.json.
"""
from __future__ import annotations

import json
import math
import random
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

MOD24_ROOT = Path(__file__).resolve().parents[2]
OUT_PATH = MOD24_ROOT / "docs" / "archive" / "ml" / "dr_mod24_factor_tuples_report.json"

N_MAX = 1_000_000


def digital_root(n: int) -> int:
    return 0 if n == 0 else 1 + (n - 1) % 9


def sieve_primes_gt3(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, int(math.isqrt(limit)) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [p for p in range(5, limit + 1) if sieve[p]]


def factor_pair_table(modulus: int) -> dict[int, list[tuple[int, int]]]:
    units = [r for r in range(modulus) if math.gcd(r, modulus) == 1]
    table: dict[int, list[tuple[int, int]]] = {n: [] for n in units}
    for a in units:
        for b in units:
            prod = (a * b) % modulus
            table[prod].append((a, b))
    return table


def main() -> None:
    primes = sieve_primes_gt3(N_MAX)
    n_primes = len(primes)

    # 1. (DR(p), p mod 24) & mod-72 prime tuple distribution
    dr_mod24_counts = Counter((digital_root(p), p % 24) for p in primes)
    mod72_counts = Counter(p % 72 for p in primes)
    admissible_72 = [r for r in range(72) if math.gcd(r, 72) == 1]

    # Chi-square uniformity across 24 admissible classes mod 72
    expected = n_primes / len(admissible_72)
    chi2 = sum(((mod72_counts[r] - expected) ** 2) / expected for r in admissible_72)
    df = len(admissible_72) - 1
    reduced_chi2 = chi2 / df

    # 2. Exact theoretical factoring residue table (public N mod m ONLY)
    t24 = factor_pair_table(24)
    t72 = factor_pair_table(72)

    ordered_24 = {n: len(pairs) for n, pairs in t24.items()}
    unordered_24 = {n: len({tuple(sorted(p)) for p in pairs}) for n, pairs in t24.items()}
    ordered_72 = {n: len(pairs) for n, pairs in t72.items()}
    unordered_72 = {n: len({tuple(sorted(p)) for p in pairs}) for n, pairs in t72.items()}

    # Compare fraction of full grid (all pairs mod m) remaining after admissibility filter
    # Note: for fixed m, number of coprime units is phi(m); ordered valid pairs = phi(m)
    frac_ordered_24 = (sum(ordered_24.values()) / len(ordered_24)) / (24 * 24)
    frac_ordered_72 = (sum(ordered_72.values()) / len(ordered_72)) / (72 * 72)
    frac_of_units_24 = (sum(ordered_24.values()) / len(ordered_24)) / (8 * 8)
    frac_of_units_72 = (sum(ordered_72.values()) / len(ordered_72)) / (24 * 24)

    # 3. Empirical check on 20,000 random semiprimes (fixed prime range [10k, 100k], anti-leakage)
    rng = random.Random(20261228)
    pool = [p for p in primes if 10_000 <= p <= 100_000]
    hit_24 = 0
    hit_72 = 0
    n_semi = 20_000
    for _ in range(n_semi):
        p = rng.choice(pool)
        q = rng.choice(pool)
        N = p * q
        if (p % 24, q % 24) in t24[N % 24]:
            hit_24 += 1
        if (p % 72, q % 72) in t72[N % 72]:
            hit_72 += 1

    # Top/bottom mod-72 classes
    sorted_72 = sorted(((r, mod72_counts[r]) for r in admissible_72), key=lambda x: x[1])

    report = {
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "prime_range": f"[5, {N_MAX}]",
        "num_primes_gt3": n_primes,
        "exact_algebra": {
            "theoretical_dr_x_mod24_grid": 9 * 8,
            "observed_distinct_dr_mod24_pairs": len(dr_mod24_counts),
            "expected_admissible_pairs_phi72": len(admissible_72),
            "reduction_factor_from_gcd_9_24": 3,
            "mod24_ordered_pairs_per_N": sorted(set(ordered_24.values())),
            "mod24_unordered_pairs_per_N": {
                "min": min(unordered_24.values()),
                "max": max(unordered_24.values()),
                "avg": round(sum(unordered_24.values()) / len(unordered_24), 2),
            },
            "mod72_ordered_pairs_per_N": sorted(set(ordered_72.values())),
            "mod72_unordered_pairs_per_N": {
                "min": min(unordered_72.values()),
                "max": max(unordered_72.values()),
                "avg": round(sum(unordered_72.values()) / len(unordered_72), 2),
            },
            "grid_survival_mod24_vs_mod72": {
                "ordered_over_full_m2_mod24": round(frac_ordered_24, 6),
                "ordered_over_full_m2_mod72": round(frac_ordered_72, 6),
                "ordered_over_units2_mod24": round(frac_of_units_24, 6),
                "ordered_over_units2_mod72": round(frac_of_units_72, 6),
                "extra_constant_factor_from_dr_over_mod24": round(
                    frac_of_units_24 / frac_of_units_72, 2
                ),
            },
        },
        "uniformity_mod72_primes": {
            "expected_per_class": round(expected, 2),
            "chi2": round(chi2, 2),
            "df": df,
            "reduced_chi2": round(reduced_chi2, 3),
            "min_class": {"r_mod72": sorted_72[0][0], "count": sorted_72[0][1]},
            "max_class": {"r_mod72": sorted_72[-1][0], "count": sorted_72[-1][1]},
        },
        "semiprime_anti_leakage_check": {
            "n_semiprimes": n_semi,
            "prime_pool_range": "[10000, 100000]",
            "coverage_mod24": f"{hit_24}/{n_semi}",
            "coverage_mod72": f"{hit_72}/{n_semi}",
        },
        "scope_note": (
            "Adding DR (mod 9) to mod 24 yields mod 72 = lcm(9, 24), which cuts the "
            "unit-pair residue search grid by a FIXED constant factor of 3x (1/24 vs 1/8 of "
            "unit pairs, or 1/216 vs 1/72 of full m^2 grid). This is a fixed constant-factor "
            "wheel/residue filter, NOT an asymptotic improvement in integer factoring complexity."
        ),
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

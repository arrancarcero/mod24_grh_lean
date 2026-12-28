# ML + Lean `v4.37.1` + Project Nimbus Guide

A single plain-English map of the machine-learning, conjecture-discovery, and geometric-algebra pipeline added to `mod24_grh_lean`.

## The Core Idea (3 Layers)

1. **The `8 → 24` Geometric Map:**
   - Every prime `p > 3` sits on one of **`8` mod-24 unit gates** (`{1, 5, 7, 11, 13, 17, 19, 23}`), forming the corners of a 3D cube `(ℤ/2ℤ)³`.
   - Adding the **Digital Root (`mod 9`)** couples via `gcd(9, 24) = 3`, so each cube corner lifts to exactly **3 allowed digital roots** — **`8 × 3 = 24` admissible prime classes (`mod 72`, `φ(72) = 24`)**.
   - Half of the cube (**4 gates: `{1, 5, 13, 17}`**, `12` lifted tiles) holds all prime Pythagorean hypotenuses (`c ≡ 1 mod 4`).
   - Visual reference: [icositetrahedron_8to24_dr_mod24.png](figures/icositetrahedron_8to24_dr_mod24.png).
2. **Unified Arithmetic Rules:**
   - `σ(q^e)` congruence rules (`mod 2, 3, 4, 9, 24`) collapse into **two general theorems** in `mathlib_sigma_conjectures.py`.
   - Every Pythagorean triple satisfies `3 ∣ a * b`, forcing `DR(area) ∈ {3, 6, 9}` and collapsing `405` unordered DR triples down to **exact `36`**.
3. **Closed Verification Loop (*Propose → Falsify → Verify → Receipt*):**
   - ML proposes candidate premises, tactics, or generalized theorems.
   - A fast Python falsifier kills false guesses in **`< 0.01 ms`** before calling Lean.
   - The **Lean `v4.37.1` kernel** (`lean.exe`) acts as the strict referee (`exit 0`, zero `sorry`).
   - Every win, failure, timeout, and counterexample is logged as a tamper-evident **Project Nimbus `SHA-256` receipt** in `docs/archive/ml/nimbus_receipts/`.

## Scripts & Verified Outputs

| Script | Purpose | Key Verified Result |
| --- | --- | --- |
| [build_ml_dataset.py](scripts/build_ml_dataset.py) | Enriches static tuples with full statements, proof bodies, docstrings, premise links, duplicate flags, and module-grouped splits | `1,615` files, **`33,109` records**, **`207,217` premise edges**, `0` leaked modules |
| [train_premise_ranker.py](scripts/train_premise_ranker.py) | Leak-free TF-IDF k-NN premise ranker vs. frequency baseline on held-out unseen modules | Test `Recall@20 = 35.84%` vs `8.08%` (**`4.4×`**), `MRR = 0.4324` vs `0.1654` |
| [lean_kernel_referee.py](scripts/lean_kernel_referee.py) | Runs candidates through `lean.exe` (`v4.37.1`), rejects `sorry`, logs feedback + Nimbus `SHA-256` receipts | `3/3` demo goals solved (`~650–700 ms` warm check) |
| [run_feedback_loop.py](scripts/run_feedback_loop.py) | Benchmarks blind vs. feedback-reranked order on 8 held-out mod-24 goals | `26 → 10` attempts (**`61.5%` saved**, **`2.6×` faster**) |
| [conjecture_discovery.py](scripts/conjecture_discovery.py) | Proposes 14 conjectures, falsifies false ones fast, verifies survivors in Lean | `5` verified, `7` falsified (`< 0.01 ms`), `2` unsolved, `14` signed receipts |
| [mathlib_sigma_conjectures.py](scripts/mathlib_sigma_conjectures.py) | Batched Mathlib-backed `σ(q^e)` & `DR × mod 24` theorems via `AllTheorems` cache | **`7/7` passed** in `2.92s`, `0 sorryAx` |
| [dr_mod24_factor_tuples.py](scripts/dr_mod24_factor_tuples.py) | Anti-leakage test of `DR × mod 24` (`mod 72`) prime & semiprime residue tables | `78,496` primes (`χ² = 2.27, df = 23`), **`3.0×` constant-factor** filter over `mod 24` |
| [verify_pythagorean_dr.py](scripts/verify_pythagorean_dr.py) | Formalizes prime Pythagorean DR & mod-24 laws + `both`-prime `m = n + 1` family | **`5/5` passed** in `1.02s`, `0 sorryAx` |
| [plot_icositetrahedron_mod24.py](scripts/plot_icositetrahedron_mod24.py) | Renders 3D deltoidal icositetrahedron + exact `8 → 24` lift chart | Planarity `< 1e-12`, saved to `docs/figures/` |
| [shape_to_formula_map.py](scripts/shape_to_formula_map.py) | Maps 12 3D solids vs. modular prime rings `(ℤ/mℤ)ˣ` | **`5/5` passed** in `0.85s` (incl. `S₄` non-commutativity) |
| [polytope4d_atlas.py](scripts/polytope4d_atlas.py) | Maps all 6 convex regular 4D polytopes (`V + F = E + C`) & `24-cell` split | Verified in Lean `v4.37.1` |

## What Is Proved vs. Not Proved (Scope Boundary)

- **Tier A (Machine-checked in Lean `v4.37.1`):** All theorem counts listed above pass with `0 sorryAx` and standard axioms only.
- **Tier B (Structural/count correspondences):** Matching `F` or `V` of 3D/4D solids against `φ(m)` (e.g., `24` kite faces / `24-cell` vertices ↔ `φ(72) = 24`) is an exact tiling/count correspondence, **not** a group isomorphism (`(ℤ/mℤ)ˣ` is abelian while 3D/4D polyhedral rotation groups are non-abelian).
- **Scaling & complexity limits:** Fixed residue filters (`mod 9`, `mod 24`, `mod 72`) provide fixed constant-factor search reductions only — not asymptotic factoring exponent speedups. ML distillation and conjecture generation improve *practical average-case* search, not worst-case `NP`/undecidability bounds.

## Large Regenerable Files

`docs/archive/ml/ml_tuples_enriched.jsonl` (`80.2 MB`) and `docs/archive/ml/premise_edges.jsonl` (`38.3 MB`) are excluded by `.gitignore`. Rebuild them anytime with:

```powershell
python .\docs\scripts\build_ml_dataset.py
```

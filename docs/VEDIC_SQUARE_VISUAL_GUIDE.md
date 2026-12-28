# Visual & Formal Guide: The `0–9` / `9×9` Digital-Root Multiplication Table

**Perspective & Charts:** `R_Umbrella-Skycero` ([RPubs](https://rpubs.com/R_Umbrella-Skycero))  
**Pure Lean 4 (`v4.37.1`) Proofs:** [VedicSquare9x9.lean](VedicSquare9x9.lean) (`13/13` clean), [InvariantMidpointExtension.lean](InvariantMidpointExtension.lean) (`20/20` clean — periodic tiling, doubling bijection, unbounded midpoint ladder, 1D period-6 & 2D period-3 return, and empty-zero `0` vs. full-zero `9` dual boundaries), & [NegativeSpaceSieve24.lean](NegativeSpaceSieve24.lean) (`14/14` clean — `24 = 16 + 8` partition, `p² ≡ 1 mod 24`, uniqueness of `24` as largest unit-square modulus, tesseract f-vector count match, mod-9 void-lane bridge, exact negative-space prime characterization for all $n \ge 5$, `(ℤ/24ℤ)× ≅ (ℤ/2ℤ)³` 3D cube-group isomorphism, and regular 4D `24-cell = tesseract (16) ⊔ 16-cell (8)` vertex & `96`-edge decomposition; zero dependencies, exit code `0`, `0` warnings, `0 sorry`, `0 native_decide`)

![Digital Roots of Products of Integers from 0 to 9](figures/vedic_square_0_to_9.png)

---

## Tier Stratification (Exact Math vs. Viewpoints vs. Exploratory Plots)

### Tier A — Exact Infinite Algebra (Kernel-Verified in `VedicSquare9x9.lean`)

Every property below is checked by the Lean `v4.37.1` kernel for **all** natural numbers out to infinity:

| Visual Feature | Plain-English Meaning | Lean Theorem | Axioms Used |
| --- | --- | --- | --- |
| Entire `9×9` table repeats forever | Multiplying any two giant integers and taking `dr` gives the same answer as taking `dr` first, multiplying in the `9×9` table, and taking `dr` again. | `dr_mul_eq_dr_mul_dr`, `dr_add_eq_dr_add_dr`, `dr_idem` | standard only (`propext`, `Classical.choice`, `Quot.sound`) |
| Dark-purple `0` L-frame | `0` absorbs every factor to `0`. | `dr_zero_absorbs_left`, `dr_zero_absorbs_right` | `propext` |
| Bright-yellow `9` L-frame | `9` absorbs every positive factor to `9` (all multiples of `9`). | `dr_nine_absorbs_left`, `dr_nine_absorbs_right` | standard only |
| Diagonal & mirror symmetries | Row `8` reverses row `1`, row `7` reverses row `2`, row `6` reverses row `3`, row `5` reverses row `4` because $(9-a)(9-b) \equiv ab \pmod 9$. | `dr_mul_comm`, `dr_mul_double_complement`, `dr_row_reversal` | standard only |
| **4 interior yellow `9`s** | Inside the `1..8 × 1..8` core, `dr(a·b) = 9` occurs **if and only if** $(a,b) \in \{3,6\} \times \{3,6\}$ — the zero-divisors of $\mathbb{Z}/9\mathbb{Z}$. | `dr_interior_nine_iff` | standard only |
| Prime void lanes (`6`, `9`) | Every integer $p > 3$ landing on `dr = 6` or `dr = 9` is divisible by $3$ (composite). | `dr_prime_void_lanes`, `dr_prime_void_lanes_composite` | standard only |
| Quantum subshell capacity cycle | Filled subshells hold $2(2\ell+1) = 4\ell+2$ electrons, stepping by $+4 \pmod 9$ (`s→2, p→6, d→1, f→5`). | `subshell_cap_mod9_step`, `gallium_subshell_dr_values` | standard only / none (`gallium_subshell_dr_values`) |
| Decimal metric-prefix invariance | Multiplying any integer by $10^k$ (`eV ↔ keV ↔ MeV ↔ GeV`) preserves `dr` identically because $10 \equiv 1 \pmod 9$. | `dr_decimal_scale_invariant` | standard only |

### Tier B — Alternate Coordinate View (Visual Exposition)
- Coloring Gallium's electron configuration ($1s^2\,2s^2\,2p^6\,3s^2\,3p^6\,3d^{10}\,4s^2\,4p^1$) by digital root (`s→2` blue, `p→6` green, `d→1` red, `4p¹→1` red) is a clean visual way to see the $4\ell + 2$ progression wrap around the mod-9 wheel rather than a new quantum rule.

### Tier C — Exploratory Plots (Archived from RPubs Series)
Archived in `docs/figures/rpubs_archive/` as visual motivation, strictly separated from exact theorems:
- `01_particle_collisions.png` — collision scatter off $y = x$
- `02_gluon_exchange.png` — sampled quark-mass scatter colored by `dr` (`1..9`)
- `03_cp_symmetry_centroids.png` — 5-means Euclidean clusters on the $9\times 9$ grid
- `04_gallium_subshells.png` — Gallium electron configuration colored by subshell `dr` (Tier B coordinate view of $4\ell + 2$)
- `05_wimps_centroids.png` — 5-means Euclidean clusters on `(WIMP Mass dr, Interaction Energy dr)`
- `06_weak_force_interactions.png` — decay scatter off $y = x$

---

## Empirical PDG Diagnostic (`docs/scripts/test_dr_pdg_invariance.py`)

Tested against 11 integer-rounded PDG rest masses (in eV) and 8 representative decay channels (`PY_EXIT=0`):

| Diagnostic | Result | Takeaway |
| --- | --- | --- |
| **Test 1:** Decimal prefix scaling ($10^k \cdot m_{\text{eV}}$, $k \in \{1,2,3,6,9,12\}$) | **`66 / 66` (`100.0%`)** | Exact invariance (`dr_decimal_scale_invariant`: $10 \equiv 1 \pmod 9$). |
| **Test 2:** Non-decimal unit conversion ($\text{eV}/c^2 \to 10^{-36}\text{ kg}$) | **`2 / 11` (`18.2%`)** | Breaks invariance (consistent with $\sim 1/9 = 11.1\%$ chance baseline). |
| **Test 3a:** Mass-only decay check ($\operatorname{dr}(m_{\text{in}}) = \operatorname{dr}(m_{\text{out}})$) | **`1 / 8`** | Off-diagonal whenever $Q \not\equiv 0 \pmod 9$; the single `neutron` hit is a nearest-eV rounding coincidence (`782,334 eV ≡ 0 mod 9`), not a physical law. |
| **Test 3b:** Full energy bookkeeping ($\operatorname{dr}(m_{\text{in}}) = \operatorname{dr}(m_{\text{out}} + Q)$) | **`8 / 8`** | Exact integer identity once kinetic energy $Q$ is included. |

---

## Verification Command & Scope Boundary

```powershell
& '%USERPROFILE%\.elan\toolchains\leanprover--lean4---v4.37.1\bin\lean.exe' `
  '%USERPROFILE%\mod24_grh_lean\docs\VedicSquare9x9.lean'
# Expected: LEAN_EXIT=0, zero warnings, 13/13 #print axioms lines (standard axioms only, 0 sorryAx)

python '%USERPROFILE%\mod24_grh_lean\docs\scripts\test_dr_pdg_invariance.py'
# Expected: PY_EXIT=0
```

- **Proves:** The exact modular-ring identities, core symmetries, 4 interior `9`s, void lanes, and $4\ell + 2 \pmod 9$ progression encoded in `VedicSquare9x9.lean`.
- **Does NOT prove:** Any physical particle, QCD, CP-symmetry, or clustering claim, or any open analytic conjecture.

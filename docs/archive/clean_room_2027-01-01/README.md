# Clean-Room Ubuntu 24.04 Rebuild Log (`2027-01-01T04:47Z–05:44Z`)

Fresh-clone Linux verification run on a temporary Google Cloud Spot CPU VM (`n2-standard-16`, 16 vCPU, 62 GiB RAM, 16 GiB swapfile, 100 GB SSD, Ubuntu 24.04 LTS, `Lean 4.37.1 x86_64-unknown-linux-gnu`, `Python 3.12.3`). No local `AllTheorems` cache or uploaded workspace files were used.

## Reproducibility Bug Caught & Fixed

- **Starting public commit:** `4c29ee33cd34668bcb1534082b27911adb3b96ab` (upstream `lsernau/grh-lean` base `72fead102f663d5c7a407964a13dc0cf9d977207`).
- **Pass 1 (`clean_room_build_pass1_instModuleRat_collision.log`):** Built `618 / 796` `grh-compact` modules cleanly on Linux. All `6` failures (`Lib.Adelic.CuspForms.SmoothFormPairing`, `New.Filling.GlobalSieve`, `Lib.Adelic.CuspForms.WeightParameter`, `Lib.Adelic.CuspForms.CuspStep`, `Lib.Weil.DualPair.PairReal`, `Lib.ClassField.HeckeCharacter.LineParabolic`) were caused by a single collision: the anonymous `local instance (priority := 2000) {K : Type*} [RCLike K] : Module ℚ K` added to `Lib/Adelic/CuspForms/RealConvolution.lean` was auto-named `instModuleRat_lib`, colliding with the existing anonymous `local instance : Module ℚ V` in `Lib/General/Groups/CompactMean.lean`. (This had been masked on Windows because the cached `RealConvolution.olean` happened to carry `instModuleRat_mod24_grh_lean` instead of `instModuleRat_lib`.)
- **Fix (applied to `patches/grh-lean_v4371_port.patch`):** Named the added instance in `Lib/Adelic/CuspForms/RealConvolution.lean` explicitly: `instModuleRatRCLikeRealConv`.
- **Pass 2 (`clean_room_build.log` / `clean_room_audit.txt`, `rc=0`, `1134s`):**
  - **Stage 1 (`grh-compact`):** `built=181, total_cached=796/796, failed=0` (with 615 cached from Pass 1, 0 errors across all 796 modules).
  - **Stage 2 (top-level `mod24_grh_lean`):** `built=5, total_cached=5/5, failed=0`.
  - **Stage 3 (`#print axioms`):** `passed=True` — **`8 / 8` scripts `[AUDIT-OK]`, `86 / 86` declarations verified** (standard axioms only, `0 sorry`).
- **Standalone zero-dependency proofs (`clean_room_standalone.log`):** All **`47 / 47`** checked declarations passed (`13` `VedicSquare9x9`, `20` `InvariantMidpointExtension`, `14` `NegativeSpaceSieve24`; `35` use subsets of `{propext, Classical.choice, Quot.sound}` and `12` use zero axioms).

## Redaction Note

Only the local OS username (`/home/<user>`) and internal cloud project ID (`<gcp-project>`) were redacted from `clean_room_meta.txt` and the two Pass 1 failure logs before committing. `clean_room_audit.txt`, `clean_room_build.log`, `clean_room_cache.log`, and `clean_room_standalone.log` are verbatim. See `SHA256SUMS.txt` for hashes of the committed log files.

> **Important:** This was a clean-room rebuild run by the project author on a fresh cloud VM, not an independent third-party review.
